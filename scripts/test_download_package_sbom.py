"""Run the actual registry fetch script without network access or real sleeps."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


class DownloadTests(unittest.TestCase):
    def fetch(self, responses):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "package-sbom"
            output.mkdir()
            (root / "responses").write_text("\n".join(responses) + "\n")
            fake = root / "curl"
            fake.write_text("""#!/bin/bash
set -eu
n=$(wc -l < calls)
answer=$(sed -n "$((n+1))p" responses)
echo "$*" >> calls
while [[ $1 != --output ]]; do shift; done
echo "$answer" > "$2"
printf '%s' "${answer%:*}"
exit "${answer#*:}"
""")
            fake.chmod(0o755)
            (root / "calls").touch()
            delay = root / "sleep"
            delay.write_text('#!/bin/sh\necho "$1" >> delays\n')
            delay.chmod(0o755)
            script = Path(__file__).resolve().with_name("download-package-sbom.sh")
            result = subprocess.run(["bash", str(script)], cwd=root, text=True,
                                    env={"PATH": tmp + os.pathsep + os.defpath,
                                         "VERSION": "0.9.1", "RUNNER_TEMP": tmp},
                                    capture_output=True, timeout=30)
            calls = (root / "calls").read_text().splitlines()
            delays = (root / "delays").read_text().splitlines() if (root / "delays").exists() else []
            self.assertFalse(list(output.glob("*.part")))
            return result.returncode, calls, delays, {p.name: p.read_text().strip() for p in output.iterdir()}

    def test_metadata_tarball_and_attestations_propagate_independently(self):
        rc, calls, delays, files = self.fetch(["404:22", "200:0"] * 3)
        self.assertEqual(rc, 0)
        self.assertEqual(delays, ["30"] * 3)
        self.assertEqual(files, {"registry.json": "200:0", "chisel-0.9.1.tgz": "200:0"})
        self.assertEqual(len(calls), 6)
        for call in calls:
            self.assertIn("--fail-with-body", call.split())
            self.assertNotIn("--fail", call.split())
        for call in calls[:2]:
            self.assertIn("--max-filesize 1048576 ", call)
            self.assertTrue(call.endswith("https://registry.npmjs.org/@toiroakr%2fchisel/0.9.1"))
        for call in calls[2:4]:
            self.assertIn("--max-filesize 67108864 ", call)
            self.assertTrue(call.endswith("https://registry.npmjs.org/@toiroakr/chisel/-/chisel-0.9.1.tgz"))

        for call in calls[4:]:
            self.assertIn("--max-filesize 4194304 ", call)
            self.assertTrue(call.endswith("https://registry.npmjs.org/-/npm/v1/attestations/@toiroakr%2fchisel@0.9.1"))

    def test_attestation_404_uses_only_the_remaining_wait_budget(self):
        rc, calls, delays, files = self.fetch(["404:22"] * 29 + ["200:0"] * 2 + ["404:22"] * 3)
        self.assertNotEqual(rc, 0)
        self.assertEqual((len(calls), sum(map(int, delays))), (33, 900))
        self.assertEqual(set(files), {"registry.json", "chisel-0.9.1.tgz"})

    def test_attestation_probe_fails_immediately_on_other_errors(self):
        for status in ("403:22", "500:22", "302:0", "200:63", "404:28"):
            with self.subTest(status=status):
                rc, calls, delays, files = self.fetch(["200:0", "200:0", status])
                self.assertNotEqual(rc, 0)
                self.assertEqual((len(calls), delays), (3, []))
                self.assertEqual(set(files), {"registry.json", "chisel-0.9.1.tgz"})

    def test_waits_for_a_publication_that_takes_minutes_to_appear(self):
        rc, calls, delays, files = self.fetch(["404:22"] * 10 + ["200:0"] * 3)
        self.assertEqual(rc, 0)
        self.assertGreaterEqual(sum(map(int, delays)), 300)
        self.assertEqual(set(files), {"registry.json", "chisel-0.9.1.tgz"})

    def test_persistent_404_stops(self):
        rc, calls, delays, files = self.fetch(["404:22"] * 40)
        self.assertNotEqual(rc, 0)
        self.assertEqual((len(calls), sum(map(int, delays)), files), (31, 900, {}))

    def test_both_downloads_share_one_wait_limit(self):
        rc, calls, delays, files = self.fetch(["404:22"] * 20 + ["200:0"] + ["404:22"] * 40)
        self.assertNotEqual(rc, 0)
        self.assertEqual((len(calls), sum(map(int, delays)), files), (32, 900, {"registry.json": "200:0"}))

    def test_other_errors_never_publish_partial_bytes(self):
        for status in ("403:22", "500:22", "302:0", "200:63", "404:28", "404:56", "000:60"):
            with self.subTest(status=status):
                rc, calls, delays, files = self.fetch(["200:0", status])
                self.assertNotEqual(rc, 0)
                self.assertEqual((len(calls), delays, files), (2, [], {"registry.json": "200:0"}))
