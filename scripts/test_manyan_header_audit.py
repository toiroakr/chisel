import hashlib
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from manyan_header_audit import TARGET, check_reviewed_observation, dependency_paths, inventory, render_observed_notices, verify_observed_notices


class HeaderAuditTests(unittest.TestCase):
    def test_build_failure_keeps_header_diagnostics_separate(self):
        workflows = Path(__file__).resolve().parents[1] / ".github/workflows"
        for name in ("check.yml", "publish-manyan-windows.yml"):
            with self.subTest(workflow=name):
                text = (workflows / name).read_text()
                steps = [step for step in text.split("      - uses: ") if step.startswith("actions/upload-artifact@")
                         and "name: manyan-header-failure-" in step]
                self.assertEqual(len(steps), 1)
                self.assertIn("if: failure()", steps[0])
                self.assertIn("name: manyan-header-failure-${{ matrix.replica }}-${{ github.run_attempt }}", steps[0])
                self.assertIn("path: ${{ runner.temp }}/manyan-header-audit", steps[0])
                self.assertIn("if-no-files-found: warn", steps[0])

    def test_pinned_supplement_preserves_header_attributions_and_terms(self):
        from manyan_header_audit import header_supplement
        root = Path(__file__).resolve().parents[1]
        data = header_supplement(root)
        self.assertEqual(hashlib.sha256(data).hexdigest(),
                         "dfe5b3722cda62a4fc1018bf4e3df19c333e78037d2289f3b34fe643146eff9c")
        files = ["docs/audit/windows-manyan-observed-header-comments.txt",
                 "licenses/mingw-w64.txt", "licenses/zig-libcxx.txt",
                 "docs/audit/mingw-w64-referenced-notices.txt"]
        self.assertTrue(data.endswith((root / files[0]).read_bytes()))
        for phrase in (b"ReactOS DDK", b"Wine project", b"Danny Smith", b"Lockless Inc.",
                       b'CONTRIBUTORS "AS IS" AN\n', b"LLVM Exceptions to the Apache 2.0 License"):
            self.assertIn(phrase, data)
        # Independently verified v13/v14 Git objects for the referenced texts.
        for name, size, sha256 in (
            ("DISCLAIMER", 2245, "039ed6b4f31bb7fb97e733170b58cc435335352e4745734fcfd113877fdaf340"),
            ("DISCLAIMER.PD", 454, "87f33608570312a0f2a9745edcb2527275df813b13982e8c3b3f893d88a4141a"),
            ("AUTHORS", 2398, "8f308316e7a94b8410f871868bd3948f126526dc1775aeee97a0e365f9a0fd9f"),
        ):
            start = f"--- BEGIN MinGW-w64 {name} ---\n".encode()
            end = f"\n--- END MinGW-w64 {name} ---\n".encode()
            self.assertEqual(data.count(start), 1)
            self.assertEqual(data.count(end), 1)
            block = data.split(start, 1)[1].split(end, 1)[0]
            self.assertEqual(len(block), size)
            self.assertEqual(hashlib.sha256(block).hexdigest(), sha256)
        with tempfile.TemporaryDirectory() as tmp:
            for name in files:
                path = Path(tmp) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes((root / name).read_bytes())
            for name in files:
                path = Path(tmp) / name
                original = path.read_bytes()
                path.write_bytes(original[:-1])
                with self.subTest(file=name), self.assertRaisesRegex(RuntimeError, "Changed Manyan"):
                    header_supplement(Path(tmp))
                path.write_bytes(original)

    def test_published_subjects_and_full_translation_unit_pins(self):
        from manyan_header_audit import REVIEWED_SUBJECTS, REVIEWED_TRANSLATION_UNITS
        self.assertEqual(REVIEWED_SUBJECTS, {
            "x64": "6886ad7067e68249eb80eafc53c2e907fa679c1ab80105264f68c26ed3a170ee",
            "arm64": "1352fc909db8f6ea8b033b6abd3c06dd73136200603d6d4d0e1b0c49cd5ad5e1",
        })
        self.assertEqual(REVIEWED_TRANSLATION_UNITS, {
            "x64": "f3d78c649b5803f1b39cd73bc1af6e52c579e9f866d9d15882310461b4daeb14",
            "arm64": "696ce72d2f19538c1993a3bc3fe96520639f4c7a53cb6ca566a14b2d7ed4ed50",
        })

    def test_make_paths(self):
        text = TARGET + ": manyan.c \\\n /tool/space\\ path.h /tool/hash\\#name.h /tool/price$$.h\n"
        self.assertEqual(dependency_paths(text), ["manyan.c", "/tool/space path.h",
                                                  "/tool/hash#name.h", "/tool/price$.h"])
        for malformed in ("wrong: a", TARGET + ": ", TARGET + ": a\nother: b",
                          TARGET + ": \\", TARGET + ": ${VAR}", TARGET + ": a#b"):
            with self.subTest(malformed=malformed), self.assertRaises(RuntimeError):
                dependency_paths(malformed)

    def test_inventory_and_pinned_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            work = base / "project"
            work.mkdir()
            root = base / "toolchain"
            root.mkdir()
            (work / "manyan.c").write_bytes(b"source")
            (root / "header.h").write_bytes(b"/* Copyright Example. */\n")
            pins = {"manyan.c": hashlib.sha256(b"source").hexdigest()}
            rule = f"{TARGET}: manyan.c {root / 'header.h'}"
            observed = inventory(rule, work, root, pins, "manyan.c")
            self.assertEqual(set(observed["project"]), {"manyan.c"})
            self.assertEqual(observed["toolchain"]["header.h"]["sha256"],
                             hashlib.sha256(b"/* Copyright Example. */\n").hexdigest())
            self.assertIn("Copyright Example", observed["noticeObservations"][0]["comment"])
            foreign = base / "foreign.h"
            foreign.write_bytes(b"outside")
            (root / "link.h").symlink_to(foreign)
            (work / "unknown.h").write_bytes(b"unknown")
            for changed in (rule + f" {foreign}", rule + f" {root / 'link.h'}",
                            rule + " unknown.h", f"{TARGET}: {root / 'header.h'}",
                            f"{TARGET}: manyan.c"):
                with self.subTest(changed=changed), self.assertRaises(RuntimeError):
                    inventory(changed, work, root, pins, "manyan.c")
            (work / "manyan.c").write_bytes(b"mutated")
            with self.assertRaisesRegex(RuntimeError, "hash changed"):
                inventory(rule, work, root, pins, "manyan.c")


    def test_reviewed_observation_requires_per_unit_paths_hashes_and_notices(self):
        units = {
            "manyan.c": {"project": {"manyan.c": {"bytes": 1, "sha256": "a" * 64}},
                         "toolchain": {"header.h": {"bytes": 1, "sha256": "b" * 64}},
                         "noticeObservations": [{"paths": ["header.h"], "comment": "Copyright fixture"}]},
            "manyan-std.c": {"project": {"manyan-std.c": {"bytes": 1, "sha256": "c" * 64}},
                             "toolchain": {"other.h": {"bytes": 1, "sha256": "d" * 64}},
                             "noticeObservations": []},
        }
        digest = hashlib.sha256(json.dumps(units, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        with patch("manyan_header_audit.REVIEWED_TRANSLATION_UNITS", {"x64": digest}):
            self.assertEqual(check_reviewed_observation("x64", units), digest)
            with self.assertRaisesRegex(RuntimeError, "inventory changed"):
                check_reviewed_observation("arm64", units)
            for kind in ("header hash", "header key", "project hash", "notice", "unit assignment"):
                altered = copy.deepcopy(units)
                v = altered["manyan.c"]
                if kind == "header hash":
                    v["toolchain"]["header.h"]["sha256"] = "e" * 64
                elif kind == "header key":
                    v["toolchain"]["new.h"] = v["toolchain"].pop("header.h")
                elif kind == "project hash":
                    v["project"]["manyan.c"]["sha256"] = "f" * 64
                elif kind == "notice":
                    v["noticeObservations"][0]["comment"] += "."
                else:
                    v["toolchain"], altered["manyan-std.c"]["toolchain"] = altered["manyan-std.c"]["toolchain"], v["toolchain"]
                with self.subTest(kind=kind), self.assertRaisesRegex(RuntimeError, "inventory changed"):
                    check_reviewed_observation("x64", altered)


    def test_observed_comment_index_preserves_paths_and_rejects_changed_evidence(self):
        units = {
            "manyan.c": {"toolchain": {"a.h": {}}, "noticeObservations": [
                {"paths": ["a.h"], "comment": "/* Copyright A */"}]},
            "manyan-std.c": {"toolchain": {"b.h": {}}, "noticeObservations": [
                {"paths": ["b.h"], "comment": "/* Copyright A */"}]},
        }
        digest = hashlib.sha256(json.dumps(units, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        observations = {
            arch: {"arch": arch, "zigVersion": "0.17.1", "sourceCommit": "a" * 40,
                   "binarySha256": subject,
                   "compileFlags": ["-D__USE_MINGW_SETJMP_NON_SEH", "-target", target,
                                    "-O2", "-std=c11", "-static", "-g0"],
                   "translationUnits": copy.deepcopy(units)}
            for arch, subject, target in (("x64", "b" * 64, "x86_64-windows-gnu"),
                                         ("arm64", "c" * 64, "aarch64-windows-gnu"))
        }
        with patch("manyan_header_audit.REVIEWED_TRANSLATION_UNITS", {"x64": digest, "arm64": digest}), \
             patch("manyan_header_audit.REVIEWED_SUBJECTS", {"x64": "b" * 64, "arm64": "c" * 64}):
            result = render_observed_notices(observations)
            self.assertEqual(result.count(b"/* Copyright A */"), 1)
            self.assertIn(b"a.h [arm64/manyan.c, x64/manyan.c]", result)
            self.assertIn(b"b.h [arm64/manyan-std.c, x64/manyan-std.c]", result)
            with tempfile.TemporaryDirectory() as tmp:
                directory = Path(tmp)
                for arch, evidence in observations.items():
                    (directory / arch).mkdir()
                    (directory / arch / "observed-headers.json").write_text(json.dumps(evidence))
                index = directory / "index.txt"
                index.write_bytes(result)
                verify_observed_notices(directory, index, "a" * 40)
                with self.assertRaisesRegex(RuntimeError, "expected workflow commit"):
                    verify_observed_notices(directory, index, "f" * 40)
                index.write_bytes(result + b"changed")
                with self.assertRaisesRegex(RuntimeError, "index differs"):
                    verify_observed_notices(directory, index)
            for field, value in (("binarySha256", "d" * 64), ("zigVersion", "0.15.2"),
                                 ("compileFlags", []), ("sourceCommit", "f" * 40),
                                 ("arch", "arm64")):
                altered = copy.deepcopy(observations)
                altered["x64"][field] = value
                with self.subTest(field=field), self.assertRaises(RuntimeError):
                    render_observed_notices(altered)
            with self.assertRaisesRegex(RuntimeError, "Both reviewed architectures"):
                render_observed_notices({"x64": observations["x64"]})
            altered = copy.deepcopy(observations)
            altered["x64"]["translationUnits"]["manyan.c"]["noticeObservations"][0]["comment"] += "!"
            with self.assertRaisesRegex(RuntimeError, "inventory changed"):
                render_observed_notices(altered)


if __name__ == "__main__":
    unittest.main()
