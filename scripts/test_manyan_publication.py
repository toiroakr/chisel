"""Exercise publication state transitions without network, tokens, or mutation."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parent
NAMES = ("x64.exe", "arm64.exe", "manyan.txt", "mingw-w64.txt", "zig.txt", "README.md")
GH = r'''
import json, os, pathlib, shutil, sys
args = sys.argv[1:]
root = pathlib.Path(os.environ["FAKE_ROOT"])
state = root / "state"
calls = root / "calls"
with calls.open("a") as log: log.write(" ".join(args) + "\n")
mode = state.read_text()
assets = root / "assets"
def value(flag): return args[args.index(flag)+1]
if args[:1] == ["api"]:
    if args[1].endswith("immutable-releases"):
        print(json.dumps({"enabled": os.environ["IMMUTABLE"] == "true"}))
    elif mode == "missing":
        print("gh: Not Found (HTTP 404)", file=sys.stderr)
        sys.exit(1)
    elif mode == "apierror":
        print("gh: Server Error (HTTP 500)", file=sys.stderr)
        sys.exit(1)
    else:
        print(json.dumps({"draft": mode == "draft", "immutable": mode == "published"}))
elif args[:2] == ["release", "view"]:
    if mode == "missing":
        print("release not found", file=sys.stderr)
        sys.exit(1)
    print(json.dumps({"isDraft": mode == "draft", "assets": [{"name": p.name} for p in assets.iterdir()]}))
elif args[:2] == ["release", "create"]:
    state.write_text("draft")
elif args[:2] == ["release", "upload"]:
    src = pathlib.Path(args[-1])
    assert not (assets / src.name).exists()
    shutil.copyfile(src, assets / src.name)
elif args[:2] == ["release", "download"]:
    shutil.copyfile(assets / value("--pattern"), pathlib.Path(value("--dir")) / value("--pattern"))
elif args[:2] == ["release", "edit"]:
    state.write_text("published")
elif args[:2] in (["release", "verify"], ["release", "verify-asset"]):
    assert mode == "published"
elif args[:2] == ["attestation", "verify"]:
    assert "--signer-workflow" in args and "--source-ref" in args
else: raise RuntimeError(args)
'''

class Publication(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = root = Path(self.tmp.name)
        (root / "src").mkdir()
        (root / "scripts").mkdir()
        (root / "licenses").mkdir()
        (root / "bin").mkdir()
        (root / "assets").mkdir()
        (root / "temp" / "manyan-candidate").mkdir(parents=True)
        (root / "src/manyan-windows.json").write_text(json.dumps({
            "releaseTag": "fixture", "version": "0", "targets": {
                "x64": {"name": "x64.exe"}, "arm64": {"name": "arm64.exe"}}
        }))
        for name in NAMES[:2]:
            (root / "temp/manyan-candidate" / name).write_bytes(name.encode())
        for name in NAMES[2:]:
            (root / "licenses" / name).write_bytes(name.encode())
        for file in ("prepare-manyan-attestation.sh", "publish-manyan-windows.sh"):
            shutil.copyfile(SCRIPTS / file, root / "scripts" / file)
        (root / "scripts/build-manyan-windows.py").write_text(
            "import sys,pathlib\np=pathlib.Path(sys.argv[-1]);assert all((p/n).read_bytes()==n.encode() for n in ('x64.exe','arm64.exe'))\n")
        gh = root / "bin/gh"
        gh.write_text("#!/usr/bin/env python3\n" + GH)
        gh.chmod(0o755)
        self.env = dict(os.environ, PATH=str(root / "bin") + os.pathsep + os.environ["PATH"],
                        FAKE_ROOT=str(root), RUNNER_TEMP=str(root / "temp"),
                        GITHUB_OUTPUT=str(root / "output"), GITHUB_REPOSITORY="owner/repo",
                        GITHUB_SHA="commit", ATTESTATION_TOKEN="test", IMMUTABILITY_TOKEN="test",
                        IMMUTABLE="true")

    def populate(self, mode):
        (self.root / "state").write_text(mode)
        for name in NAMES:
            (self.root / "assets" / name).write_bytes(name.encode())

    def run_script(self, name, success=True):
        p = subprocess.run(["bash", "scripts/" + name], cwd=self.root, env=self.env,
                           text=True, capture_output=True)
        self.assertEqual(p.returncode == 0, success, p.stdout + p.stderr)
        return (self.root / "calls").read_text()

    def test_published_uses_original_signed_notices(self):
        self.populate("published")
        (self.root / "licenses/README.md").write_text("later README")
        calls = self.run_script("publish-manyan-windows.sh")
        self.assertNotIn("release upload", calls)
        self.assertNotIn("release edit", calls)
        self.assertEqual(calls.count("release verify-asset"), 6)
        self.assertEqual(calls.count("attestation verify"), 2)

    def test_published_candidate_reuses_verified_provenance(self):
        self.populate("published")
        self.run_script("prepare-manyan-attestation.sh")
        self.assertIn("attest=false", (self.root / "output").read_text())

    def test_draft_checks_all_assets_and_immutable_before_publish(self):
        self.populate("draft")
        calls = self.run_script("publish-manyan-windows.sh")
        self.assertEqual((self.root / "state").read_text(), "published")
        self.assertEqual(calls.count("--source-digest commit"), 2)
        self.assertEqual(calls.count("immutable-releases"), 2)
        self.assertNotIn("release upload", calls)

    def test_missing_release_uploads_only_after_provenance_and_preflight(self):
        (self.root / "state").write_text("missing")
        calls = self.run_script("publish-manyan-windows.sh")
        self.assertEqual((self.root / "state").read_text(), "published")
        self.assertEqual(calls.count("release upload"), 6)
        self.assertLess(calls.index("attestation verify"), calls.index("release upload"))
        self.assertLess(calls.index("immutable-releases"), calls.index("release create"))

    def test_unprotected_draft_never_publishes(self):
        self.populate("draft")
        self.env["IMMUTABLE"] = "false"
        calls = self.run_script("publish-manyan-windows.sh", success=False)
        self.assertNotIn("release edit", calls)

    def test_mismatched_draft_never_publishes(self):
        self.populate("draft")
        (self.root / "assets/x64.exe").write_bytes(b"tampered")
        calls = self.run_script("publish-manyan-windows.sh", success=False)
        self.assertNotIn("release edit", calls)

    def test_api_error_does_not_create_release(self):
        (self.root / "state").write_text("apierror")
        calls = self.run_script("publish-manyan-windows.sh", success=False)
        self.assertNotIn("release create", calls)

if __name__ == "__main__":
    unittest.main()
