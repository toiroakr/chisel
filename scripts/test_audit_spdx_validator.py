import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("audit-spdx-validator.sh").resolve()
COUNTS = {key: 0 for key in ("info", "low", "moderate", "high", "critical", "total")}
REPORT = {"auditReportVersion": 2, "vulnerabilities": {},
          "metadata": {"vulnerabilities": COUNTS, "dependencies": {
              "prod": 2, "dev": 0, "optional": 0, "peer": 0, "peerOptional": 0, "total": 1}}}


class SPDXValidatorAuditTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.metadata = self.root / "scripts/spdx"
        self.metadata.mkdir(parents=True)
        self.package = b'{"name":"fixture","private":true}\n'
        self.lock = b'{"name":"fixture","lockfileVersion":3,"packages":{"":{},"node_modules/example":{"version":"1.0.0"}}}\n'
        (self.metadata / "package.json").write_bytes(self.package)
        (self.metadata / "package-lock.json").write_bytes(self.lock)
        (self.metadata / ".npmrc").write_text("registry=https://example.invalid\n")
        bin_dir = self.root / "bin"
        bin_dir.mkdir()
        self.trace = self.root / "trace.json"
        self.report = self.root / "report.json"
        npm = bin_dir / "npm"
        npm.write_text("""#!/usr/bin/env python3
import json, os, pathlib, sys
p = pathlib.Path.cwd()
pathlib.Path(os.environ['TRACE']).write_text(json.dumps({
    'args': sys.argv[1:],
    'cwd': str(p),
    'package': (p/'package.json').read_text(),
    'lock': (p/'package-lock.json').read_text(),
    'repoConfig': (p/'.npmrc').exists(),
    'userConfig': pathlib.Path(os.environ['NPM_CONFIG_USERCONFIG']).read_text(),
    'globalConfig': pathlib.Path(os.environ['NPM_CONFIG_GLOBALCONFIG']).read_text(),
}))
print(os.environ['AUDIT_REPORT'], end='')
sys.exit(int(os.environ['AUDIT_STATUS']))
""")
        npm.chmod(0o700)
        self.env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ["PATH"],
                        TRACE=str(self.trace))

    def run_audit(self, report=None, status=0, report_path=None):
        if report is None:
            report = json.dumps(REPORT)
        return subprocess.run(["bash", str(SCRIPT), str(report_path or self.report)], cwd=self.root,
                              env=dict(self.env, AUDIT_REPORT=report, AUDIT_STATUS=str(status)),
                              capture_output=True, text=True)

    def test_exact_metadata_isolated_and_all_dependencies_audited(self):
        self.assertEqual(self.run_audit(report_path=self.report.relative_to(self.root)).returncode, 0)
        trace = json.loads(self.trace.read_text())
        self.assertEqual(trace["args"], [
            "audit", "--package-lock-only", "--ignore-scripts",
            "--registry=https://registry.npmjs.org/", "--audit-level=low", "--json"
        ])
        self.assertNotEqual(trace["cwd"], str(self.metadata))
        self.assertFalse(Path(trace["cwd"]).exists())
        self.assertEqual(trace["package"].encode(), self.package)
        self.assertEqual(trace["lock"].encode(), self.lock)
        self.assertFalse(trace["repoConfig"])
        self.assertEqual(trace["userConfig"], "")
        self.assertEqual(trace["globalConfig"], "")
        self.assertEqual(json.loads(self.report.read_text())["metadata"]["vulnerabilities"], COUNTS)

    def test_failure_and_invalid_or_nonzero_report_fail_closed(self):
        for report, status in [
            ("", 0), ("{}", 0), ("not JSON", 0), ('{"error":"registry"}', 1),
            (json.dumps({**REPORT, "metadata": {**REPORT["metadata"], "vulnerabilities": {**COUNTS, "low": 1, "total": 1}}}), 0),
            (json.dumps(REPORT), 7),
            (json.dumps({k: v for k, v in REPORT.items() if k != "auditReportVersion"}), 0),
            (json.dumps({**REPORT, "auditReportVersion": 1}), 0),
            (json.dumps({k: v for k, v in REPORT.items() if k != "vulnerabilities"}), 0),
            (json.dumps({**REPORT, "vulnerabilities": []}), 0),
            (json.dumps({**REPORT, "vulnerabilities": {"ajv": {"severity": "low"}}}), 0),
            (json.dumps({**REPORT, "metadata": {"vulnerabilities": COUNTS}}), 0),
            (json.dumps({**REPORT, "metadata": {**REPORT["metadata"], "dependencies": {
                **REPORT["metadata"]["dependencies"], "total": 0}}}), 0),
            (json.dumps({**REPORT, "metadata": {**REPORT["metadata"], "dependencies": {
                **REPORT["metadata"]["dependencies"], "total": 2}}}), 0),
        ]:
            with self.subTest(report=report, status=status):
                self.assertNotEqual(self.run_audit(report, status).returncode, 0)
                self.assertTrue(self.report.stat().st_size)

    def test_missing_or_symlink_metadata_does_not_scan(self):
        lock = self.metadata / "package-lock.json"
        lock.unlink()
        self.assertNotEqual(self.run_audit().returncode, 0)
        self.assertFalse(self.trace.exists())
        outside = self.root / "outside.json"
        outside.write_bytes(self.lock)
        lock.symlink_to(outside)
        self.assertNotEqual(self.run_audit().returncode, 0)
        self.assertFalse(self.trace.exists())


if __name__ == "__main__":
    unittest.main()
