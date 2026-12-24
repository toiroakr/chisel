import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("policy", Path(__file__).with_name("security-audit-policy.py"))
policy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(policy)


# Independent expected audit entry points; do not derive this fixture from POLICY.
EXPECTED_POLICY = (
    ".github/workflows/security-audit.yml",
    "scripts/audit-native-advisories.py",
    "scripts/test_audit_native_advisories.py",
    "scripts/security-audit-policy.py",
    "scripts/test_security_audit_policy.py",
    "scripts/audit-spdx-validator.sh",
    "scripts/test_audit_spdx_validator.py",
)


class PolicyTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Policy Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        for path in EXPECTED_POLICY:
            p = self.root / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("initial policy\n")
        self.base = self.commit()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root).decode().strip()

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def test_every_expected_policy_path_is_reported(self):
        self.assertEqual(set(policy.POLICY), set(EXPECTED_POLICY))
        self.assertEqual(len(policy.POLICY), len(EXPECTED_POLICY))
        previous = self.base
        for path in EXPECTED_POLICY:
            with self.subTest(path=path):
                (self.root / path).write_text("changed\\n")
                head = self.commit()
                result = policy.report(self.root, "pull_request", "refs/pull/1/merge", head, previous)
                self.assertEqual(result["changedPolicyPaths"], [path])
                self.assertEqual(result["scope"], "pr-candidate-policy-changed")
                previous = head

    def test_pr_policy_comparison(self):
        (self.root / "package-lock.json").write_text("{}")
        head = self.commit()
        self.assertEqual(policy.report(self.root, "pull_request", "refs/pull/1/merge", head, self.base)["scope"],
                         "pr-policy-matches-base")
        path = "scripts/audit-native-advisories.py"
        (self.root / path).write_text("changed\n")
        head = self.commit()
        r = policy.report(self.root, "pull_request", "refs/pull/1/merge", head, self.base)
        self.assertEqual(r["changedPolicyPaths"], [path])
        self.assertEqual(r["scope"], "pr-candidate-policy-changed")
        self.assertFalse(r["authoritativePRGate"])

    def test_checkout_identity_and_main_classification(self):
        for wrong in ("bad", "a" * 40):
            with self.assertRaises(ValueError):
                policy.report(self.root, "push", "refs/heads/main", wrong)
        with self.assertRaises(ValueError):
            policy.report(self.root, "pull_request", "refs/pull/1/merge", self.base, "main")
        for event in ("push", "schedule", "workflow_dispatch"):
            result = policy.report(self.root, event, "refs/heads/main", self.base)
            self.assertEqual(result["scope"], "main-policy-scan")
            self.assertIsNone(result["baseCommit"])
        self.assertEqual(policy.report(self.root, "workflow_dispatch", "refs/heads/other", self.base)["scope"], "non-main-advisory")

    def test_bootstrap_policy_is_not_trusted(self):
        path = ".github/workflows/security-audit.yml"
        (self.root / path).unlink()
        head = self.commit()
        r = policy.report(self.root, "pull_request", "refs/pull/1/merge", head, self.base)
        self.assertEqual(r["scope"], "pr-candidate-policy-changed")
        self.assertEqual(r["changedPolicyPaths"], [path])


if __name__ == "__main__":
    unittest.main()
