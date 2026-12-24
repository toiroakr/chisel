"""Describe candidate-vs-base audit policy identity; PR results remain advisory."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
POLICY = (
    ".github/workflows/security-audit.yml",
    "scripts/audit-native-advisories.py",
    "scripts/test_audit_native_advisories.py",
    "scripts/security-audit-policy.py",
    "scripts/test_security_audit_policy.py",
    "scripts/audit-spdx-validator.sh",
    "scripts/test_audit_spdx_validator.py",
)
SHA = re.compile(r"[a-f0-9]{40}")


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root, stderr=subprocess.STDOUT)


def report(root, event, ref, sha, base=None):
    if not isinstance(sha, str) or not SHA.fullmatch(sha) or git(root, "rev-parse", "HEAD").decode().strip() != sha:
        raise ValueError("Audit checkout does not match the event commit")
    result = {"event": event, "ref": ref, "checkedCommit": sha,
              "policyPaths": list(POLICY), "baseCommit": None, "changedPolicyPaths": []}
    if event == "pull_request":
        if not isinstance(base, str) or not SHA.fullmatch(base):
            raise ValueError("Missing exact pull-request base commit")
        if subprocess.run(["git", "cat-file", "-e", f"{base}^{{commit}}"], cwd=root,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            # The repository is public, checkout uses no persisted credential.
            # Fetch the exact event base rather than an advancing branch name.
            git(root, "fetch", "--no-tags", "--depth=1", "origin", base)
        if git(root, "cat-file", "-t", base).strip() != b"commit":
            raise ValueError("Base must be an exact commit")
        changed = git(root, "diff", "--name-only", "-z", base, sha, "--", *POLICY).decode().split("\0")
        result.update(baseCommit=base, changedPolicyPaths=sorted(p for p in changed if p))
        result["scope"] = "pr-candidate-policy-changed" if result["changedPolicyPaths"] else "pr-policy-matches-base"
    elif ref == "refs/heads/main" and event in {"push", "schedule", "workflow_dispatch"}:
        result["scope"] = "main-policy-scan"
    else:
        result["scope"] = "non-main-advisory"
    # Even a matching-policy PR artifact is produced by a workflow whose
    # definition is selected from the PR. Never assert independent trust.
    result["authoritativePRGate"] = False
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    result = report(ROOT, os.environ["GITHUB_EVENT_NAME"], os.environ["GITHUB_REF"],
                    os.environ["GITHUB_SHA"], os.environ.get("AUDIT_BASE_SHA"))
    args.out.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Audit policy scope:", result["scope"])
    print("PR scan artifacts are advisory; review policy changes and verify the canonical main run.")


if __name__ == "__main__":
    main()
