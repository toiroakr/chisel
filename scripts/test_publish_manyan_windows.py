"""Test the Manyan release gates without writing to GitHub."""
import hashlib
import importlib.util
import json
import os
import subprocess
import shutil
import pathlib
import tempfile
import unittest
import urllib.error
from unittest import mock

import release_pr

spec = importlib.util.spec_from_file_location("publisher", pathlib.Path(__file__).with_name("publish-manyan-windows.py"))
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


state_spec = importlib.util.spec_from_file_location("package_state", pathlib.Path(__file__).with_name("package-release-state.py"))
state = importlib.util.module_from_spec(state_spec)
state_spec.loader.exec_module(state)


class PackageReleaseVerificationTests(unittest.TestCase):
    def test_only_superseded_release_pr_updates_are_suppressed(self):
        workflow = (pathlib.Path(__file__).parents[1] / ".github/workflows/release.yml").read_text()
        check = workflow.split("        id: versioning\n", 1)[1]
        guard, remaining = check.split("      - name: Create Release PR or Publish", 1)
        self.assertIn("steps.preverified-tag.outputs.tag != '' && hashFiles('.changeset/*.md', '!.changeset/README.md') != ''", guard)
        self.assertIn("if: steps.versioning.outputs.superseded != 'true'", remaining.split("        uses:", 1)[0])
        self.assertIn("run: python3 scripts/release_pr.py", guard)
        for status in ("ahead", "identical", "behind", "diverged", ""):
            with mock.patch.object(release_pr, "api", side_effect=[[], {"status": status}]), \
                    mock.patch.dict(os.environ, GITHUB_REPOSITORY="owner/repo"):
                if status in ("ahead", "identical"):
                    self.assertEqual(release_pr.preflight("sha")[0], status == "ahead")
                else:
                    with self.assertRaises(ValueError):
                        release_pr.preflight("sha")[0]

    def test_only_an_identical_recreation_is_reported_and_no_pr_is_closed(self):
        repo = "owner/repo"
        pr = {"head": {"repo": {"full_name": repo}, "ref": "changeset-release/main", "sha": "version"},
              "base": {"ref": "main", "repo": {"full_name": repo}}, "user": {"id": 271965483, "type": "Bot"},
              "state": "open", "merged": False, "draft": False}
        pr["head"]["sha"] = "b" * 40
        ref = {"object": {"sha": "c" * 40}}
        old = {**pr, "state": "closed", "merged": True, "merge_commit_sha": "c" * 40}
        commit = {"parents": [{"sha": "original"}], "tree": {"sha": "same"}}
        results = [ref, old, pr, commit, commit]
        with tempfile.TemporaryDirectory() as tmp:
            summary = pathlib.Path(tmp) / "summary"
            with mock.patch.dict(os.environ, GITHUB_REPOSITORY=repo, GITHUB_STEP_SUMMARY=str(summary)):
                with mock.patch.object(release_pr, "api", side_effect=results) as api:
                    with self.assertRaisesRegex(ValueError, "duplicates the tree"):
                        release_pr.reconcile("original", "100", "101")
                    self.assertEqual(api.call_count, 5)
                    self.assertIn("Release PR #101 at " + "b" * 40, summary.read_text())
                summary.unlink()
                for index, change in [(1, {"merged": False}), (1, {"merge_commit_sha": "other"}),
                                      (2, {"draft": True}), (2, {"user": {"id": 5}}),
                                      (3, {"parents": [{"sha": "other"}]}), (4, {"tree": {"sha": "new"}})]:
                    changed = results.copy()
                    changed[index] = {**changed[index], **change}
                    with mock.patch.object(release_pr, "api", side_effect=changed):
                        with self.assertRaises(ValueError):
                            release_pr.reconcile("original", "100", "101")
                        self.assertFalse(summary.exists())
                with mock.patch.object(release_pr, "api", return_value=ref):
                    with self.assertRaisesRegex(ValueError, "during the update"):
                        release_pr.reconcile("original", "100", "100")
                with mock.patch.object(release_pr, "api", return_value={"object": {"sha": "original"}}):
                    release_pr.reconcile("original", "100", "100")
                    release_pr.reconcile("original", "", "101")

    def test_duplicate_is_reported_after_lost_creation_response_and_on_rerun(self):
        repo = "owner/repo"
        pr = {"head": {"repo": {"full_name": repo}, "ref": "changeset-release/main", "sha": "version"},
              "base": {"ref": "main", "repo": {"full_name": repo}}, "user": {"id": 271965483, "type": "Bot"},
              "number": 101, "state": "open"}
        commit = {"tree": {"sha": "same"}}
        checks = [pr, {"object": {"sha": "main"}}, commit, commit]
        with mock.patch.dict(os.environ, GITHUB_REPOSITORY=repo):
            with mock.patch.object(release_pr, "api", side_effect=[[pr], *checks]):
                with self.assertRaisesRegex(ValueError, "already matches main"):
                    release_pr.check_write("original", "100", "")
            with mock.patch.object(release_pr, "api", side_effect=[[pr], {"status": "ahead"}, *checks]):
                with self.assertRaisesRegex(ValueError, "already matches main"):
                    release_pr.preflight("original")

    def test_following_publish_reports_a_duplicate_left_by_a_cancelled_version_job(self):
        workflow = (pathlib.Path(__file__).parents[1] / ".github/workflows/release.yml").read_text()
        start = workflow.index("Report any stale version PR after publication")
        self.assertGreater(start, workflow.index("Verify the immutable package release if present"))
        step = workflow[start:workflow.index("  package-sbom:", start)]
        self.assertIn("if: ${{ !cancelled() && steps.changesets.outcome == 'success' && steps.changesets.outputs.pr-number == '' }}", step)
        self.assertIn("if ! python3 scripts/release_pr.py inspect; then", step)
        self.assertIn("::warning::", step)
        self.assertNotIn("continue-on-error", workflow)
        self.assertNotIn("success()", step)
        with mock.patch.object(release_pr, "open_release", return_value="101"), \
                mock.patch.object(release_pr, "inspect_existing", side_effect=ValueError("duplicate")) as inspect:
            with self.assertRaisesRegex(ValueError, "duplicate"):
                release_pr.inspect_after_publication()
            inspect.assert_called_once_with("101")
        with mock.patch.object(release_pr, "open_release", return_value=""), \
                mock.patch.object(release_pr, "inspect_existing") as inspect:
            release_pr.inspect_after_publication()
            inspect.assert_not_called()

    def test_rerun_detects_the_squash_after_an_unrelated_main_commit(self):
        repo = "owner/repo"
        pr = {"head": {"repo": {"full_name": repo}, "ref": "changeset-release/main", "sha": "version"},
              "base": {"ref": "main", "repo": {"full_name": repo}}, "user": {"id": 271965483, "type": "Bot"},
              "number": 101, "state": "open"}
        commit = {"parents": [{"sha": "original"}], "tree": {"sha": "same"}}
        checks = [[pr], {"status": "ahead"}, pr, {"object": {"sha": "newer"}}, commit,
                  {"tree": {"sha": "different"}}]
        with mock.patch.dict(os.environ, GITHUB_REPOSITORY=repo):
            for history in (["unrelated", "squash"], ["squash", "unrelated"], ["unrelated"]):
                latest = "0.9.5" if "squash" in history else "0.9.4"
                with mock.patch.object(release_pr, "api", side_effect=checks), \
                        mock.patch.object(release_pr, "package_version", side_effect=["0.9.4", latest]) as versions, \
                        mock.patch.object(release_pr, "notes", side_effect=[{"a.md": "one"}, {}, {"a.md": "one"}]):
                    if latest == "0.9.4":
                        self.assertEqual(release_pr.preflight("original"), (True, "101"))
                    else:
                        with self.assertRaisesRegex(ValueError, "earlier main release"):
                            release_pr.preflight("original")
                    self.assertEqual(versions.call_args_list, [mock.call("original"), mock.call("newer")])

    def test_reverted_or_edited_changeset_is_stale_even_if_package_version_did_not_change(self):
        original = {"a.md": "one"}
        for head, current in [({}, {}), ({}, {"a.md": "two"}), (original, original)]:
            with mock.patch.object(release_pr, "notes", side_effect=[original, head, current]):
                with self.assertRaisesRegex(ValueError, "Stale release PR"):
                    release_pr.verify_notes("before", "candidate", "main")

    def test_new_notes_leave_the_superseded_job_free_to_verify_the_published_package(self):
        with mock.patch.object(release_pr, "notes", side_effect=[{"a.md": "one"}, {}, {"a.md": "one", "b.md": "two"}]), \
                mock.patch("builtins.print") as warning:
            release_pr.verify_notes("parent", "head", "main")
            self.assertIn("::warning::", warning.call_args.args[0])
        workflow = (pathlib.Path(__file__).parents[1] / ".github/workflows/release.yml").read_text()
        self.assertIn("!cancelled() && needs.release.outputs.verified_package_tag != '' &&", workflow)
        self.assertIn("(needs.release.result == 'success' || needs.release.outputs.inspection_failure == 'true')", workflow)
        self.assertIn("steps.preverified-tag.outputs.tag != '' && (steps.versioning.outcome == 'failure' ||", workflow)
        self.assertIn("(steps.changesets.outcome == 'success' && steps.reconcile.outcome == 'failure'))", workflow)
        self.assertIn("id: reconcile", workflow)
        self.assertIn("Track the current main Release", workflow)

    def test_empty_note_only_success_still_checks_the_withdrawn_release(self):
        workflow = (pathlib.Path(__file__).parents[1] / ".github/workflows/release.yml").read_text()
        step = workflow.split("Report any stale version PR after publication", 1)[1].split("  package-sbom:", 1)[0]
        self.assertNotIn("steps.versioning.outcome", step)
        self.assertIn("steps.changesets.outputs.pr-number == ''", step)
        notes = [{"feature.md": "patch"}, {}, {"empty.md": "empty"}]
        with mock.patch.object(release_pr, "notes", side_effect=notes):
            with self.assertRaisesRegex(ValueError, "Stale release PR"):
                release_pr.verify_notes("parent", "version", "main")

    def test_unverified_version_rejects_even_an_empty_changeset_before_the_action(self):
        workflow = (pathlib.Path(__file__).parents[1] / ".github/workflows/release.yml").read_text()
        before = workflow.split("      - name: Create Release PR or Publish", 1)[0]
        step = before.split("      - name: Require a clean publication input", 1)[1].split("      - name:", 1)[0]
        self.assertIn("if: steps.preverified-tag.outputs.tag == ''", step)
        script = step.split("        run: |\n", 1)[1]
        with tempfile.TemporaryDirectory() as tmp:
            notes = pathlib.Path(tmp) / ".changeset"
            notes.mkdir()
            (notes / "README.md").write_text("docs")
            (notes / "config.json").write_text("{}")
            subprocess.run(["bash", "-ec", script], cwd=tmp, check=True)
            (notes / "empty.md").write_text("---\n---\n")
            self.assertEqual(subprocess.run(["bash", "-ec", script], cwd=tmp, capture_output=True).returncode, 1)

    def test_missing_main_publication_fails_even_if_changesets_reports_no_publication(self):
        workflow = (pathlib.Path(__file__).parents[1] / ".github/workflows/release.yml").read_text()
        step = workflow.split("        id: postverified-tag", 1)[1].split("      - name:", 1)[0]
        script = step.split("        run: |\n", 1)[1]
        with tempfile.TemporaryDirectory() as tmp:
            for tag, expected in (("v0.9.5", 1), ("v0.9.6", 0)):
                env = {"MAIN_TAG": "v0.9.5", "TAG": tag, "RUNNER_TEMP": tmp, "PACKAGE_PUBLISHED": "false"}
                result = subprocess.run(["bash", "-ec", 'node() { echo "${TAG#v}"; }; gh() { :; }; python() { return 10; }\n' + script],
                                        cwd=tmp, env=env, capture_output=True)
                self.assertEqual(result.returncode, expected, result.stderr)

    def test_old_version_merge_cannot_skip_an_unpublished_version_with_pending_notes(self):
        root = pathlib.Path(__file__).parents[1]
        workflow = (root / ".github/workflows/release.yml").read_text()
        step = workflow.split("        id: changesets", 1)[1].split("      - name:", 1)[0]
        self.assertIn("VERIFIED_TAG: ${{ steps.preverified-tag.outputs.tag }}", step)
        self.assertIn("CURRENT_TAG: ${{ steps.package-release.outputs.tag }}", step)
        self.assertIn("publish-script: bash scripts/publish-ci.sh", step)
        script = root / "scripts/version-release-pr.sh"
        with tempfile.TemporaryDirectory() as tmp:
            guard = pathlib.Path(tmp) / "calls"
            for tag in ("", "v0.9.4", "invalid"):
                env = {"VERIFIED_TAG": tag, "CURRENT_TAG": "v0.9.5", "TRACE": str(guard)}
                result = subprocess.run(["bash", "-c", 'npm() { touch "$TRACE"; }; source "$1"', "test", script],
                                        env=env, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(b"unverified", result.stderr)
                self.assertFalse(guard.exists())

    def test_release_pr_merge_with_an_extra_note_stops_before_versioning(self):
        root = pathlib.Path(__file__).parents[1]
        workflow = (root / ".github/workflows/check.yml").read_text()
        step = workflow.split("      - name: Apply changesets", 1)[1].split("  lean:", 1)[0]
        self.assertIn("github.event_name == 'pull_request' && github.head_ref == 'changeset-release/main'", step)
        script = step.split("        run: |\n", 1)[1]
        with tempfile.TemporaryDirectory() as tmp:
            notes = pathlib.Path(tmp) / ".changeset"
            notes.mkdir()
            (notes / "README.md").write_text("notes")
            (notes / "additional.md").write_text("pending")
            for release, expected in (("true", 1), ("false", 0)):
                result = subprocess.run(["bash", "-ec", "npm() { echo version; }\n" + script],
                                        cwd=tmp, env={"RELEASE_PR": release}, capture_output=True)
                self.assertEqual(result.returncode, expected)
                self.assertEqual(b"version" in result.stdout, release == "false")

    def test_release_pr_rejects_a_note_removed_on_both_branches(self):
        root = pathlib.Path(__file__).parents[1]
        workflow = (root / ".github/workflows/check.yml").read_text()
        step = workflow.split("      - name: Apply changesets", 1)[1].split("  lean:", 1)[0]
        script = step.split("        run: |\n", 1)[1]
        with tempfile.TemporaryDirectory() as tmp:
            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                     "-c", "commit.gpgSign=false", "-c", "core.hooksPath=/dev/null", *args],
                    cwd=tmp, text=True).strip()

            git("init", "-q")
            notes = pathlib.Path(tmp) / ".changeset"
            notes.mkdir()
            (notes / "README.md").write_text("notes")
            note = notes / "release.md"
            note.write_text("patch")
            git("add", ".")
            git("commit", "-qm", "Propose release")
            original = git("rev-parse", "HEAD")
            note.unlink()
            git("commit", "-qam", "Consume note")
            release = git("rev-parse", "HEAD")
            tree = git("rev-parse", "HEAD^{tree}")
            withdrawn = git("commit-tree", tree, "-p", original, "-m", "Withdraw note")
            updated = git("commit-tree", tree, "-p", release, "-p", withdrawn, "-m", "Update PR")
            amended = git("commit-tree", tree, "-p", withdrawn, "-m", "Bump without notes")
            for base, head, expected in ((original, release, 0), (withdrawn, release, 1),
                                         (withdrawn, updated, 1), (withdrawn, amended, 1)):
                merge = git("commit-tree", tree, "-p", base, "-p", head, "-m", "Merge")
                result = subprocess.run(["bash", "-ec", script], cwd=tmp, capture_output=True,
                                        env={"RELEASE_PR": "true", "GITHUB_SHA": merge})
                self.assertEqual(result.returncode, expected, result.stderr)
                if expected:
                    self.assertIn(b"changed", result.stdout)

    def test_concurrent_main_update_stops_generation_and_is_checked_after_the_write(self):
        script = pathlib.Path(__file__).with_name("version-release-pr.sh")
        workflow = (script.parents[1] / ".github/workflows/release.yml").read_text()
        self.assertIn("version-script: bash scripts/version-release-pr.sh", workflow)
        self.assertIn("steps.changesets.outcome == 'failure' || steps.changesets.outputs.pr-number != ''", workflow)
        self.assertIn("run: python3 scripts/release_pr.py check", workflow)
        with tempfile.TemporaryDirectory() as tmp:
            state = pathlib.Path(tmp) / "ref"
            mocks = r"""
                npm() {
                  test "$*" = "run version-packages"
                  echo "$NEW_SHA" > "$REF"
                }
                gh() {
                  test "$*" = "api repos/owner/repo/git/ref/heads/main --jq .object.sha"
                  cat "$REF"
                }
                source "$1"
            """
            sha = "a" * 40
            for updated in (sha, "b" * 40, ""):
                state.write_text(sha)
                env = {"GITHUB_REPOSITORY": "owner/repo", "GITHUB_SHA": sha, "REF": str(state), "NEW_SHA": updated,
                       "VERIFIED_TAG": "v0.9.4", "CURRENT_TAG": "v0.9.4"}
                result = subprocess.run(["bash", "-c", mocks, "test", str(script)], env=env, capture_output=True)
                self.assertEqual(result.returncode == 0, sha == updated, updated)
                self.assertEqual(state.read_text().strip(), updated)

    def test_workflow_verifies_saved_main_tag_before_changesets(self):
        workflow = (pathlib.Path(__file__).parents[1] / ".github/workflows/release.yml").read_text()
        determine = workflow.index('echo "tag=$tag" >> "$GITHUB_OUTPUT"')
        verify = workflow.index("Verify the existing immutable package release before versioning")
        changesets = workflow.index("Create Release PR or Publish")
        self.assertLess(determine, verify)
        self.assertLess(verify, changesets)
        step = workflow[verify:changesets]
        self.assertIn("steps.package-release.outputs.present == 'true'", step)
        self.assertIn("RELEASE_TAG: ${{ steps.package-release.outputs.tag }}", step)
        self.assertIn("GH_TOKEN: ${{ github.token }}", step)
        self.assertIn('bash scripts/verify-immutable-package-release.sh "$RELEASE_TAG"', step)
        post = workflow[workflow.index("Verify the immutable package release if present", changesets):]
        self.assertIn("GH_TOKEN: ${{ github.token }}", post)
        self.assertIn("MAIN_TAG: ${{ steps.package-release.outputs.tag }}", post)
        self.assertIn('bash scripts/verify-immutable-package-release.sh "$tag"', post)
        self.assertNotIn('exec bash scripts/verify-immutable-package-release.sh', post)
        self.assertLess(post.index('bash scripts/verify-immutable-package-release.sh "$tag"'),
                        post.index('echo "tag=$tag" >> "$GITHUB_OUTPUT"'))

    def test_release_job_budget_includes_both_verification_helpers(self):
        workflow = (pathlib.Path(__file__).parents[1] / ".github/workflows/release.yml").read_text()
        release_job = workflow.split("\n  release:\n", 1)[1]
        timeout_minutes = int(release_job.split("    timeout-minutes: ", 1)[1].splitlines()[0])
        # The command-level regression below separately fixes the 12 attempts
        # and 45s + 5s deadline. Allow both helpers and at least 15min headroom.
        self.assertGreaterEqual(timeout_minutes * 60, 2 * (12 * 50 + 11 * 10) + 15 * 60)

    def test_exact_tag_and_repository_read_only_attempts_fail_closed(self):
        script = pathlib.Path(__file__).with_name("verify-immutable-package-release.sh")
        with tempfile.TemporaryDirectory() as tmp:
            directory = pathlib.Path(tmp)
            trace = directory / "trace"
            gh = directory / "gh"
            gh.write_text('#!/bin/sh\nprintf "%s\\n" "$*" >> "$TRACE"\nexit "$GH_EXIT"\n')
            sleep = directory / "sleep"
            sleep_trace = directory / "sleep-trace"
            sleep.write_text('#!/bin/sh\nprintf "%s\\n" "$*" >> "$SLEEP_TRACE"\n')
            timeout_trace = directory / "timeout-trace"
            timeout = directory / "timeout"
            timeout.write_text('#!/bin/sh\nprintf "%s\\n" "$*" >> "$TIMEOUT_TRACE"\nshift 2\nexec "$@"\n')
            gh.chmod(0o755)
            sleep.chmod(0o755)
            timeout.chmod(0o755)
            env = dict(os.environ, PATH=f"{tmp}:{os.environ['PATH']}", TRACE=str(trace),
                       TIMEOUT_TRACE=str(timeout_trace), SLEEP_TRACE=str(sleep_trace), GITHUB_REPOSITORY="owner/repo")
            for code, expected, attempts in [("0", 0, 1), ("1", 1, 12), ("124", 1, 12)]:
                trace.unlink(missing_ok=True)
                timeout_trace.unlink(missing_ok=True)
                sleep_trace.unlink(missing_ok=True)
                result = subprocess.run(["bash", str(script), "v0.9.0"],
                                        env=dict(env, GH_EXIT=code), check=False)
                self.assertEqual(result.returncode, expected)
                self.assertEqual(trace.read_text().splitlines(),
                                 ["release verify v0.9.0 --repo owner/repo"] * attempts)
                self.assertEqual(timeout_trace.read_text().splitlines(),
                                 ["--kill-after=5s 45s gh release verify v0.9.0 --repo owner/repo"] * attempts)

                self.assertEqual(sleep_trace.read_text().splitlines() if sleep_trace.exists() else [],
                                 ["10"] * (attempts - 1))

    @unittest.skipUnless(shutil.which("timeout"), "requires actual GNU timeout")
    def test_real_timeout_terminates_blocked_verifier_and_exhausts_retries(self):
        script = pathlib.Path(__file__).with_name("verify-immutable-package-release.sh")
        with tempfile.TemporaryDirectory() as tmp:
            directory = pathlib.Path(tmp)
            trace = directory / "trace"
            gh = directory / "gh"
            gh.write_text('#!/bin/sh\nprintf "%s\\n" "$*" >> "$TRACE"\n'
                          'trap "" TERM\nexec /bin/sleep 60\n')
            sleep = directory / "sleep"
            sleep.write_text('#!/bin/sh\nprintf "%s\\n" "$*" >> "$SLEEP_TRACE"\n')
            sleep_trace = directory / "sleep-trace"
            timeout = directory / "timeout"
            # Verify the real production deadline arguments, then shorten only
            # the test clock and use GNU timeout to kill a TERM-ignoring child.
            timeout.write_text('#!/bin/sh\n[ "$1" = --kill-after=5s ] && [ "$2" = 45s ] || exit 97\n'
                               'shift 2\nexec "$REAL_TIMEOUT" --kill-after=0.1s 1s "$@"\n')
            for path in (gh, sleep, timeout):
                path.chmod(0o755)
            env = dict(os.environ, PATH=f"{tmp}:{os.environ['PATH']}",
                       TRACE=str(trace), SLEEP_TRACE=str(sleep_trace),
                       REAL_TIMEOUT=shutil.which("timeout"), GITHUB_REPOSITORY="owner/repo")
            result = subprocess.run(["bash", str(script), "v0.9.0"], env=env,
                                    capture_output=True, timeout=30, check=False)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(trace.read_text().splitlines(),
                             ["release verify v0.9.0 --repo owner/repo"] * 12)
            self.assertEqual(sleep_trace.read_text().splitlines(), ["10"] * 11)


class PackageReleaseStateTests(unittest.TestCase):
    def test_valid_absence_and_invalid_data_are_distinct(self):
        self.assertEqual(state.classify([[]], "v1"), 10)
        self.assertEqual(state.classify([[{"tag_name": "v1", "draft": True}]], "v1"), 10)
        for bad in ({}, [], [None], [[{}]], [[{"tag_name": "v1", "draft": "false"}]]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                state.classify(bad, "v1")

    def test_immutable_and_unsafe_states(self):
        good = {"tag_name": "v1", "draft": False, "immutable": True}
        self.assertEqual(state.classify([[good]], "v1"), 0)
        self.assertEqual(state.classify([[good], [good]], "v1"), 2)
        self.assertEqual(state.classify([[{**good, "immutable": False}]], "v1"), 2)
        self.assertEqual(state.classify([[{"tag_name": "v1", "draft": False}]], "v1"), 2)

    def test_npm_version_presence_requires_valid_registry_metadata(self):
        package = {"name": "@owner/package", "version": "2.0.0"}
        old = {"name": package["name"], "version": "1.0.0"}
        valid = {"name": package["name"], "versions": {"1.0.0": old}}
        fetch = mock.Mock(return_value=valid)
        self.assertEqual(state.npm_version_status(package, fetch), 10)
        fetch.assert_called_once_with(package["name"])
        self.assertEqual(state.npm_version_status(package, lambda _: {
            **valid, "versions": {**valid["versions"], "2.0.0": package}
        }), 0)
        for bad in ({}, {**valid, "name": "other"}, {**valid, "versions": {}},
                    {**valid, "versions": {"1.0.0": None}},
                    {**valid, "versions": {"2.0.0": old}}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                state.npm_version_status(package, lambda _: bad)
        for error in (TimeoutError(), urllib.error.HTTPError(
                "https://registry.npmjs.org/package", 404, "Not found", {}, None),
                urllib.error.HTTPError("https://registry.npmjs.org/package", 503, "Unavailable", {}, None)):
            with self.subTest(error=error), self.assertRaises(OSError):
                state.npm_version_status(package, mock.Mock(side_effect=error))


# Keep the expected notice inventory independent of the production mapping.
# Distinct fixture bytes distinguish both the path and the revision.
EXPECTED_NOTICE_PATHS = {
    "manyan.txt": "licenses/manyan.txt",
    "mingw-w64.txt": "licenses/mingw-w64.txt",
    "zig.txt": "licenses/zig.txt",
    "README.md": "licenses/README.md",
}
NOTICE_CONTENTS = {
    "licenses/manyan.txt": b"Manyan MIT notice",
    "licenses/mingw-w64.txt": b"MinGW-w64 notice",
    "licenses/zig.txt": b"Zig notice",
    "licenses/README.md": b"License inventory README",
}
EXPECTED_BINARIES = {"manyan-x64.exe", "manyan-arm64.exe"}
EXPECTED_ASSETS = EXPECTED_BINARIES | EXPECTED_NOTICE_PATHS.keys()


class Tests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.candidate = pathlib.Path(self.tmp.name)
        self.commit = "a" * 40
        self.old = "b" * 40
        self.tag = "manyan-test"
        self.manifest = {"releaseTag": self.tag, "version": "1", "targets": {}}
        for arch in ("x64", "arm64"):
            name = f"manyan-{arch}.exe"
            data = arch.encode()
            (self.candidate / name).write_bytes(data)
            self.manifest["targets"][arch] = {"name": name, "size": len(data), "sha256": hashlib.sha256(data).hexdigest()}
        self.publisher = m.Publisher("owner/repo", self.commit, self.manifest, self.candidate)
        self.state = "absent"
        self.target = self.commit
        self.ref = None
        self.tag_objects = {}
        self.immutable_setting = True
        self.release_immutable = True
        self.remote = {}
        self.starters = {}
        self.calls = []
        self.addCleanup(mock.patch.stopall)
        mock.patch.object(self.publisher, "api", side_effect=self.api).start()
        mock.patch.object(self.publisher, "raw", side_effect=self.raw).start()
        mock.patch.object(self.publisher, "release", side_effect=self.release).start()
        mock.patch.object(self.publisher, "provenance", side_effect=lambda path: self.calls.append(("provenance", path.name))).start()

    def api(self, path, *args):
        if path == "immutable-releases":
            return {"enabled": self.immutable_setting}
        if path.startswith("git/matching-refs/"):
            return [{"ref": f"refs/tags/{self.tag}", "object": self.ref}] if self.ref else []
        if path.startswith("git/tags/"):
            return {"object": self.tag_objects[path.rsplit("/", 1)[1]]}
        if path.startswith("releases?"):
            assets = [{"name": name, "state": "uploaded", "size": len(data)} for name, data in self.remote.items()]
            return [[{"id": 123, "tag_name": self.tag, "draft": self.state == "draft", "immutable": self.release_immutable,
                      "target_commitish": self.target, "assets": assets + list(self.starters.values())}]] if self.state != "absent" else [[]]
        self.fail(path)

    def raw(self, path, ref):
        if path == "src/manyan-windows.json":
            return json.dumps(self.manifest).encode()
        self.assertIn(path, NOTICE_CONTENTS)
        return NOTICE_CONTENTS[path] + b"@" + ref.encode()

    def release(self, command, tag, *args):
        self.assertEqual(tag, self.tag)
        self.calls.append((command, *args))
        if command == "create":
            self.assertEqual(self.state, "absent")
            self.state = "draft"
        elif command == "upload":
            self.assertEqual(self.state, "draft")
            path = pathlib.Path(args[0])
            self.assertNotIn(path.name, self.remote)
            self.remote[path.name] = path.read_bytes()
        elif command == "download":
            name = args[args.index("--pattern") + 1]
            path = pathlib.Path(args[args.index("--dir") + 1]) / name
            path.write_bytes(self.remote[name])
        elif command == "edit":
            self.assertEqual(set(self.remote), EXPECTED_ASSETS)
            for name, path in EXPECTED_NOTICE_PATHS.items():
                self.assertEqual(self.remote[name], NOTICE_CONTENTS[path] + b"@" + self.commit.encode())
            self.assertEqual(self.state, "draft")
            self.state = "published"
            self.ref = {"type": "commit", "sha": self.commit}
        elif command not in ("verify", "verify-asset"):
            self.fail(command)

    def actions(self):
        return [c[0] for c in self.calls]

    def fill_published(self):
        self.state = "published"
        self.ref = {"type": "commit", "sha": self.old}
        self.remote = {n: (self.candidate / n).read_bytes() for n in EXPECTED_BINARIES}
        self.remote.update({n: NOTICE_CONTENTS[p] + b"@" + self.old.encode()
                            for n, p in EXPECTED_NOTICE_PATHS.items()})

    def test_download_retries_server_error_without_reusing_partial_file(self):
        self.fill_published()
        binary = "manyan-arm64.exe"
        attempts = []

        def download(command, tag, *args):
            if command == "download" and binary in args:
                path = pathlib.Path(args[-1]) / binary
                self.assertFalse(path.exists())
                attempts.append(path)
                if len(attempts) == 1:
                    path.write_bytes(b"partial")
                    detail = b"HTTP 500 (https://api.github.com/repos/owner/repo/releases/assets/1)\n"
                    raise subprocess.CalledProcessError(1, "gh", stderr=detail)
            self.release(command, tag, *args)

        self.publisher.release.side_effect = download
        with mock.patch.object(m.time, "sleep") as sleep:
            self.publisher.verify()
        self.assertEqual(len(attempts), 2)
        sleep.assert_called_once()
        self.assertEqual(self.actions().count("verify-asset"), 6)
        self.assertEqual(self.actions().count("provenance"), 2)

    def test_download_only_retries_transient_errors_and_stops(self):
        self.fill_published()
        for detail, count in [(b"HTTP 503 (url)", 3), (b"HTTP 403 (url)", 1), (b"not found", 1), (None, 1)]:
            with self.subTest(detail=detail), mock.patch.object(m.time, "sleep") as sleep:
                self.publisher.release.reset_mock()
                self.publisher.release.side_effect = subprocess.CalledProcessError(1, "gh", stderr=detail)
                with self.assertRaises(subprocess.CalledProcessError):
                    self.publisher.preflight()
                self.assertEqual(self.publisher.release.call_count, count)
                self.assertEqual(sleep.call_count, count - 1)

    def test_only_downloads_capture_gh_errors(self):
        with mock.patch.object(subprocess, "run") as run:
            m.gh("release", "download", self.tag)
            self.assertIs(run.call_args.kwargs["stderr"], subprocess.PIPE)
            m.gh("release", "upload", self.tag)
            self.assertIsNone(run.call_args.kwargs["stderr"])

    def test_successful_download_with_changed_bytes_is_not_retried(self):
        self.fill_published()
        self.remote["manyan-arm64.exe"] = b"broken"
        with mock.patch.object(m.time, "sleep") as sleep, self.assertRaises(RuntimeError):
            self.publisher.preflight()
        self.assertEqual(sum("manyan-arm64.exe" in call for call in self.calls), 1)
        sleep.assert_not_called()

    def test_required_notice_inventory_and_expected_bytes(self):
        self.assertEqual(m.NOTICE_PATHS, EXPECTED_NOTICE_PATHS)
        self.assertEqual(self.publisher.names, EXPECTED_ASSETS)
        self.assertEqual(self.publisher.expected_notices(self.commit), {
            name: NOTICE_CONTENTS[path] + b"@" + self.commit.encode()
            for name, path in EXPECTED_NOTICE_PATHS.items()
        })

    def test_provenance_passes_exact_policy_flags(self):
        with mock.patch.object(m, "gh") as fake_gh:
            m.Publisher.provenance(self.publisher, self.candidate / next(iter(self.publisher.targets)))
            args = fake_gh.call_args.args
            self.assertEqual(args[args.index("--source-digest") + 1], self.commit)
            self.assertEqual(args[args.index("--source-ref") + 1], "refs/heads/main")
            self.assertEqual(args[args.index("--signer-workflow") + 1],
                             "owner/repo/.github/workflows/publish-manyan-windows.yml")
            self.assertIn("--deny-self-hosted-runners", args)

    def test_publication_workflow_guard_accepts_main_caller_and_dispatch(self):
        env = {"GITHUB_REPOSITORY": "owner/repo", "GITHUB_ACTIONS": "true",
               "GITHUB_REF": "refs/heads/main"}
        for name in ("release.yml", "publish-manyan-windows.yml"):
            context = {**env, "GITHUB_WORKFLOW_REF": f"owner/repo/.github/workflows/{name}@refs/heads/main"}
            m.require_publication_workflow(context)
            for key in context:
                with self.subTest(key=key), self.assertRaises(RuntimeError):
                    m.require_publication_workflow({**context, key: ""})

    def test_verification_uses_attestation_token_only_for_verification(self):
        with mock.patch.dict("os.environ", {"GH_TOKEN": "app", "ATTESTATION_TOKEN": "actions"}):
            with mock.patch.object(m, "gh") as fake_gh:
                for command in ("verify", "verify-asset", "upload", "edit"):
                    m.Publisher.release(self.publisher, command, self.tag)
                    self.assertEqual(fake_gh.call_args.kwargs["token"],
                                     "actions" if command in ("verify", "verify-asset") else None)

    def assert_post_upload_attestation(self):
        actions = self.actions()
        edit = actions.index("edit")
        last_download = max(i for i, action in enumerate(actions[:edit]) if action == "download")
        self.assertEqual(actions[last_download + 1:edit].count("provenance"), 2)
        self.assertEqual({call[1] for call in self.calls[last_download + 1:edit] if call[0] == "provenance"},
                         set(self.publisher.targets))

    def test_snapshot_ignores_download_count_but_detects_asset_changes(self):
        release = {"id": 1, "tag_name": "tag", "draft": True, "assets": [
            {"id": 2, "name": "file", "state": "uploaded", "size": 10, "digest": "sha256:old",
             "created_at": "2026-01-01T00:00:00Z", "updated_at": "2026-01-01T00:00:00Z", "download_count": 0}
        ]}
        before = self.publisher.release_snapshot(release)
        asset = release["assets"][0]
        asset["download_count"] = 1
        self.assertEqual(before, self.publisher.release_snapshot(release))
        for field, changed in (("digest", "sha256:new"), ("created_at", "2026-01-02T00:00:00Z"),
                               ("updated_at", "2026-01-02T00:00:00Z")):
            with self.subTest(field=field):
                original = asset[field]
                asset[field] = changed
                self.assertNotEqual(before, self.publisher.release_snapshot(release))
                asset[field] = original
                self.assertEqual(before, self.publisher.release_snapshot(release))

    def test_rejects_duplicate_names_even_with_two_distinct_names_remaining(self):
        targets = self.manifest["targets"]
        for invalid in (
            {"x64": targets["x64"], "arm64": targets["x64"]},
            {**targets, "other": targets["x64"]},
            {**targets, "other": {**targets["x64"], "name": "third.exe"}},
        ):
            with self.subTest(targets=invalid), self.assertRaisesRegex(RuntimeError, "two distinct binary names"):
                m.Publisher("owner/repo", self.commit, {**self.manifest, "targets": invalid}, self.candidate)

    def test_new_release_is_verified_before_published(self):
        self.assertEqual(self.publisher.preflight(), "absent")
        self.publisher.publish()
        self.assertLess(self.actions().index("provenance"), self.actions().index("create"))
        self.assertLess(self.actions().index("download"), self.actions().index("edit"))
        self.assert_post_upload_attestation()
        self.assertEqual(self.state, "published")
        self.publisher.verify()
        self.assertEqual(self.actions().count("verify-asset"), 6)

    def test_existing_release_uses_its_own_notices_and_no_writes(self):
        self.fill_published()
        self.assertEqual(self.publisher.preflight(), "published")
        self.publisher.verify()
        with self.assertRaisesRegex(RuntimeError, "cannot be modified"):
            self.publisher.publish()
        self.assertFalse(set(self.actions()) & {"create","upload","edit","delete"})
        self.assertEqual(self.actions().count("verify-asset"), 6)
        self.assertEqual(self.actions().count("provenance"), 2)

    def test_existing_release_verifies_fresh_workflow_provenance_not_old_tag(self):
        self.fill_published()
        self.assertNotEqual(self.old, self.commit)
        self.publisher.provenance.side_effect = lambda path: m.Publisher.provenance(self.publisher, path)
        with mock.patch.object(m, "gh") as fake_gh:
            self.publisher.verify()
            self.assertEqual(fake_gh.call_count, 2)
            for call in fake_gh.call_args_list:
                self.assertEqual(call.args[:2], ("attestation", "verify"))
                self.assertEqual(call.args[call.args.index("--source-digest") + 1], self.commit)
                self.assertNotIn(self.old, call.args)
        self.assertEqual(self.actions().count("verify-asset"), 6)

    def test_published_mismatched_binary_notice_or_manifest_rejected(self):
        self.fill_published()
        for name in EXPECTED_ASSETS:
            with self.subTest(name=name):
                original = self.remote[name]
                self.remote[name] = b"bad"
                with self.assertRaises(RuntimeError):
                    self.publisher.preflight()
                self.remote[name] = original
        self.publisher.raw.side_effect = lambda path, ref: b"{}"
        with self.assertRaisesRegex(RuntimeError, "manifest differs"):
            self.publisher.preflight()

    def test_disabled_immutability_and_failed_provenance_do_not_publish(self):
        self.immutable_setting = False
        with self.assertRaisesRegex(RuntimeError, "Immutable"):
            self.publisher.publish()
        self.immutable_setting = True
        self.publisher.provenance.side_effect = RuntimeError("bad provenance")
        with self.assertRaisesRegex(RuntimeError, "bad provenance"):
            self.publisher.publish()
        self.assertNotIn("create", self.actions())

    def test_resume_draft_only_uploads_missing(self):
        self.state = "draft"
        name = next(iter(self.publisher.targets))
        self.remote[name] = (self.candidate / name).read_bytes()
        self.publisher.publish()
        self.assertNotIn("create", self.actions())
        self.assert_post_upload_attestation()
        self.assertFalse(any(c[0] == "upload" and pathlib.Path(c[1]).name == name for c in self.calls))
        self.publisher.verify()
        self.assertEqual(self.actions().count("verify-asset"), 6)

    def test_starter_requires_coordinated_manual_recovery(self):
        self.state = "draft"
        name = next(iter(self.publisher.targets))
        for size in (0, 1):
            self.starters[name] = {"name": name, "state": "starter", "size": size, "id": 5}
            with self.assertRaisesRegex(RuntimeError, "Incomplete asset"):
                self.publisher.publish()
            self.assertFalse(set(self.actions()) & {"upload", "edit", "delete"})

    def test_wrong_draft_target_or_tag_rejected(self):
        self.state = "draft"
        self.target = self.old
        with self.assertRaisesRegex(RuntimeError, "another commit"):
            self.publisher.publish()
        self.target = self.commit
        self.ref = {"type": "tag", "sha": "c" * 40}
        self.tag_objects = {"c" * 40: {"type": "commit", "sha": self.old}}
        with self.assertRaisesRegex(RuntimeError, "another commit"):
            self.publisher.publish()
        self.tag_objects["c" * 40] = {"type": "commit", "sha": self.commit}
        self.assertEqual(self.publisher.inspect()[0], "draft")

    def test_verify_rejects_nonimmutable_missing_and_extra_assets(self):
        self.fill_published()
        self.assertTrue(self.immutable_setting)
        self.release_immutable = False
        with self.assertRaisesRegex(RuntimeError, "immutable"):
            self.publisher.verify()
        self.release_immutable = True
        name = next(iter(self.remote))
        del self.remote[name]
        with self.assertRaisesRegex(RuntimeError, "Missing"):
            self.publisher.verify()
        self.remote["unknown"] = b"unknown"
        with self.assertRaisesRegex(RuntimeError, "Unexpected"):
            self.publisher.verify()


if __name__ == "__main__":
    unittest.main()
