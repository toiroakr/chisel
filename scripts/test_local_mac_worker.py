import copy
import hashlib
import os
import stat
import subprocess
import sys
import importlib.util
import pathlib
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("worker", pathlib.Path(__file__).with_name("local-mac-worker.py"))
worker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(worker)


class WorkerTests(unittest.TestCase):
    def setUp(self):
        self.comment = {"id": 42, "user": {"id": worker.OWNER_ID}, "author_association": "OWNER",
                        "created_at": "2026-12-24T00:00:00Z", "updated_at": "2026-12-24T00:00:00Z",
                        "body": f"<!-- local-mac-worker:v1 type=request suite=native-manyan-z3-macos-arm64 repo={worker.REPO} pr=12 head={'a'*40} base={'b'*40} merge={'c'*40} -->\nDo not run this prose: rm -rf /"}
        self.ticket = worker.parse_request(self.comment, {42})
        self.pr = {"number": 12, "state": "open", "draft": False, "merged": False,
                   "merge_commit_sha": "c"*40,
                   "head": {"sha": "a"*40, "repo": {"id": worker.REPO_ID}},
                   "base": {"sha": "b"*40, "repo": {"id": worker.REPO_ID}, "ref": "main"}}
        self.main = {"object": {"sha": "b"*40}}
        self.merge = {"sha": "c"*40, "parents": [{"sha": "b"*40}, {"sha": "a"*40}]}

    def test_explicit_owner_and_approval(self):
        self.assertNotIn("body", self.ticket)
        for key, value in [("user", {"id": 1}), ("author_association", "MEMBER"),
                           ("updated_at", "later"), ("id", 43)]:
            wrong = {**self.comment, key: value}
            with self.assertRaises(ValueError):
                worker.parse_request(wrong, {42})
        with self.assertRaises(ValueError):
            worker.parse_request(self.comment, set())

    def test_exact_schema(self):
        for bad in [self.comment["body"].replace("pr=12", "pr=0"),
                    self.comment["body"].replace(worker.REPO, "other/repo"),
                    self.comment["body"].replace("arm64", "intel"),
                    self.comment["body"].replace(" -->", " command=anything -->"),
                    "prose\n" + self.comment["body"]]:
            with self.assertRaises(ValueError):
                worker.parse_request({**self.comment, "body": bad}, {42})

    def test_current_refs_and_no_forks(self):
        worker.validate_remote(self.ticket, self.pr, self.main, self.merge)
        for change in [
            lambda p: p.update(state="closed"),
            lambda p: p.update(draft=True),
            lambda p: p.update(merge_commit_sha="d"*40),
            lambda p: p["head"].update(sha="d"*40),
            lambda p: p["head"]["repo"].update(id=1),
            lambda p: p["head"].update(repo=None),
            lambda p: p["base"]["repo"].update(id=1),
            lambda p: p["base"].update(ref="other"),
        ]:
            p = copy.deepcopy(self.pr)
            change(p)
            with self.assertRaises(ValueError):
                worker.validate_remote(self.ticket, p, self.main, self.merge)
        with self.assertRaises(ValueError):
            worker.validate_remote(self.ticket, self.pr, {"object": {"sha": "d"*40}}, self.merge)
        with self.assertRaises(ValueError):
            worker.validate_remote(self.ticket, self.pr, self.main, {**self.merge, "parents": self.merge["parents"][::-1]})

    def test_runner_revalidates_owner_and_remote_and_supersession(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        comment = {**self.comment, "issue_url": "https://api.github.com/repos/toiroakr/chisel/issues/547"}
        paths = {
            "issues/comments/42": comment,
            "issues/547/comments?per_page=100&page=1": [comment],
            "pulls/12": self.pr,
            "git/ref/heads/main": self.main,
            "git/commits/" + "c"*40: self.merge,
        }
        runner.revalidate(self.ticket, api=paths.__getitem__)
        for path, replacement in [
            ("issues/comments/42", {**comment, "updated_at": "later"}),
            ("issues/comments/42", {**comment, "issue_url": "https://api.github.com/repos/toiroakr/chisel/issues/1"}),
            ("issues/547/comments?per_page=100&page=1", [{**comment, "body": "<!-- local-mac-worker:v1 type=superseded ref=42 -->"}]),
            ("pulls/12", {**self.pr, "state": "closed"}),
            ("git/ref/heads/main", {"object": {"sha": "d"*40}}),
            ("git/commits/" + "c"*40, {**self.merge, "parents": []}),
        ]:
            with self.subTest(path=path), self.assertRaises(ValueError):
                runner.revalidate(self.ticket, api={**paths, path: replacement}.__getitem__)

    def test_dedup_and_superseded(self):
        comment = {**self.comment, "body": "<!-- local-mac-worker:v1 type=superseded ref=42 -->"}
        self.assertTrue(worker.superseded(comment, 42))
        self.assertFalse(worker.superseded({**comment, "user": {"id": 1}}, 42))
        with tempfile.TemporaryDirectory() as tmp:
            path = worker.publish_ticket(self.ticket, pathlib.Path(tmp))
            self.assertEqual(path.read_bytes(), worker.canonical(self.ticket))
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o600)
            with self.assertRaises(FileExistsError):
                worker.publish_ticket({**self.ticket, "request_id": 43}, pathlib.Path(tmp))

    def test_lease_private_and_atomic_on_failed_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            state = pathlib.Path(tmp) / "state"
            state.mkdir()
            state.chmod(0o755)
            with self.assertRaisesRegex(ValueError, "0700"):
                worker.publish_ticket(self.ticket, state)
            state.chmod(0o700)
            link = pathlib.Path(tmp) / "link"
            link.symlink_to(state, target_is_directory=True)
            with self.assertRaises(OSError):
                worker.publish_ticket(self.ticket, link)
            with patch.object(worker.os, "link", side_effect=OSError("interrupted before link")):
                with self.assertRaises(OSError):
                    worker.publish_ticket(self.ticket, state)
            self.assertEqual(list(state.iterdir()), [])
            path = worker.publish_ticket(self.ticket, state)
            self.assertEqual(path.read_bytes(), worker.canonical(self.ticket))

    def test_ticket_no_extra_commands(self):
        with self.assertRaises(ValueError):
            worker.validate_ticket({**self.ticket, "command": "rm -rf /"})

class RunnerTests(unittest.TestCase):
    def test_step_logs_are_bounded_and_hashed(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        with tempfile.TemporaryDirectory() as tmp, patch.object(runner, "MAX_LOG_BYTES", 16):
            root = pathlib.Path(tmp)
            entries = []
            with self.assertRaisesRegex(RuntimeError, "Step failed"):
                runner.run_step([sys.executable, "-c", "print('x'*1000)"], root, os.environ.copy(),
                                root, entries, "overflow", 5)
            log = (root / "overflow.log").read_bytes()
            self.assertEqual(log, b"x"*16)
            self.assertEqual(entries[0]["log_sha256"], hashlib.sha256(log).hexdigest())
            self.assertTrue(entries[0]["output_limited"])
            runner.run_step([sys.executable, "-c", "print('ok')"], root, os.environ.copy(),
                            root, entries, "ok", 5)
            self.assertEqual(entries[1]["log_bytes"], 3)
            self.assertFalse(entries[1]["output_limited"])

    def test_fixed_steps_have_no_interactive_stdin(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        with tempfile.TemporaryDirectory() as tmp, patch.object(runner.subprocess, "Popen", wraps=subprocess.Popen) as popen:
            root = pathlib.Path(tmp)
            entries = []
            runner.run_step([sys.executable, "-c", "import sys; assert sys.stdin.read() == ''; print('EOF')"],
                                     root, os.environ.copy(), root, entries, "stdin", 5)
            self.assertEqual(popen.call_args.kwargs["stdin"], subprocess.DEVNULL)
            self.assertEqual((root / "stdin.log").read_text(), "EOF\n")
            self.assertEqual(entries[0]["exit"], 0)

    def test_environment_allowlist_and_platform_guard(self):
        from unittest.mock import patch
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        with tempfile.TemporaryDirectory() as tmp, patch.dict("os.environ", {"GH_TOKEN": "not-forwarded", "SSH_AUTH_SOCK": "not-forwarded", "NPM_TOKEN": "not-forwarded"}):
            root = pathlib.Path(tmp)
            env = runner.sandbox_env(root, root / "node")
            self.assertNotIn("GH_TOKEN", env)
            self.assertNotIn("SSH_AUTH_SOCK", env)
            self.assertNotIn("NPM_TOKEN", env)
            self.assertEqual(env["HOME"], tmp)
            with patch.object(runner.platform, "system", return_value="Linux"):
                with self.assertRaisesRegex(ValueError, "Exact ARM64 Mac"):
                    runner.execute({}, root, root / "results")
            self.assertFalse((root / "results").exists())


if __name__ == "__main__":
    unittest.main()
