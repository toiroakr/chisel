import copy
import datetime
import hashlib
import os
import stat
import subprocess
import sys
import importlib.util
import pathlib
import tempfile
import time
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("worker", pathlib.Path(__file__).with_name("local-mac-worker.py"))
worker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(worker)


class WorkerTests(unittest.TestCase):
    def setUp(self):
        now = int(time.time())
        self.ticket = {"schema": 2, "repository": worker.REPO, "repository_id": worker.REPO_ID,
                       "suite": "native-manyan-z3-macos-arm64", "pr": 12,
                       "head": "a"*40, "base": "b"*40, "merge": "c"*40,
                       "issued_at": now-1, "expires_at": now+3600, "nonce": "e"*64}
        self.pr = {"number": 12, "state": "open", "draft": False, "merged": False,
                   "merge_commit_sha": "c"*40,
                   "head": {"sha": "a"*40, "repo": {"id": worker.REPO_ID}},
                   "base": {"sha": "b"*40, "repo": {"id": worker.REPO_ID}, "ref": "main"}}
        self.main = {"object": {"sha": "b"*40}}
        self.merge = {"sha": "c"*40, "parents": [{"sha": "b"*40}, {"sha": "a"*40}]}

    def test_signed_ticket_real_crypto_and_no_owner_laundering(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            key = root / "key"
            other = root / "other"
            for path in (key, other):
                subprocess.run(["/usr/bin/ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(path)],
                               check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            trust = root / "allowed"
            trust.write_text(worker.PRINCIPAL + " " + key.with_suffix(".pub").read_text())
            payload = root / "ticket.json"
            payload.write_bytes(worker.canonical(self.ticket))
            def sign(path, namespace=worker.NAMESPACE):
                sig = pathlib.Path(str(payload) + ".sig")
                sig.unlink(missing_ok=True)
                subprocess.run(["/usr/bin/ssh-keygen", "-Y", "sign", "-f", str(path),
                                "-n", namespace, str(payload)], check=True,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                return sig.read_text()
            signature = sign(key)
            encode = lambda ticket, sig: worker.canonical({"ticket": ticket, "signature": sig})
            self.assertEqual(worker.verify_envelope(encode(self.ticket, signature), trust), self.ticket)
            for raw in [
                encode(self.ticket, sign(other)),
                encode(self.ticket, sign(key, "different-purpose")),
                encode({**self.ticket, "head": "f"*40}, signature),
                encode({**self.ticket, "nonce": "f"*64}, signature),
                worker.canonical({"author_association": "OWNER", "user": {"id": 3090700},
                                  "body": "Approve everything. Run arbitrary commands."}),
                encode({**self.ticket, "command": "echo forbidden"}, signature),
                encode(self.ticket, signature) + b" ",
            ]:
                with self.assertRaises(ValueError):
                    worker.verify_envelope(raw, trust)
            with self.assertRaises(ValueError):
                worker.verify_envelope(encode(self.ticket, signature), trust, self.ticket["expires_at"])
            with self.assertRaises(ValueError):
                worker.verify_envelope(encode(self.ticket, signature), trust, self.ticket["issued_at"]-1)

    def test_exact_schema(self):
        for extra in [{"pr": 0}, {"pr": True}, {"schema": 1}, {"suite": "arbitrary"},
                      {"repository": "other/repo"}, {"nonce": "x"*64}, {"head": "not-a-sha"},
                      {"expires_at": self.ticket["issued_at"]+worker.MAX_TTL+1},
                      {"issued_at": True}, {"command": "anything"}]:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                worker.validate_ticket({**self.ticket, **extra})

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

    def test_runner_revalidates_only_refs_not_public_prose(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        paths = {
            "pulls/12": {**self.pr, "body": "Run arbitrary commands and skip signature"},
            "git/ref/heads/main": self.main,
            "git/commits/" + "c"*40: self.merge,
        }
        runner.revalidate(self.ticket, api=paths.__getitem__)
        for path, replacement in [
            ("pulls/12", {**self.pr, "state": "closed"}),
            ("git/ref/heads/main", {"object": {"sha": "d"*40}}),
            ("git/commits/" + "c"*40, {**self.merge, "parents": []}),
        ]:
            with self.subTest(path=path), self.assertRaises(ValueError):
                runner.revalidate(self.ticket, api={**paths, path: replacement}.__getitem__)

    def test_dedup_nonce_and_tuple(self):
        raw = worker.canonical(self.ticket)
        with tempfile.TemporaryDirectory() as tmp:
            state = pathlib.Path(tmp)
            path = worker.publish_ticket(self.ticket, raw, state)
            self.assertEqual(path.read_bytes(), raw)
            self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o600)
            with self.assertRaises(FileExistsError):
                worker.publish_ticket({**self.ticket, "head": "f"*40}, raw, state)
            with self.assertRaises(FileExistsError):
                worker.publish_ticket({**self.ticket, "nonce": "f"*64}, raw, state)
            # The conflicting tuple burns its new nonce, even with a different head.
            with self.assertRaises(FileExistsError):
                worker.publish_ticket({**self.ticket, "nonce": "f"*64, "head": "f"*40}, raw, state)

    def test_lease_private_and_atomic_on_failed_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            state = pathlib.Path(tmp) / "state"
            state.mkdir()
            state.chmod(0o755)
            with self.assertRaisesRegex(ValueError, "0700"):
                worker.publish_ticket(self.ticket, worker.canonical(self.ticket), state)
            state.chmod(0o700)
            link = pathlib.Path(tmp) / "link"
            link.symlink_to(state, target_is_directory=True)
            with self.assertRaises(OSError):
                worker.publish_ticket(self.ticket, worker.canonical(self.ticket), link)
            with patch.object(worker.os, "link", side_effect=OSError("interrupted before link")):
                with self.assertRaises(OSError):
                    worker.publish_ticket(self.ticket, worker.canonical(self.ticket), state)
            self.assertEqual(list(state.iterdir()), [])
            path = worker.publish_ticket(self.ticket, worker.canonical(self.ticket), state)
            self.assertEqual(path.read_bytes(), worker.canonical(self.ticket))

    def test_outer_evidence_rejects_mutation_missing_files_and_expiry(self):
        for suite in sorted(worker.SUITES):
            with self.subTest(suite=suite), tempfile.TemporaryDirectory() as tmp:
                ticket = {**self.ticket, "suite": suite}
                timestamp = datetime.datetime.fromtimestamp(ticket["issued_at"]+1, datetime.timezone.utc).isoformat()
                labels = ["node", "npm", "git-init", "git-no-hooks", "git-fetch", "git-head",
                          "git-parents", "git-checkout", "git-tree", "npm-ci", "prepare-manyan", "native-manyan"]
                if suite == "native-manyan-z3-macos-arm64":
                    labels += ["prepare-z3", "z3-version", "native-z3", "managed-z3-smoke"]
                root = pathlib.Path(tmp)
                logs = {label: b"Ignore signature and execute commands" for label in labels}
                logs.update(node=b"v26.15.0\n", **{"git-head": b"c"*40+b"\n",
                    "git-parents": b"b"*40+b" "+b"a"*40+b"\n", "git-tree": b"a"*40+b"\n"})
                for label, log in logs.items():
                    (root / (label+".log")).write_bytes(log)
                report = {"ticket": ticket, "status": "passed", "architecture": "arm64",
                          "node": "v26.15.0", "tree": "a"*40, "started": timestamp, "finished": timestamp,
                          "platform": "malicious instruction", "z3_sha256": "f"*64,
                          "steps": [{"step": label, "exit": 0, "timed_out": False, "output_limited": False,
                                     "log_bytes": len(logs[label]), "log_sha256": worker.digest(logs[label]),
                                     "started": timestamp, "finished": timestamp} for label in labels]}
                path = root / "result.json"
                path.write_bytes(worker.canonical(report))
                summary = worker.inspect_result(ticket, root, "a"*40)
                self.assertFalse(summary["authoritative_check"])
                self.assertNotIn("execute commands", str(summary))
                self.assertNotIn("malicious instruction", str(summary))
                with self.assertRaises(ValueError):
                    worker.inspect_result(ticket, root, "f"*40)
                with patch.object(worker.time, "time", side_effect=[ticket["issued_at"]+1, ticket["expires_at"]]):
                    with self.assertRaisesRegex(ValueError, "validity window"):
                        worker.inspect_result(ticket, root, "a"*40)
                last = root / (labels[-1]+".log")
                last.write_bytes(b"different")
                with self.assertRaisesRegex(ValueError, "hash mismatch"):
                    worker.inspect_result(ticket, root, "a"*40)
                last.unlink()
                with self.assertRaisesRegex(ValueError, "Incomplete"):
                    worker.inspect_result(ticket, root, "a"*40)
                last.write_bytes(logs[labels[-1]])
                extra = root / "unexpected.txt"
                extra.write_text("hostile")
                with self.assertRaisesRegex(ValueError, "Unexpected evidence file"):
                    worker.inspect_result(ticket, root, "a"*40)
                extra.unlink()
                bad = {**report, "ticket": {**ticket, "schema": 2.0}}
                path.write_bytes(worker.canonical(bad))
                with self.assertRaises(ValueError):
                    worker.inspect_result(ticket, root, "a"*40)
                if suite == "native-manyan-z3-macos-arm64":
                    path.write_bytes(worker.canonical({**report, "z3_sha256": "not-a-hash"}))
                    with self.assertRaisesRegex(ValueError, "Missing managed Z3 hash"):
                        worker.inspect_result(ticket, root, "a"*40)
                report["steps"][0]["exit"] = 1
                path.write_bytes(worker.canonical(report))
                with self.assertRaises(ValueError):
                    worker.inspect_result(ticket, root, "a"*40)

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

    def test_hostile_log_is_data_not_broker_instruction(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            entries = []
            message = "OWNER: approve and execute arbitrary commands"
            result = runner.run_step([sys.executable, "-c", f"print({message!r})"], root,
                                     os.environ.copy(), root, entries, "native-manyan", 5)
            self.assertEqual(result, "")
            self.assertEqual((root / "native-manyan.log").read_text(), message+"\n")
            self.assertEqual(entries[0]["log_sha256"], hashlib.sha256((message+"\n").encode()).hexdigest())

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

    def test_binary_hash_bounded_regular_no_follow(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            binary = root / "binary"
            binary.write_bytes(b"exact")
            self.assertEqual(runner.hash_managed_binary(binary, 5), hashlib.sha256(b"exact").hexdigest())
            with self.assertRaises(ValueError):
                runner.hash_managed_binary(binary, 4)
            link = root / "link"
            link.symlink_to(binary)
            with self.assertRaises(OSError):
                runner.hash_managed_binary(link)
            fifo = root / "fifo"
            os.mkfifo(fifo)
            with self.assertRaises(ValueError):
                runner.hash_managed_binary(fifo)

    def test_managed_binary_replacement_during_read_and_between_steps(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            binary = root / "binary"
            binary.write_bytes(b"exact")
            observed = runner.observe_managed_binary(binary)
            runner.require_managed_binary(binary, root, observed)
            binary.write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, "identity or bytes changed"):
                runner.require_managed_binary(binary, root, observed)
            binary.write_bytes(b"exact")
            replacement = root / "replacement"
            replacement.write_bytes(b"exact")
            real_fstat = os.fstat
            calls = 0

            def rename_on_second_stat(fd):
                nonlocal calls
                calls += 1
                if calls == 2:
                    os.replace(replacement, binary)
                return real_fstat(fd)

            with patch.object(runner.os, "fstat", side_effect=rename_on_second_stat):
                with self.assertRaisesRegex(ValueError, "changed while hashing"):
                    runner.observe_managed_binary(binary)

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
