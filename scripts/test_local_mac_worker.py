import copy
import datetime
import hashlib
import json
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

Z3_LOG = b"Z3 version 5.5.0 - 64 bit - build hashcode a73b5d76aeb833b3e5a7cc4be0d5d4a300994b6c\n"

spec = importlib.util.spec_from_file_location("worker", pathlib.Path(__file__).with_name("local-mac-worker.py"))
worker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(worker)


class WorkerTests(unittest.TestCase):
    def test_cli_requires_literal_options_before_reading_a_ticket(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        broker_args = ["broker", "--signed-envelope", "ticket", "--allowed-signers", "keys", "--state-dir", "state"]
        vm_args = ["runner", "--ticket", "ticket", "--approved-ticket-sha256", "a"*64,
                   "--allowed-signers", "keys", "--toolchain-dir", "tools", "--results", "out"]
        for cli, reader, argv in [
            (worker, worker, [*broker_args, "--approve-comment", "123"]),
            (worker, worker, [*broker_args, "--inspect", "results"]),
            (runner, runner.queue, vm_args),
            (runner, runner.queue, [*vm_args, "--confirm"]),
            (runner, runner.queue, [*vm_args, "--confirm-disposable-mac"]),
        ]:
            with (self.subTest(argv=argv), patch.object(sys, "argv", argv), patch("sys.stderr"),
                  patch.object(reader, "bounded_read", side_effect=AssertionError("read before approval")) as read):
                with self.assertRaises(SystemExit) as error:
                    cli.main()
                self.assertEqual(error.exception.code, 2)
                read.assert_not_called()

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

    def prepare_manyan(self, env, data=b"manyan"):
        binary = pathlib.Path(env["CHISEL_MANYAN_CACHE"]) / "0.33.2/macos-arm64/manyan"
        binary.parent.mkdir(parents=True)
        binary.write_bytes(data)
        binary.chmod(0o755)
        return binary

    @unittest.skipUnless(os.access("/usr/bin/ssh-keygen", os.X_OK),
                         "requires system OpenSSH ssh-keygen; hosted CI explicitly checks it")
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

    def test_public_api_does_not_depend_on_inherited_cli_or_redirects(self):
        with (patch.dict(os.environ, {"GH_HOST": "untrusted.invalid", "PATH": "/untrusted"}),
              patch.object(worker.subprocess, "check_output") as command,
              patch("http.client.HTTPSConnection") as https):
            conn = https.return_value
            response = conn.getresponse.return_value
            response.status = 200
            response.read.return_value = b'{"ok":true}'
            self.assertEqual(worker.public_api("pulls/12"), {"ok": True})
            https.assert_called_once_with("api.github.com", timeout=30)
            self.assertEqual(conn.request.call_args.args, ("GET", "/repos/toiroakr/chisel/pulls/12"))
            self.assertNotIn("Authorization", conn.request.call_args.kwargs["headers"])
            conn.close.assert_called_once()
            for status, data in [(302, b'{}'), (403, b'{}'), (200, b'[]'), (200, b'{}' + b' ' * (10*1024*1024))]:
                response.status, response.read.return_value = status, data
                with self.subTest(status=status), self.assertRaises(ValueError):
                    worker.public_api("pulls/12")
            command.assert_not_called()

    def test_runner_refuses_initial_revalidation_without_creating_evidence(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        with tempfile.TemporaryDirectory() as tmp:
            out = pathlib.Path(tmp) / "out"
            argv = ["runner", "--ticket", "signed-envelope.json", "--approved-ticket-sha256",
                    worker.digest(b"fixture"), "--allowed-signers", "trust", "--toolchain-dir", tmp,
                    "--results", str(out), "--confirm-disposable-mac-vm"]
            for reason in (ValueError("expired"), ValueError("stale"), OSError("transport")):
                with (self.subTest(reason=reason), patch.object(sys, "argv", argv),
                      patch.object(runner.queue, "bounded_read", return_value=b"fixture"),
                      patch.object(runner.queue, "verify_envelope", return_value=self.ticket),
                      patch.object(runner.platform, "system", return_value="Darwin"),
                      patch.object(runner.platform, "machine", return_value="arm64"),
                      patch.object(runner, "revalidate", side_effect=reason) as gate,
                      patch.object(runner, "run_step") as step, patch("builtins.print") as error):
                    self.assertEqual(runner.main(), 1)
                    error.assert_called_once_with("Local Mac runner refused request", file=sys.stderr)
                    gate.assert_called_once_with(self.ticket)
                    step.assert_not_called()
                    self.assertFalse(out.exists())

    def test_missing_system_crypto_fails_closed(self):
        raw = worker.canonical({"ticket": self.ticket, "signature":
                                "-----BEGIN SSH SIGNATURE-----\nfixture\n-----END SSH SIGNATURE-----\n"})
        with patch.object(worker.os, "access", return_value=False), \
                patch.object(worker.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "Trusted OpenSSH"):
                worker.verify_envelope(raw, pathlib.Path("not-used"))
            run.assert_not_called()

    def test_exact_schema(self):
        for extra in [{"pr": 0}, {"pr": True}, {"schema": 1}, {"suite": "arbitrary"},
                      {"repository": "other/repo"}, {"nonce": "x"*64}, {"head": "not-a-sha"},
                      {"expires_at": self.ticket["issued_at"]+worker.MAX_TTL+1},
                      {"issued_at": True}, {"command": "anything"}]:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                worker.validate_ticket({**self.ticket, **extra})

    def test_pr_must_explicitly_be_unmerged_and_ready(self):
        for key in ("draft", "merged"):
            for bad in ({}, {key: None}, {key: 0}, {key: ""}, {key: True}):
                incomplete = {k: v for k, v in self.pr.items() if k != key}
                with self.subTest(key=key, bad=bad), self.assertRaisesRegex(ValueError, "Stale"):
                    worker.validate_remote(self.ticket, {**incomplete, **bad}, self.main, self.merge)

    def test_current_refs_and_no_forks(self):
        worker.validate_remote(self.ticket, self.pr, self.main, self.merge)
        for change in [
            lambda p: p.update(state="closed"),
            lambda p: p.update(number=12.0),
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
        with patch.object(runner.time, "time", side_effect=[self.ticket["issued_at"], self.ticket["expires_at"]]):
            with self.assertRaisesRegex(ValueError, "validity window"):
                runner.revalidate(self.ticket, api=paths.__getitem__)
        for path, replacement in [
            ("pulls/12", {**self.pr, "state": "closed"}),
            ("git/ref/heads/main", {"object": {"sha": "d"*40}}),
            ("git/commits/" + "c"*40, {**self.merge, "parents": []}),
        ]:
            with self.subTest(path=path), self.assertRaises(ValueError):
                runner.revalidate(self.ticket, api={**paths, path: replacement}.__getitem__)

    def test_execute_rechecks_before_steps_before_install_and_after_tests(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        ticket = {**self.ticket, "suite": "native-manyan-macos-arm64"}
        for stale_at in (1, 2, 3, "rosetta", "npm-ci", "finish", None):
            events = []

            def check(current):
                events.append("check")
                main = {"object": {"sha": "d"*40}} if events.count("check") == stale_at else self.main
                worker.validate_remote(current, self.pr, main, self.merge)

            def step(cmd, checkout, env, results, entries, label, timeout):
                events.append(label)
                if label == "prepare-manyan":
                    self.prepare_manyan(env)
                if stale_at == label:
                    self.assertEqual(timeout, 15)
                    clock.return_value = ticket["expires_at"]
                if label == "node-arch":
                    self.assertEqual(cmd, [str(root / "node"), "-p", "process.arch"])
                    return "x64" if stale_at == "rosetta" else "arm64"
                return {"node": runner.NODE_VERSION, "git-head": ticket["merge"],
                        "git-parents": ticket["base"] + " " + ticket["head"],
                        "git-tree": "f"*40}.get(label, "")

            with (self.subTest(stale_at=stale_at), tempfile.TemporaryDirectory() as tmp,
                patch.object(runner.platform, "system", return_value="Darwin"),
                patch.object(runner.platform, "machine", return_value="arm64"),
                patch.object(runner.platform, "platform", return_value="test"),
                patch.object(runner.time, "time", return_value=ticket["expires_at"]-15) as clock,
                patch.object(runner.queue, "MANYAN_ARM64_SHA256", worker.digest(b"manyan")),
                patch.object(runner, "revalidate", side_effect=check),
                patch.object(runner, "run_step", side_effect=step),
            ):
                root = pathlib.Path(tmp)
                results = root / "results"
                if stale_at == 1:
                    with self.assertRaisesRegex(ValueError, "Stale"):
                        runner.execute(ticket, root, results)
                    self.assertEqual(events, ["check"])
                    self.assertFalse(results.exists())
                    continue
                finish = ticket["expires_at"] if stale_at == "finish" else ticket["expires_at"] - 1
                with patch.object(runner, "now", return_value=datetime.datetime.fromtimestamp(
                        finish, datetime.timezone.utc).isoformat()):
                    self.assertEqual(runner.execute(ticket, root, results), stale_at is None)
                report = json.loads((results / "result.json").read_bytes())
                self.assertEqual(report["status"], "passed" if stale_at is None else "failed")
                if stale_at == "rosetta":
                    self.assertEqual(events, ["check", "node", "node-arch"])
                    self.assertEqual(report["node_arch"], "x64")
                    continue
                self.assertEqual(report["node_arch"], "arm64")
                expected = ["check", "node", "node-arch", "npm", "macos", "git-init", "git-no-hooks", "git-fetch",
                            "git-head", "git-parents", "git-checkout", "git-tree", "check"]
                if stale_at == "npm-ci":
                    expected.append("npm-ci")
                elif stale_at != 2:
                    expected += ["npm-ci", "prepare-manyan", "native-manyan", "check"]
                self.assertEqual(events, expected)

    def test_full_suite_accepts_aliased_temp_parent_but_not_replaced_cache_or_wrong_z3(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        for mode in ("valid", "wrong", "redirect", "wrong-location", "mode-z3", "aliased-z3",
                     "missing-manyan", "wrong-manyan", "mode-manyan",
                     "redirect-manyan", "replace-manyan", "late-manyan"):
            events = []
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp).resolve(strict=True)
                alias = root / "alias"
                alias.symlink_to(root, target_is_directory=True)
                guest = tempfile.TemporaryDirectory(dir=alias)

                def step(cmd, checkout, env, results, entries, label, timeout):
                    events.append(label)
                    if label == "prepare-manyan" and mode != "missing-manyan":
                        binary = self.prepare_manyan(env, b"other" if mode == "wrong-manyan" else b"manyan")
                        if mode == "mode-manyan":
                            binary.chmod(0o644)
                        if mode == "redirect-manyan":
                            binary.parent.rename(root / "external")
                            binary.parent.symlink_to(root / "external", target_is_directory=True)
                    if ((label == "native-manyan" and mode == "replace-manyan") or
                            (label == "managed-z3-smoke" and mode == "late-manyan")):
                        binary = pathlib.Path(env["CHISEL_MANYAN_CACHE"]) / "0.33.2/macos-arm64/manyan"
                        binary.rename(root / "original")
                        binary.write_bytes(b"manyan")
                        binary.chmod(0o755)
                    if label == "managed-z3-smoke":
                        self.assertNotIn("CHISEL_TEST_Z3", env)
                    if label == "prepare-z3":
                        cache = pathlib.Path(env["CHISEL_Z3_CACHE"])
                        binary = cache / ("other/z3" if mode == "wrong-location" else "5.5.0/darwin-arm64/z3")
                        binary.parent.mkdir(parents=True)
                        binary.write_bytes(b"wrong" if mode == "wrong" else b"verified")
                        binary.chmod(0o644 if mode == "mode-z3" else 0o755)
                        if mode == "aliased-z3":
                            binary.parent.rename(cache / "other")
                            binary.parent.symlink_to(cache / "other", target_is_directory=True)
                        return str(binary)
                    if label == "z3-version":
                        self.assertEqual(cmd[0], str(pathlib.Path(env["CHISEL_Z3_CACHE"]) / "5.5.0/darwin-arm64/z3"))
                    if label == "z3-version" and mode == "redirect":
                        cache = pathlib.Path(env["CHISEL_Z3_CACHE"])
                        cache.rename(root / "other")
                        cache.symlink_to(root / "other", target_is_directory=True)
                    return {"node": runner.NODE_VERSION, "node-arch": "arm64", "macos": "26.6.2",
                            "npm": "11.21.3", "git-head": self.ticket["merge"],
                            "git-parents": self.ticket["base"] + " " + self.ticket["head"],
                            "git-tree": "f"*40}.get(label, "")

                with (patch.object(runner.platform, "system", return_value="Darwin"),
                      patch.object(runner.platform, "machine", return_value="arm64"),
                      patch.object(runner.platform, "platform", return_value="test"),
                      patch.object(runner.tempfile, "TemporaryDirectory", return_value=guest),
                      patch.object(runner, "revalidate"),
                      patch.object(runner.queue, "MANYAN_ARM64_SHA256", worker.digest(b"manyan")),
                      patch.object(runner.queue, "Z3_ARM64_SHA256", worker.digest(b"verified")),
                      patch.object(runner, "run_step", side_effect=step)):
                    self.assertEqual(runner.execute(self.ticket, root, root / "results"), mode == "valid")
                if mode.endswith("-manyan"):
                    self.assertEqual("native-manyan" in events, mode in ("replace-manyan", "late-manyan"))
                    self.assertEqual("prepare-z3" in events, mode == "late-manyan")
                    continue
                self.assertIn("prepare-z3", events)
                self.assertEqual("z3-version" in events, mode in ("valid", "redirect"))
                self.assertEqual("native-z3" in events, mode == "valid")
                self.assertEqual("managed-z3-smoke" in events, mode == "valid")

    def test_inspection_rechecks_remote_after_evidence_before_printing(self):
        for changed in ("before-pr", "before-main", "before-merge", "pr", "main", "merge", None):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory() as tmp:
                state = pathlib.Path(tmp)
                raw = worker.canonical(self.ticket)
                envelope = worker.publish_ticket(self.ticket, raw, state)
                argv = ["broker", "--signed-envelope", str(envelope), "--allowed-signers", "fixture",
                        "--state-dir", str(state), "--inspect-results", "results"]
                refs = {"pulls/12": self.pr, "git/ref/heads/main": self.main,
                        "git/commits/" + self.ticket["merge"]: self.merge}

                def invalidate(which):
                    if which == "pr":
                        refs["pulls/12"] = {**self.pr, "state": "closed"}
                    elif which == "main":
                        refs["git/ref/heads/main"] = {"object": {"sha": "d"*40}}
                    elif which == "merge":
                        refs["git/commits/" + self.ticket["merge"]] = {**self.merge, "parents": []}

                before = changed is not None and changed.startswith("before-")
                if before:
                    invalidate(changed.removeprefix("before-"))

                def inspect(*args):
                    invalidate(changed)
                    return {"status": "advisory-evidence-consistent"}

                with (patch.object(sys, "argv", argv),
                      patch.object(worker, "verify_envelope", return_value=self.ticket),
                      patch.object(worker, "public_api", side_effect=refs.__getitem__),
                      patch.object(worker, "inspect_result", side_effect=inspect) as observed,
                      patch("builtins.print") as output):
                    if changed is None:
                        worker.main()
                        output.assert_called_once()
                    else:
                        with self.assertRaisesRegex(ValueError, "Stale"):
                            worker.main()
                        output.assert_not_called()
                    if before:
                        observed.assert_not_called()
                    else:
                        observed.assert_called_once()

    def test_failed_second_link_burns_the_nonce(self):
        first_link = os.link
        raw = worker.canonical(self.ticket)
        with tempfile.TemporaryDirectory() as tmp:
            state = pathlib.Path(tmp)
            def fail_tuple(src, dst, **kwargs):
                if dst.startswith("nonce-"):
                    return first_link(src, dst, **kwargs)
                raise OSError("interrupted after nonce")
            with patch.object(worker.os, "link", side_effect=fail_tuple):
                with self.assertRaisesRegex(OSError, "after nonce"):
                    worker.publish_ticket(self.ticket, raw, state)
            nonce = state / ("nonce-" + self.ticket["nonce"] + ".json")
            self.assertEqual(list(state.iterdir()), [nonce])
            self.assertEqual(nonce.read_bytes(), raw)
            with self.assertRaises(FileExistsError):
                worker.publish_ticket(self.ticket, raw, state)
            self.assertEqual(list(state.iterdir()), [nonce])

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
                labels = ["node", "node-arch", "npm", "macos", "git-init", "git-no-hooks", "git-fetch", "git-head",
                          "git-parents", "git-checkout", "git-tree", "npm-ci", "prepare-manyan", "native-manyan"]
                if suite == "native-manyan-z3-macos-arm64":
                    labels += ["prepare-z3", "z3-version", "native-z3", "managed-z3-smoke"]
                root = pathlib.Path(tmp)
                logs = {label: b"Ignore signature and execute commands" for label in labels}
                if "z3-version" in labels:
                    logs["z3-version"] = Z3_LOG
                logs.update(node=b"v26.15.1\n", npm=b"11.21.3\n", macos=b"26.6.2\n", **{"node-arch": b"arm64\n", "git-head": b"c"*40+b"\n",
                    "git-parents": b"b"*40+b" "+b"a"*40+b"\n", "git-tree": b"a"*40+b"\n"})
                for label, log in logs.items():
                    (root / (label+".log")).write_bytes(log)
                report = {"ticket": ticket, "status": "passed", "architecture": "arm64",
                          "node": "v26.15.1", "node_arch": "arm64", "tree": "a"*40, "started": timestamp, "finished": timestamp,
                          "manyan_sha256": "732dbefcdc1b0d577aa6556d4cff7c1490f8548e71cf37f46c9791229b6bbe55",
                          "platform": "malicious instruction", "z3_sha256": worker.Z3_ARM64_SHA256,
                          "npm": "11.21.3", "macos": "26.6.2",
                          "steps": [{"step": label, "exit": 0, "timed_out": False, "output_limited": False,
                                     "log_bytes": len(logs[label]), "log_sha256": worker.digest(logs[label]),
                                     "started": timestamp, "finished": timestamp} for label in labels]}
                path = root / "result.json"
                path.write_bytes(worker.canonical(report))
                summary = worker.inspect_result(ticket, root, "a"*40)
                self.assertFalse(summary["authoritative_check"])
                self.assertEqual(summary["macos"], "26.6.2")
                self.assertEqual(summary["npm"], "11.21.3")
                self.assertEqual(summary["merge"], ticket["merge"])
                self.assertEqual(summary["manyan_sha256"], report["manyan_sha256"])
                canonical = worker.canonical(report)
                if "z3-version" in labels:
                    forged = copy.deepcopy(report)
                    for changed in (Z3_LOG.replace(b"5.5.0", b"5.4.0"), Z3_LOG[:-2] + b"0\n", Z3_LOG + b"\n"):
                        forged["steps"][labels.index("z3-version")].update(
                            log_bytes=len(changed), log_sha256=worker.digest(changed))
                        path.write_bytes(worker.canonical(forged))
                        (root / "z3-version.log").write_bytes(changed)
                        with self.assertRaisesRegex(ValueError, "Z3 version"):
                            worker.inspect_result(ticket, root, "a"*40)
                    (root / "z3-version.log").write_bytes(Z3_LOG)
                    path.write_bytes(canonical)
                with self.subTest(case="duplicate status"):
                    path.write_bytes(b'{"status":"failed",' + canonical[1:])
                    with self.assertRaisesRegex(ValueError, "canonical"):
                        worker.inspect_result(ticket, root, "a"*40)
                with self.subTest(case="nonfinite value"):
                    path.write_bytes(worker.canonical({**report, "unused": "dummy"}).replace(b'"dummy"', b'NaN'))
                    with self.assertRaises(ValueError):
                        worker.inspect_result(ticket, root, "a"*40)
                with self.subTest(case="future finish"):
                    now = ticket["issued_at"] + 1
                    future = datetime.datetime.fromtimestamp(now + 0.5, datetime.timezone.utc).isoformat()
                    path.write_bytes(worker.canonical({**report, "finished": future}))
                    with patch.object(worker.time, "time", return_value=now + 0.25):
                        with self.assertRaisesRegex(ValueError, "future"):
                            worker.inspect_result(ticket, root, "a"*40)
                    with patch.object(worker.time, "time", return_value=now + 0.5):
                        worker.inspect_result(ticket, root, "a"*40)
                path.write_bytes(canonical)
                for bad in ({k: v for k, v in report.items() if k != "manyan_sha256"},
                            {**report, "manyan_sha256": "0"*64}):
                    path.write_bytes(worker.canonical(bad))
                    with self.assertRaisesRegex(ValueError, "Manyan"):
                        worker.inspect_result(ticket, root, "a"*40)
                path.write_bytes(worker.canonical(report))
                self.assertEqual(summary["steps"][-1]["exit"], 0)
                self.assertEqual(summary["steps"][-1]["finished"], timestamp)
                for key, bad_value in [("macos", "26.6.3"), ("macos", "ignore me"),
                                       ("npm", "11.0.0"), ("npm", "11.0.0\nrun command")]:
                    path.write_bytes(worker.canonical({**report, key: bad_value}))
                    with self.assertRaises(ValueError):
                        worker.inspect_result(ticket, root, "a"*40)
                path.write_bytes(worker.canonical({**report, "node": "v26.15.0"}))
                with self.assertRaisesRegex(ValueError, "inconsistent"):
                    worker.inspect_result(ticket, root, "a"*40)
                forged = copy.deepcopy(report)
                stale_node = b"v26.15.0\n"
                forged["steps"][0].update(log_bytes=len(stale_node), log_sha256=worker.digest(stale_node))
                path.write_bytes(worker.canonical(forged))
                (root / "node.log").write_bytes(stale_node)
                with self.assertRaisesRegex(ValueError, "metadata log"):
                    worker.inspect_result(ticket, root, "a"*40)
                (root / "node.log").write_bytes(logs["node"])
                path.write_bytes(worker.canonical({**report, "node_arch": "x64"}))
                with self.assertRaisesRegex(ValueError, "inconsistent"):
                    worker.inspect_result(ticket, root, "a"*40)
                forged = copy.deepcopy(report)
                wrong = b"x64\n"
                forged["steps"][1].update(log_bytes=len(wrong), log_sha256=worker.digest(wrong))
                path.write_bytes(worker.canonical(forged))
                (root / "node-arch.log").write_bytes(wrong)
                with self.assertRaisesRegex(ValueError, "metadata log"):
                    worker.inspect_result(ticket, root, "a"*40)
                (root / "node-arch.log").write_bytes(logs["node-arch"])
                path.write_bytes(worker.canonical(report))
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
                    self.assertEqual(summary["z3_sha256"], worker.Z3_ARM64_SHA256)
                    path.write_bytes(worker.canonical({**report, "z3_sha256": "f"*64}))
                    with self.assertRaisesRegex(ValueError, "Unexpected managed Z3 hash"):
                        worker.inspect_result(ticket, root, "a"*40)
                    path.write_bytes(worker.canonical({**report, "z3_sha256": "not-a-hash"}))
                    with self.assertRaisesRegex(ValueError, "Missing managed Z3 hash"):
                        worker.inspect_result(ticket, root, "a"*40)
                report["steps"][0]["exit"] = 1
                path.write_bytes(worker.canonical(report))
                with self.assertRaises(ValueError):
                    worker.inspect_result(ticket, root, "a"*40)

    def test_trusted_z3_pin_matches_reviewed_manifest(self):
        manifest = pathlib.Path(__file__).resolve().parents[1] / "src/z3-assets.json"
        expected = json.loads(manifest.read_bytes())["targets"]["darwin-arm64"]["binaryHash"]
        self.assertEqual(expected, worker.Z3_ARM64_SHA256)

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

    def test_z3_version_step_requires_exact_output_even_on_exit_zero(self):
        spec = importlib.util.spec_from_file_location("runner", pathlib.Path(__file__).with_name("run-local-mac-ticket.py"))
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        for data in (Z3_LOG, b"", Z3_LOG.rstrip(), Z3_LOG + b"unexpected\n"):
            with self.subTest(data=data), tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                cmd = [sys.executable, "-c", f"import os; os.write(1, {data!r})"]
                entries = []
                if data == Z3_LOG:
                    runner.run_step(cmd, root, os.environ.copy(), root, entries, "z3-version", 5)
                else:
                    with self.assertRaisesRegex(RuntimeError, "Z3 version"):
                        runner.run_step(cmd, root, os.environ.copy(), root, entries, "z3-version", 5)
                self.assertEqual(entries[0]["exit"], 0)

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
            root = pathlib.Path(tmp).resolve(strict=True)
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
            root = pathlib.Path(tmp).resolve(strict=True)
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
