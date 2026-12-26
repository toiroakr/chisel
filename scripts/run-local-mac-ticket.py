#!/usr/bin/env python3
"""Execute an approved queue ticket only inside a disposable, credential-free Mac VM."""
import argparse
import datetime
import hashlib
import importlib.util
import json
import os
import pathlib
import platform
import signal
import stat
import selectors
import subprocess
import sys
import tempfile
import time

spec = importlib.util.spec_from_file_location("queue", pathlib.Path(__file__).with_name("local-mac-worker.py"))
queue = importlib.util.module_from_spec(spec)
spec.loader.exec_module(queue)
NODE_VERSION = "v26.15.1"
MAX_LOG_BYTES = 8 * 1024 * 1024


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def revalidate(ticket, api=queue.public_api):
    queue.validate_fresh(ticket)
    queue.validate_remote(ticket, api(f"pulls/{ticket['pr']}"),
                          api("git/ref/heads/main"), api(f"git/commits/{ticket['merge']}"))
    queue.validate_fresh(ticket)


def sandbox_env(home, toolchain):
    """Not a sandbox by itself: the operator must supply a separate disposable VM."""
    return {
        "PATH": str(toolchain) + ":/usr/bin:/bin:/usr/sbin:/sbin",
        "HOME": str(home), "TMPDIR": str(home), "CI": "true",
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
        "GIT_TERMINAL_PROMPT": "0", "GIT_ASKPASS": "/usr/bin/false",
        "GIT_SSH_COMMAND": "/usr/bin/false", "NPM_CONFIG_USERCONFIG": "/dev/null",
        "NPM_CONFIG_GLOBALCONFIG": "/dev/null", "NPM_CONFIG_CACHE": str(home / "npm-cache"),
        "CHISEL_MANYAN_CACHE": str(home / "manyan-cache"),
        "CHISEL_Z3_CACHE": str(home / "z3-cache"),
    }


def run_step(command, cwd, env, logs, entries, label, timeout=1200):
    path = logs / f"{label}.log"
    started = now()
    timed_out = False
    output_limited = False
    hash_log = hashlib.sha256()
    written = 0
    deadline = time.monotonic() + timeout
    with path.open("xb") as stream:
        proc = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(proc.stdout, selectors.EVENT_READ)
                while True:
                    remaining = deadline - time.monotonic()
                    if remaining <= 0 or not selector.select(remaining):
                        timed_out = True
                        break
                    chunk = os.read(proc.stdout.fileno(), 65536)
                    if not chunk:
                        break
                    allowed = chunk[:MAX_LOG_BYTES-written]
                    stream.write(allowed)
                    hash_log.update(allowed)
                    written += len(allowed)
                    if len(allowed) < len(chunk):
                        output_limited = True
                        break
            if not timed_out and not output_limited:
                try:
                    status = proc.wait(timeout=max(0.001, deadline-time.monotonic()))
                except subprocess.TimeoutExpired:
                    timed_out = True
        finally:
            # Also terminate descendants that may have closed stdout or outlived
            # the leader; this is cleanup, not the VM security boundary.
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            status = proc.wait()
            proc.stdout.close()
    entries.append({"step": label, "started": started, "finished": now(),
                    "exit": status, "timed_out": timed_out, "output_limited": output_limited,
                    "log_bytes": written, "log_sha256": hash_log.hexdigest()})
    if status != 0 or timed_out or output_limited:
        raise RuntimeError(f"Step failed: {label}")
    if label == "z3-version" and hash_log.hexdigest() != queue.digest(queue.Z3_ARM64_VERSION_LOG):
        raise RuntimeError("Unexpected Z3 version output")
    if label in {"node", "node-arch", "npm", "macos", "git-head", "git-parents", "git-tree", "prepare-z3"}:
        if written > 4096:
            raise RuntimeError(f"Unexpected large metadata output: {label}")
        return path.read_text(errors="replace").strip()
    return ""


def file_identity(info):
    return (info.st_dev, info.st_ino, info.st_mode, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns)


def observe_managed_binary(path, max_bytes=128*1024*1024):
    """A PR-controlled path is data; reject non-regular/symlink/oversized files."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= max_bytes:
            raise ValueError("Invalid managed binary file")
        count = 0
        digest = hashlib.sha256()
        while chunk := stream.read(min(65536, max_bytes-count+1)):
            count += len(chunk)
            if count > max_bytes:
                raise ValueError("Oversized managed binary file")
            digest.update(chunk)
        if count != info.st_size or file_identity(os.fstat(stream.fileno())) != file_identity(info):
            raise ValueError("Managed binary changed while hashing")
        if file_identity(path.lstat()) != file_identity(info):
            raise ValueError("Managed binary pathname changed while hashing")
    return digest.hexdigest(), file_identity(info)


def hash_managed_binary(path, max_bytes=128*1024*1024):
    return observe_managed_binary(path, max_bytes)[0]


def require_managed_binary(path, cache, expected):
    # Before/after evidence checks are advisory, not an atomic exec-by-fd
    # guarantee. Untrusted code inside the VM can still race a launch or
    # change and restore bytes; the outer broker never asserts execution trust.
    if not path.resolve().is_relative_to(cache) or observe_managed_binary(path) != expected:
        raise ValueError("Managed binary identity or bytes changed")


def execute(ticket, toolchain, results):
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise ValueError("Exact ARM64 Mac VM required; no Rosetta or Linux substitution")
    revalidate(ticket)
    # An existing result directory is never overwritten or reused.
    results.mkdir(mode=0o700, parents=False, exist_ok=False)
    entries = []
    report = {"ticket": ticket, "started": now(), "platform": platform.platform(),
              "architecture": platform.machine(), "steps": entries, "status": "failed",
              "isolation": "operator-confirmed disposable credential-free VM; not independently attested"}
    try:
        with tempfile.TemporaryDirectory(prefix="chisel-mac-ticket-") as tmp:
            # Capture the physical /private/... path before any guest code.
            # Never follow a later replacement of the cache to set the boundary.
            root = pathlib.Path(tmp).resolve(strict=True)
            home = root / "home"
            home.mkdir()
            checkout = root / "checkout"
            checkout.mkdir()
            env = sandbox_env(home, toolchain)
            git = "/usr/bin/git"
            node = str(toolchain / "node")
            npm = str(toolchain / "npm")

            def step(cmd, label, timeout=1200):
                queue.validate_fresh(ticket)
                remaining = ticket["expires_at"] - time.time()
                if remaining <= 0:
                    raise ValueError("Ticket expired before step")
                result = run_step(cmd, checkout, env, results, entries, label, min(timeout, remaining))
                queue.validate_fresh(ticket)
                return result

            if step([node, "-v"], "node", 30) != NODE_VERSION:
                raise ValueError("Wrong Node version")
            report["node"] = NODE_VERSION
            report["node_arch"] = step([node, "-p", "process.arch"], "node-arch", 30)
            if report["node_arch"] != "arm64":
                raise ValueError("Native ARM64 Node required")
            report["npm"] = step([npm, "-v"], "npm", 30)
            report["macos"] = step(["/usr/bin/sw_vers", "-productVersion"], "macos", 30)
            step([git, "init"], "git-init", 30)
            step([git, "config", "core.hooksPath", "/dev/null"], "git-no-hooks", 30)
            step([git, "fetch", "--no-tags", "--depth=2", f"https://github.com/{queue.REPO}.git",
                  f"refs/pull/{ticket['pr']}/merge"], "git-fetch", 180)
            if step([git, "rev-parse", "FETCH_HEAD"], "git-head", 30) != ticket["merge"]:
                raise ValueError("Fetched merge is not approved SHA")
            if step([git, "show", "-s", "--format=%P", "FETCH_HEAD"], "git-parents", 30).split() != [ticket["base"], ticket["head"]]:
                raise ValueError("Merge parents differ")
            step([git, "checkout", "--detach", ticket["merge"]], "git-checkout", 120)
            report["tree"] = step([git, "rev-parse", "HEAD^{tree}"], "git-tree", 30)
            revalidate(ticket)
            step([npm, "ci"], "npm-ci")
            step([npm, "run", "prepare:manyan"], "prepare-manyan")
            # Never derive an executable path from npm or PR log text.
            manyan = home / "manyan-cache/0.33.2/macos-arm64/manyan"
            if manyan.resolve(strict=True) != manyan or not os.access(manyan, os.X_OK):
                raise ValueError("Unexpected managed Manyan path or mode")
            manyan_identity = observe_managed_binary(manyan)
            if manyan_identity[0] != queue.MANYAN_ARM64_SHA256:
                raise ValueError("Unexpected managed Manyan hash")
            report["manyan_sha256"] = manyan_identity[0]
            vitest = [node, "node_modules/vitest/vitest.mjs", "run"]
            step(vitest + ["test/native-manyan.test.ts"], "native-manyan")
            require_managed_binary(manyan, manyan.parent, manyan_identity)
            if ticket["suite"] == "native-manyan-z3-macos-arm64":
                binary = home / "z3-cache/5.5.0/darwin-arm64/z3"
                prepared = step([node, "--import", "tsx", "scripts/prepare-z3.ts"], "prepare-z3")
                if prepared != str(binary) or binary.resolve(strict=True) != binary or not os.access(binary, os.X_OK):
                    raise ValueError("Unexpected managed Z3 path or mode")
                observed = observe_managed_binary(binary)
                if observed[0] != queue.Z3_ARM64_SHA256:
                    raise ValueError("Unexpected managed Z3 hash")
                report["z3_sha256"] = observed[0]

                def binary_step(cmd, label):
                    require_managed_binary(binary, binary.parent, observed)
                    step(cmd, label)
                    require_managed_binary(binary, binary.parent, observed)

                binary_step([str(binary), "-version"], "z3-version")
                env["CHISEL_TEST_Z3"] = str(binary)
                binary_step(vitest + ["test/native-z3.test.ts", "test/prove-smt.test.ts"], "native-z3")
                del env["CHISEL_TEST_Z3"]
                empty_path = home / "no-local-z3"
                empty_path.mkdir()
                env["PATH"] = str(empty_path)
                binary_step([node, "--import", "tsx", "src/cli.ts", "prove-machine",
                      "examples/open-machine.spec.ts", "--backend", "smt"], "managed-z3-smoke")
                require_managed_binary(manyan, manyan.parent, manyan_identity)
        # Include cleanup time in the final validity check.
        revalidate(ticket)
        report["status"] = "passed"
    except (RuntimeError, ValueError, OSError, subprocess.SubprocessError) as error:
        report["error"] = type(error).__name__
    finally:
        report["finished"] = now()
        if report["status"] == "passed":
            try:
                queue.validate_fresh(ticket, datetime.datetime.fromisoformat(report["finished"]).timestamp())
            except ValueError:
                report.update(status="failed", error="ValueError")
        (results / "result.json").write_bytes(queue.canonical(report))
    return report["status"] == "passed"


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--ticket", type=pathlib.Path, required=True)
    parser.add_argument("--approved-ticket-sha256", required=True)
    parser.add_argument("--allowed-signers", type=pathlib.Path, required=True)
    parser.add_argument("--toolchain-dir", type=pathlib.Path, required=True)
    parser.add_argument("--results", type=pathlib.Path, required=True)
    parser.add_argument("--confirm-disposable-mac-vm", action="store_true")
    args = parser.parse_args()
    if not args.confirm_disposable_mac_vm:
        parser.error("Execution requires explicit disposable credential-free Mac VM confirmation")
    try:
        raw = queue.bounded_read(args.ticket)
        if queue.digest(raw) != args.approved_ticket_sha256:
            parser.error("Ticket digest does not match independent approval")
        ticket = queue.verify_envelope(raw, args.allowed_signers)
        return 0 if execute(ticket, args.toolchain_dir.resolve(), args.results.resolve()) else 1
    except (ValueError, OSError, RuntimeError, subprocess.SubprocessError):
        print("Local Mac runner refused request", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
