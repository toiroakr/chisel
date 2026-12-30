#!/usr/bin/env python3
"""Read-only broker for independently signed Mac test tickets.

Public issue/PR content is never an authorization channel. No execution,
check/merge/write access, or automatic dispatch.
"""
import argparse
import datetime
import hashlib
import http.client
import json
import os
import pathlib
import re
import secrets
import stat
import subprocess
import sys
import tempfile
import time

REPO = "toiroakr/chisel"
REPO_ID = 1375054096
SHA = r"[0-9a-f]{40}"
SUITES = {"native-manyan-macos-arm64", "native-manyan-z3-macos-arm64"}
PRINCIPAL = "chisel-mac-approver"
NAMESPACE = "chisel-mac-ticket-v2"
MAX_TTL = 7200
MAX_INPUT = 16384
# Independent of the checkout inside the guest. Review with the signed suite.
MANYAN_ARM64_SHA256 = "732dbefcdc1b0d577aa6556d4cff7c1490f8548e71cf37f46c9791229b6bbe55"
Z3_ARM64_SHA256 = "f14c495a26147f522d49e0ee82f875163b36599d39ebbaa8e6559f669f0e56b0"
Z3_ARM64_VERSION_LOG = b"Z3 version 5.5.0 - 64 bit - build hashcode a73b5d76aeb833b3e5a7cc4be0d5d4a300994b6c\n"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(ticket):
    return (json.dumps(ticket, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def validate_ticket(ticket):
    keys = {"schema", "repository", "repository_id", "suite", "pr", "head", "base",
            "merge", "issued_at", "expires_at", "nonce"}
    if (not isinstance(ticket, dict) or set(ticket) != keys
            or type(ticket["schema"]) is not int or ticket["schema"] != 2
            or ticket["repository"] != REPO or type(ticket["repository_id"]) is not int
            or ticket["repository_id"] != REPO_ID
            or not isinstance(ticket["suite"], str) or ticket["suite"] not in SUITES
            or type(ticket["pr"]) is not int or not 0 < ticket["pr"] <= 2**31-1
            or any(not isinstance(ticket[k], str) or not re.fullmatch(SHA, ticket[k])
                   for k in ("head", "base", "merge"))
            or not isinstance(ticket["nonce"], str) or not re.fullmatch(r"[0-9a-f]{64}", ticket["nonce"])
            or any(type(ticket[k]) is not int for k in ("issued_at", "expires_at"))
            or not 0 < ticket["expires_at"] - ticket["issued_at"] <= MAX_TTL):
        raise ValueError("Invalid signed ticket schema")


def validate_fresh(ticket, now=None):
    validate_ticket(ticket)
    now = int(time.time()) if now is None else now
    if not ticket["issued_at"] <= now < ticket["expires_at"]:
        raise ValueError("Ticket outside authorization validity window")


def bounded_read(path, limit=MAX_INPUT):
    # Files are local data, never commands; bound even a file changed mid-read.
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > limit:
            raise ValueError("Invalid local input file")
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("Oversized local input file")
    return raw


def verify_envelope(raw, allowed_signers, now=None):
    if len(raw) > MAX_INPUT:
        raise ValueError("Oversized signed envelope")
    envelope = json.loads(raw)
    if (not isinstance(envelope, dict) or set(envelope) != {"ticket", "signature"}
            or raw != canonical(envelope) or not isinstance(envelope["signature"], str)):
        raise ValueError("Invalid canonical signed envelope")
    ticket = envelope["ticket"]
    validate_fresh(ticket, now)
    sig = envelope["signature"].encode("ascii")
    if not sig.startswith(b"-----BEGIN SSH SIGNATURE-----\n") or not sig.endswith(b"-----END SSH SIGNATURE-----\n"):
        raise ValueError("Invalid SSH signature format")
    if not os.access("/usr/bin/ssh-keygen", os.X_OK):
        raise ValueError("Trusted OpenSSH ssh-keygen is required at /usr/bin/ssh-keygen")
    # Copy the independently configured trust store and signature into a
    # private temporary directory. No PR/issue text, SSH agent, or PATH lookup.
    trust = bounded_read(allowed_signers)
    with tempfile.TemporaryDirectory(prefix="chisel-mac-signature-") as tmp:
        root = pathlib.Path(tmp)
        (root / "allowed").write_bytes(trust)
        (root / "signature").write_bytes(sig)
        verification = subprocess.run(
            ["/usr/bin/ssh-keygen", "-Y", "verify", "-f", str(root / "allowed"),
             "-I", PRINCIPAL, "-n", NAMESPACE, "-s", str(root / "signature")],
            input=canonical(ticket), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            env={"PATH": "/usr/bin:/bin", "HOME": tmp}, timeout=10, check=False)
        if verification.returncode != 0:
            raise ValueError("Independent ticket signature rejected")
    return ticket


def validate_remote(ticket, pr, main, merge):
    validate_ticket(ticket)
    if (type(pr.get("number")) is not int or pr.get("number") != ticket["pr"]
            or pr.get("state") != "open" or pr.get("draft") is not False
            or pr.get("merged") is not False or pr.get("merge_commit_sha") != ticket["merge"]
            or (pr.get("head") or {}).get("sha") != ticket["head"]
            or ((pr.get("head") or {}).get("repo") or {}).get("id") != REPO_ID
            or (pr.get("base") or {}).get("sha") != ticket["base"]
            or ((pr.get("base") or {}).get("repo") or {}).get("id") != REPO_ID
            or (pr.get("base") or {}).get("ref") != "main"
            or main.get("object", {}).get("sha") != ticket["base"]
            or merge.get("sha") != ticket["merge"]
            or [p.get("sha") for p in merge.get("parents", [])] != [ticket["base"], ticket["head"]]):
        raise ValueError("Stale, foreign, closed, or unverified PR merge")


def lease_key(ticket):
    validate_ticket(ticket)
    return digest(canonical({k: ticket[k] for k in ("suite", "head", "base", "merge", "repository_id")}))


def public_api(path):
    # Both processes need only public metadata at this exact origin. No CLI,
    # credentials, proxy discovery or automatic redirect handling.
    connection = http.client.HTTPSConnection("api.github.com", timeout=30)
    try:
        connection.request("GET", f"/repos/{REPO}/{path}",
                           headers={"User-Agent": "chisel-local-mac-ticket", "Accept": "application/vnd.github+json"})
        response = connection.getresponse()
        if response.status != 200:
            raise ValueError("GitHub metadata unavailable")
        limit = 10 * 1024 * 1024
        raw = response.read(limit + 1)
        if len(raw) > limit:
            raise ValueError("GitHub metadata too large")
        result = json.loads(raw)
        if not isinstance(result, dict):
            raise ValueError("Unexpected GitHub metadata")
        return result
    except http.client.HTTPException as error:
        raise ValueError("Invalid GitHub response") from error
    finally:
        connection.close()


def publish_ticket(ticket, raw, directory):
    """Claim exact suite/merge once; never silently repeat a failed claim."""
    directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    validate_fresh(ticket)
    name = lease_key(ticket) + ".json"
    nonce_name = "nonce-" + ticket["nonce"] + ".json"
    # Use an opened, non-symlink directory and relative operations; reject
    # directories another account could use to remove or replace leases.
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    fd = os.open(directory, flags)
    temporary = ".pending-" + secrets.token_hex(16)
    staged = False
    try:
        info = os.fstat(fd)
        if info.st_uid != os.getuid() or stat.S_IMODE(info.st_mode) != 0o700:
            raise ValueError("Broker state directory must be owned by this user and mode 0700")
        lease = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
                        0o600, dir_fd=fd)
        staged = True
        with os.fdopen(lease, "wb") as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        # Atomic no-replace link: a crash cannot produce a partial public lease.
        # Claim nonce first, even if the tuple subsequently conflicts. A
        # crash or a failed second link burns the nonce (fail closed).
        os.link(temporary, nonce_name, src_dir_fd=fd, dst_dir_fd=fd, follow_symlinks=False)
        os.fsync(fd)
        os.link(temporary, name, src_dir_fd=fd, dst_dir_fd=fd, follow_symlinks=False)
        os.fsync(fd)
    finally:
        if staged:
            os.unlink(temporary, dir_fd=fd)
        os.close(fd)
    return directory / name


def inspect_result(ticket, directory, expected_tree):
    """Check copied evidence outside the VM; never interpret or relay log prose.

    Hash consistency is not an attestation of the VM or its exit codes.
    """
    inspection_time = time.time()
    validate_fresh(ticket, inspection_time)
    if not directory.is_dir() or directory.is_symlink():
        raise ValueError("Evidence must be copied to a local directory")
    raw = bounded_read(directory / "result.json", 65536)
    report = json.loads(raw)
    if raw != canonical(report):
        raise ValueError("Expected canonical advisory result")
    if (not isinstance(report, dict) or canonical(report.get("ticket")) != canonical(ticket)
            or report.get("status") != "passed" or report.get("architecture") != "arm64"
            or report.get("node") != "v26.15.1" or report.get("node_arch") != "arm64"
            or not isinstance(expected_tree, str) or not re.fullmatch(SHA, expected_tree)
            or report.get("tree") != expected_tree):
        raise ValueError("Missing or inconsistent advisory result")
    macos, npm = report.get("macos"), report.get("npm")
    if (not isinstance(macos, str) or not re.fullmatch(r"[0-9]{1,3}\.[0-9]{1,3}(?:\.[0-9]{1,3})?", macos)
            or not isinstance(npm, str) or not re.fullmatch(r"[0-9]{1,4}\.[0-9]{1,4}\.[0-9]{1,4}", npm)):
        raise ValueError("Invalid advisory OS or npm version")
    if report.get("manyan_sha256") != MANYAN_ARM64_SHA256:
        raise ValueError("Missing or unexpected managed Manyan hash")
    labels = ["node", "node-arch", "npm", "macos", "git-init", "git-no-hooks", "git-fetch", "git-head",
              "git-parents", "git-checkout", "git-tree", "npm-ci", "prepare-manyan", "native-manyan"]
    if ticket["suite"] == "native-manyan-z3-macos-arm64":
        labels += ["prepare-z3", "z3-version", "native-z3", "managed-z3-smoke"]
        if (not isinstance(report.get("z3_sha256"), str)
                or not re.fullmatch(r"[0-9a-f]{64}", report["z3_sha256"])):
            raise ValueError("Missing managed Z3 hash")
        if report["z3_sha256"] != Z3_ARM64_SHA256:
            raise ValueError("Unexpected managed Z3 hash")
    steps = report.get("steps")
    if not isinstance(steps, list) or len(steps) != len(labels):
        raise ValueError("Unexpected advisory step set")
    expected_files = {"result.json", *(label + ".log" for label in labels)}
    with os.scandir(directory) as entries:
        for entry in entries:
            if entry.name not in expected_files:
                raise ValueError("Unexpected evidence file")
            expected_files.remove(entry.name)
    if expected_files:
        raise ValueError("Incomplete evidence file set")

    def timestamp(value):
        if not isinstance(value, str) or not re.fullmatch(
                r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,6})?\+00:00", value):
            raise ValueError("Invalid evidence timestamp")
        return datetime.datetime.fromisoformat(value).timestamp()

    start, end = timestamp(report.get("started")), timestamp(report.get("finished"))
    if not ticket["issued_at"] <= start <= end < ticket["expires_at"]:
        raise ValueError("Evidence outside signed window")
    if end > inspection_time:
        raise ValueError("Advisory result finished in the future")
    previous = start
    evidence = []
    known_logs = {
        "macos": macos.encode(), "npm": npm.encode(),
        "node": b"v26.15.1", "node-arch": b"arm64", "git-head": ticket["merge"].encode(),
        "git-parents": (ticket["base"]+" "+ticket["head"]).encode(),
        "git-tree": expected_tree.encode(),
    }
    for step, label in zip(steps, labels):
        if (not isinstance(step, dict) or step.get("step") != label
                or type(step.get("exit")) is not int or step["exit"] != 0
                or step.get("timed_out") is not False or step.get("output_limited") is not False
                or type(step.get("log_bytes")) is not int or not 0 <= step["log_bytes"] <= 8*1024*1024
                or not isinstance(step.get("log_sha256"), str)
                or not re.fullmatch(r"[0-9a-f]{64}", step["log_sha256"])):
            raise ValueError("Incorrect advisory step metadata")
        began, finished = timestamp(step.get("started")), timestamp(step.get("finished"))
        if not previous <= began <= finished <= end:
            raise ValueError("Invalid advisory step ordering")
        previous = finished
        log = bounded_read(directory / (label + ".log"), 8*1024*1024)
        if len(log) != step["log_bytes"] or digest(log) != step["log_sha256"]:
            raise ValueError("Advisory log hash mismatch")
        if label == "z3-version" and log != Z3_ARM64_VERSION_LOG:
            raise ValueError("Unexpected Z3 version output")
        if label in known_logs and log.strip() != known_logs[label]:
            raise ValueError("Advisory metadata log differs from exact ticket")
        evidence.append({"step": label, "bytes": len(log), "sha256": digest(log), "exit": 0,
                         "started": step["started"], "finished": step["finished"]})
    validate_fresh(ticket)
    # No VM-provided prose, commands, environment or raw logs in broker stdout.
    summary = {"status": "advisory-evidence-consistent", "authoritative_check": False,
               "ticket_sha256": digest(canonical(ticket)), "steps": evidence,
               "suite": ticket["suite"], "head": ticket["head"], "base": ticket["base"],
               "merge": ticket["merge"], "tree": expected_tree, "architecture": "arm64",
               "macos": macos, "node": report["node"], "npm": npm,
               "manyan_sha256": MANYAN_ARM64_SHA256,
               "started": report["started"], "finished": report["finished"]}
    if ticket["suite"] == "native-manyan-z3-macos-arm64":
        summary["z3_sha256"] = Z3_ARM64_SHA256
    return summary


def current_merge(ticket):
    merge = public_api(f"git/commits/{ticket['merge']}")
    validate_remote(ticket, public_api(f"pulls/{ticket['pr']}"), public_api("git/ref/heads/main"), merge)
    validate_fresh(ticket)
    return merge


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--signed-envelope", type=pathlib.Path, required=True,
                        help="Canonical ticket and detached signature from independent approver")
    parser.add_argument("--allowed-signers", type=pathlib.Path, required=True,
                        help="Independently installed trusted signer public-key file")
    parser.add_argument("--state-dir", type=pathlib.Path, required=True,
                        help="Private persistent broker state; never delete claims to retry")
    parser.add_argument("--inspect-results", type=pathlib.Path,
                        help="Inspect copied VM evidence for an existing claim (advisory only)")
    args = parser.parse_args()
    raw = bounded_read(args.signed_envelope)
    ticket = verify_envelope(raw, args.allowed_signers)
    merge = current_merge(ticket)
    if args.inspect_results is not None:
        # Require both persistent claims; never implicitly claim or dispatch.
        info = args.state_dir.lstat()
        if (not stat.S_ISDIR(info.st_mode) or stat.S_IMODE(info.st_mode) != 0o700
                or info.st_uid != os.getuid()):
            raise ValueError("Invalid broker state")
        for name in (lease_key(ticket) + ".json", "nonce-" + ticket["nonce"] + ".json"):
            if bounded_read(args.state_dir / name) != raw:
                raise ValueError("Evidence does not match existing signed claim")
        validate_fresh(ticket)
        summary = inspect_result(ticket, args.inspect_results, (merge.get("tree") or {}).get("sha"))
        summary["envelope_sha256"] = digest(raw)
        current_merge(ticket)
        print(json.dumps(summary))
        return
    path = publish_ticket(ticket, raw, args.state_dir)
    print(json.dumps({"ticket": str(path), "sha256": digest(raw),
                      "status": "claimed", "executed": False}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, FileExistsError, subprocess.SubprocessError, OSError) as error:
        print("Local Mac broker refused request", file=sys.stderr)
        sys.exit(1)
