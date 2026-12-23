#!/usr/bin/env python3
"""Read-only owner-approved Mac test queue broker; no check/merge/write access.

Issue prose is never executable. The broker emits a canonical ticket, to be
reviewed and transferred to a dedicated, disposable macOS runner separately.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import secrets
import stat
import subprocess
import sys

REPO = "toiroakr/chisel"
REPO_ID = 1375054096
OWNER_ID = 3090700
ISSUE = 547
SHA = r"[0-9a-f]{40}"
SUITES = {"native-manyan-macos-arm64", "native-manyan-z3-macos-arm64"}
REQUEST = re.compile(
    rf"<!-- local-mac-worker:v1 type=request suite=([a-z0-9-]+) repo={REPO}"
    rf" pr=([1-9][0-9]*) head=({SHA}) base=({SHA}) merge=({SHA}) -->"
)
SUPERSEDED = re.compile(r"<!-- local-mac-worker:v1 type=superseded ref=([1-9][0-9]*) -->")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(ticket):
    return (json.dumps(ticket, sort_keys=True, separators=(",", ":")) + "\n").encode()


def owner_comment(comment):
    return ((comment.get("user") or {}).get("id") == OWNER_ID
            and comment.get("author_association") == "OWNER"
            and isinstance(comment.get("created_at"), str)
            and comment["created_at"] == comment.get("updated_at"))


def parse_request(comment, approved):
    """An identity match alone is not a human authorization."""
    if comment.get("id") not in approved or not owner_comment(comment):
        raise ValueError("Request is not an explicitly approved, unedited owner comment")
    line = comment.get("body", "").splitlines()[0:1]
    match = REQUEST.fullmatch(line[0]) if line else None
    if not match or match[1] not in SUITES:
        raise ValueError("Invalid or unsupported structured request")
    suite, pr, head, base, merge = match.groups()
    return {"schema": 1, "repository": REPO, "repository_id": REPO_ID,
            "request_id": comment["id"], "suite": suite, "pr": int(pr),
            "head": head, "base": base, "merge": merge}


def superseded(comment, request_id):
    if not owner_comment(comment):
        return False
    line = comment.get("body", "").splitlines()[0:1]
    match = SUPERSEDED.fullmatch(line[0]) if line else None
    return bool(match and int(match[1]) == request_id)


def validate_ticket(ticket):
    keys = {"schema", "repository", "repository_id", "request_id", "suite", "pr", "head", "base", "merge"}
    if (set(ticket) != keys or ticket["schema"] != 1 or ticket["repository"] != REPO
            or ticket["repository_id"] != REPO_ID or ticket["suite"] not in SUITES
            or any(type(ticket[k]) is not int or ticket[k] <= 0 for k in ("pr", "request_id"))
            or any(not isinstance(ticket[k], str) or not re.fullmatch(SHA, ticket[k])
                   for k in ("head", "base", "merge"))):
        raise ValueError("Invalid ticket")


def validate_remote(ticket, pr, main, merge):
    validate_ticket(ticket)
    if (pr.get("number") != ticket["pr"] or pr.get("state") != "open" or pr.get("draft")
            or pr.get("merged") or pr.get("merge_commit_sha") != ticket["merge"]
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


def gh(path):
    return json.loads(subprocess.check_output(["gh", "api", "repos/" + REPO + "/" + path],
                                             text=True, timeout=30))


def publish_ticket(ticket, directory):
    """Claim exact suite/merge once; never silently repeat a failed claim."""
    directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    name = lease_key(ticket) + ".json"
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
            f.write(canonical(ticket))
            f.flush()
            os.fsync(f.fileno())
        # Atomic no-replace link: a crash cannot produce a partial public lease.
        os.link(temporary, name, src_dir_fd=fd, dst_dir_fd=fd, follow_symlinks=False)
        os.fsync(fd)
    finally:
        if staged:
            os.unlink(temporary, dir_fd=fd)
        os.close(fd)
    return directory / name


def issue_comments():
    # Pagination is explicit; a forged or stale result is not a lease release.
    page = 1
    while True:
        batch = gh(f"issues/{ISSUE}/comments?per_page=100&page={page}")
        if not isinstance(batch, list):
            raise ValueError("Invalid issue comments response")
        yield from batch
        if len(batch) < 100:
            return
        page += 1
        if page > 100:
            raise ValueError("Issue comment pagination limit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--approve-comment", type=int, required=True,
                        help="Exact owner comment ID independently approved by local operator")
    parser.add_argument("--state-dir", type=pathlib.Path, required=True,
                        help="Private persistent broker state; do not delete leases automatically")
    args = parser.parse_args()
    comment = gh(f"issues/comments/{args.approve_comment}")
    if comment.get("issue_url") != f"https://api.github.com/repos/{REPO}/issues/{ISSUE}":
        raise ValueError("Comment is not from the authorized queue issue")
    ticket = parse_request(comment, {args.approve_comment})
    if any(superseded(c, ticket["request_id"]) for c in issue_comments()):
        raise ValueError("Request has been superseded")
    validate_remote(ticket, gh(f"pulls/{ticket['pr']}"),
                    gh("git/ref/heads/main"), gh(f"git/commits/{ticket['merge']}"))
    path = publish_ticket(ticket, args.state_dir)
    print(json.dumps({"ticket": str(path), "sha256": digest(canonical(ticket)),
                      "status": "claimed", "executed": False}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, FileExistsError, subprocess.SubprocessError, OSError) as error:
        print(f"Local Mac broker refused request: {error}", file=sys.stderr)
        sys.exit(1)
