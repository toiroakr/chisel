"""Fail-closed publication and read-only recovery for the exact Z3 candidate."""

import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import tempfile
import time


ASSETS = {
    "z3-5.5.0-windows-x64.exe", "z3-5.5.0-windows-arm64.exe", "README-licenses.md",
    "z3.txt", "z3-windows-source.txt", "zig.txt", "mingw-w64.txt", "zig-libcxx.txt", "zig-libcxxabi.txt",
    "zig-libunwind.txt", "zig-mingw-pthread.txt", "zig-mingw-stdarg.txt",
    "zig-0.15.2-z3-header-notices.txt", "mingw-w64-widl.txt",
    "zig-libcxx-unicode.txt", "zig-libcxx-ryu.txt", "zig-windows-runtime.txt", "SHA256SUMS",
}


def verify_checksums(directory):
    files = {path.name: path for path in directory.iterdir()}
    if files.keys() != ASSETS or any(not p.is_file() or p.is_symlink() for p in files.values()):
        raise RuntimeError("Invalid release asset set")
    lines = files["SHA256SUMS"].read_text(encoding="ascii").splitlines()
    expected = {f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {name}"
                for name, path in files.items() if name != "SHA256SUMS"}
    if len(lines) != len(expected) or set(lines) != expected:
        raise RuntimeError("SHA256SUMS does not match every release asset")
    return files


def gh(*args, token=None, capture=False):
    env = os.environ.copy()
    if token is not None:
        env["GH_TOKEN"] = token
    return subprocess.run(["gh", *args], env=env, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def require_records(rows, key):
    if not isinstance(rows, list) or any(
        not isinstance(row, dict) or not isinstance(row.get(key), str) or not row[key].strip()
        for row in rows
    ):
        raise RuntimeError(f"Invalid GitHub records for {key}")


class Publisher:
    def __init__(self, repo, tag, commit, candidate):
        self.repo, self.tag, self.commit = repo, tag, commit
        self.candidate = pathlib.Path(candidate).resolve()

    def release(self, *args, **kwargs):
        return gh("release", *args, "--repo", self.repo, **kwargs)

    def api(self, path, *args):
        return json.loads(gh("api", f"repos/{self.repo}/{path}", *args, capture=True))

    def require_immutable_setting(self):
        if self.api("immutable-releases", "--header", "X-GitHub-Api-Version: 2026-03-10").get("enabled") is not True:
            raise RuntimeError("Immutable releases must be enabled before publication")

    def inspect(self, *, candidate_only=False):
        # Matching refs returns an empty array for a missing tag, so an API
        # error is never treated as evidence that a release/tag is absent.
        refs = self.api(f"git/matching-refs/tags/{self.tag}")
        require_records(refs, "ref")
        exact = [ref for ref in refs if ref["ref"] == f"refs/tags/{self.tag}"]
        if exact:
            if len(exact) != 1 or self.peel_tag(exact[0]["object"]) != self.commit:
                raise RuntimeError("Existing release tag does not identify the workflow commit")
        pages = self.api("releases?per_page=100", "--paginate", "--slurp")
        if not isinstance(pages, list) or not pages:
            raise RuntimeError("Invalid GitHub release pages")
        for page in pages:
            require_records(page, "tag_name")
        matches = [release for page in pages for release in page if release["tag_name"] == self.tag]
        if len(matches) > 1:
            raise RuntimeError("Multiple releases for the tag")
        if not matches:
            if exact and candidate_only:
                raise RuntimeError("Unexpected Z3 tag without a visible release")
            return "absent", None
        release = matches[0]
        if not isinstance(release.get("draft"), bool):
            raise RuntimeError("Invalid GitHub release draft state")
        if release["draft"]:
            if release["target_commitish"] != self.commit:
                raise RuntimeError("Draft was created for a different commit")
            return "draft", release
        if not exact:
            raise RuntimeError("Published release is missing its pinned tag")
        return "published", release

    def candidate_state(self):
        state, _ = self.inspect(candidate_only=True)
        if state == "draft":
            raise RuntimeError("Unexpected Windows Z3 draft while publication is blocked")
        return state

    def check_candidate(self, initial, event):
        state = self.candidate_state()
        if state != initial:
            raise RuntimeError("Release state changed during candidate verification")
        if state == "published":
            self.verify()
            return "Verified the existing immutable Windows Z3 release."
        if state != "absent" or event != "push":
            raise RuntimeError("Windows Z3 publication blocked pending #543 and owner approval")
        return "Signed Windows Z3 candidate only. Publication remains blocked pending #543 and owner approval."

    def preflight(self, *, read_only=False):
        """With the read token classify the release; only a writer may check the repository setting."""
        state, _ = self.inspect()
        if not read_only and state != "published":
            self.require_immutable_setting()
        return state

    def peel_tag(self, obj):
        seen = set()
        for _ in range(16):
            sha = obj["sha"]
            if not re.fullmatch(r"[0-9a-f]{40}", sha) or sha in seen:
                raise RuntimeError("Invalid or cyclic release tag object")
            if obj["type"] == "commit":
                return sha
            if obj["type"] != "tag":
                break
            seen.add(sha)
            obj = self.api(f"git/tags/{sha}")["object"]
        raise RuntimeError("Release tag does not resolve to a commit")

    def provenance(self, path):
        gh("attestation", "verify", str(path), "--repo", self.repo,
           "--source-digest", self.commit, "--source-ref", "refs/heads/main",
           "--signer-workflow", f"{self.repo}/.github/workflows/publish-z3-windows.yml",
           "--deny-self-hosted-runners", token=os.environ.get("ATTESTATION_TOKEN"))

    def candidate_files(self):
        return verify_checksums(self.candidate)

    def compare_assets(self, release, directory, *, allow_missing):
        files = self.candidate_files()
        names = [asset["name"] for asset in release["assets"]]
        if len(names) != len(set(names)) or not set(names) <= files.keys():
            raise RuntimeError("Unexpected or duplicate existing release assets")
        if any(asset.get("state") != "uploaded" for asset in release["assets"]):
            raise RuntimeError("Incomplete release asset; stop concurrent uploads and review the abandoned placeholder manually")
        missing = sorted(files.keys() - set(names))
        if missing and not allow_missing:
            raise RuntimeError(f"Missing release assets: {missing}")
        for name in names:
            self.release("download", self.tag, "--pattern", name, "--dir", str(directory))
            if (directory / name).read_bytes() != files[name].read_bytes():
                raise RuntimeError(f"Release asset differs from the exact candidate: {name}")
        return [files[name] for name in missing]

    @staticmethod
    def release_snapshot(release):
        # Asset download_count can change as verification downloads the draft.
        # Compare identity and content metadata, not volatile counters.
        fields = ("id", "name", "state", "size", "digest", "created_at", "updated_at")
        assets = sorted(release["assets"], key=lambda asset: asset["name"])
        return (
            tuple(release.get(field) for field in ("id", "tag_name", "draft", "target_commitish", "immutable")),
            tuple(tuple(asset.get(field) for field in fields) for asset in assets),
        )

    def publish(self):
        self.require_immutable_setting()
        state, release = self.inspect()
        if state == "published":
            raise RuntimeError("Already published: only read-only verification is permitted")
        for path in self.candidate_files().values():
            self.provenance(path)
        if state == "absent":
            self.release("create", self.tag, "--target", self.commit, "--draft", "--prerelease",
                         "--latest=false", "--title", "Z3 5.5.0 Windows static binaries",
                         "--notes", "Pinned Zig 0.15.2 x64 and ARM64 builds. Two independent Linux builds matched, and Windows runners executed these exact files. SHA256SUMS and all identified notices are attached.")
            state, release = self.inspect()
        if state != "draft":
            raise RuntimeError("Expected an unpublished draft")
        # Resume only a draft for the same commit, and only if all of its
        # existing assets match. GitHub exposes no atomic conditional
        # asset deletion, so even a starter may not be deleted automatically:
        # a repository writer must stop all uploads and remove an abandoned
        # placeholder manually. Never delete or use --clobber.
        with tempfile.TemporaryDirectory() as tmp:
            missing = self.compare_assets(release, pathlib.Path(tmp), allow_missing=True)
        if missing:
            self.release("upload", self.tag, *(str(path) for path in missing))
        state, release = self.inspect()
        if state != "draft":
            raise RuntimeError("Expected an unpublished draft before final verification")
        with tempfile.TemporaryDirectory() as tmp:
            directory = pathlib.Path(tmp)
            self.compare_assets(release, directory, allow_missing=False)
            verify_checksums(directory)
            for path in directory.iterdir():
                self.provenance(path)
        self.require_immutable_setting()
        # Repository writers must not edit draft assets during publication.
        # This metadata comparison narrows the race but GitHub has no atomic
        # compare-and-publish API; post-publication verification remains required.
        state, current = self.inspect()
        if state != "draft" or self.release_snapshot(current) != self.release_snapshot(release):
            raise RuntimeError("Release changed before publication")
        self.release("edit", self.tag, "--draft=false", "--prerelease", "--latest=false")

    def verify(self):
        # This is deliberately read-only and can be rerun after a successful
        # publication even when the first verification was interrupted.
        state, release = self.inspect()
        if state != "published" or release.get("immutable") is not True:
            raise RuntimeError("Expected a published immutable release")
        for attempt in range(12):
            try:
                self.release("verify", self.tag)
                break
            except subprocess.CalledProcessError:
                if attempt == 11:
                    raise
                time.sleep(10)
        with tempfile.TemporaryDirectory() as tmp:
            directory = pathlib.Path(tmp)
            self.compare_assets(release, directory, allow_missing=False)
            for path in directory.iterdir():
                self.release("verify-asset", self.tag, str(path))
                self.provenance(path)
            verify_checksums(directory)


def require_candidate_workflow(env):
    repo = env.get("GITHUB_REPOSITORY", "")
    if (not repo or env.get("GITHUB_ACTIONS") != "true"
            or env.get("GITHUB_WORKFLOW_REF") != f"{repo}/.github/workflows/publish-z3-windows.yml@refs/heads/main"
            or env.get("GITHUB_REF") != "refs/heads/main"
            or env.get("Z3_RELEASE_TAG") != "z3-v5.5.0-zig.1"):
        raise RuntimeError("Expected the serialized main Windows Z3 workflow")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("inspect", "check-candidate", "verify"))
    parser.add_argument("--candidate", default="release")
    args = parser.parse_args()
    publisher = Publisher(os.environ["GITHUB_REPOSITORY"], os.environ["Z3_RELEASE_TAG"],
                          os.environ["GITHUB_SHA"], args.candidate)
    if args.phase == "inspect":
        require_candidate_workflow(os.environ)
        state = publisher.candidate_state()
        print(f"Release state: {state}")
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            output.write(f"state={state}\n")
    elif args.phase == "check-candidate":
        require_candidate_workflow(os.environ)
        result = publisher.check_candidate(os.environ["INITIAL_STATE"], os.environ["GITHUB_EVENT_NAME"])
        print(result)
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            print(result, file=summary)
    else:
        publisher.verify()


if __name__ == "__main__":
    main()
