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
    "z3.txt", "zig.txt", "mingw-w64.txt", "zig-libcxx.txt", "zig-libcxxabi.txt",
    "zig-libunwind.txt", "zig-mingw-pthread.txt", "zig-mingw-stdarg.txt",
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

    def inspect(self):
        # Matching refs returns an empty array for a missing tag, so an API
        # error is never treated as evidence that a release/tag is absent.
        refs = self.api(f"git/matching-refs/tags/{self.tag}")
        exact = [ref for ref in refs if ref["ref"] == f"refs/tags/{self.tag}"]
        if exact:
            if len(exact) != 1 or self.peel_tag(exact[0]["object"]) != self.commit:
                raise RuntimeError("Existing release tag does not identify the workflow commit")
        pages = self.api("releases?per_page=100", "--paginate", "--slurp")
        matches = [release for page in pages for release in page if release["tag_name"] == self.tag]
        if len(matches) > 1:
            raise RuntimeError("Multiple releases for the tag")
        if not matches:
            return "absent", None
        release = matches[0]
        if release["draft"]:
            if release["target_commitish"] != self.commit:
                raise RuntimeError("Draft was created for a different commit")
            return "draft", release
        if not exact:
            raise RuntimeError("Published release is missing its pinned tag")
        return "published", release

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

    def remove_empty_starters(self, release):
        # GitHub may leave a zero-byte starter after an upload 502. Only this
        # incomplete draft placeholder (never a completed asset) may be removed.
        files = self.candidate_files()
        assets = release["assets"]
        if len({a["name"] for a in assets}) != len(assets):
            raise RuntimeError("Duplicate draft assets")
        for asset in assets:
            if asset["name"] not in files:
                raise RuntimeError("Unexpected draft asset")
            if asset.get("state") == "starter":
                state, current = self.inspect()
                if (state != "draft" or current["id"] != release["id"]
                        or asset.get("size") != 0 or not isinstance(asset.get("id"), int)
                        or not any(a == asset for a in current["assets"])):
                    raise RuntimeError("Draft starter changed or is not empty")
                self.delete_empty_starter(asset["id"])
        return self.inspect()

    def delete_empty_starter(self, asset_id):
        gh("api", "--method", "DELETE", f"repos/{self.repo}/releases/assets/{asset_id}")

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
        missing = sorted(files.keys() - set(names))
        if missing and not allow_missing:
            raise RuntimeError(f"Missing release assets: {missing}")
        for name in names:
            self.release("download", self.tag, "--pattern", name, "--dir", str(directory))
            if (directory / name).read_bytes() != files[name].read_bytes():
                raise RuntimeError(f"Release asset differs from the exact candidate: {name}")
        return [files[name] for name in missing]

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
        # existing completed assets match. Never delete a completed asset
        # or use --clobber; only empty starter placeholders may be removed.
        state, release = self.remove_empty_starters(release)
        if state != "draft":
            raise RuntimeError("Draft changed before upload")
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
        if state != "draft" or current != release:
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("preflight", "publish", "verify"))
    parser.add_argument("--candidate", default="release")
    args = parser.parse_args()
    publisher = Publisher(os.environ["GITHUB_REPOSITORY"], os.environ["Z3_RELEASE_TAG"],
                          os.environ["GITHUB_SHA"], args.candidate)
    if args.phase == "preflight":
        state, _ = publisher.inspect()
        if state != "published":
            publisher.require_immutable_setting()
        print(f"Release state: {state}")
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            output.write(f"state={state}\n")
    elif args.phase == "publish":
        publisher.publish()
    else:
        publisher.verify()


if __name__ == "__main__":
    main()
