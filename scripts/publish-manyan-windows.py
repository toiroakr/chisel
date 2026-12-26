"""Publish or verify an exact, immutable Manyan release; never replace completed assets."""

import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
NOTICE_PATHS = {name: f"licenses/{name}" for name in ("manyan.txt", "mingw-w64.txt", "zig.txt", "README.md")}


def gh(*args, capture=False, token=None):
    env = os.environ.copy()
    if token:
        env["GH_TOKEN"] = token
    return subprocess.run(["gh", *args], env=env, check=True,
                          stdout=subprocess.PIPE if capture else None,
                          stderr=subprocess.PIPE if args[:2] == ("release", "download") else None).stdout


class Publisher:
    def __init__(self, repo, commit, manifest, candidate=None):
        if not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise RuntimeError("Expected exact workflow commit")
        self.repo, self.commit, self.manifest = repo, commit, manifest
        self.tag = manifest["releaseTag"]
        targets = list(manifest["targets"].values())
        names = {target["name"] for target in targets}
        if len(targets) != 2 or len(names) != 2 or names & NOTICE_PATHS.keys():
            raise RuntimeError("Expected exactly two distinct binary names")
        self.targets = {target["name"]: target for target in targets}
        self.names = set(self.targets) | NOTICE_PATHS.keys()
        self.candidate = pathlib.Path(candidate).resolve() if candidate else None

    def api(self, path, *args):
        return json.loads(gh("api", f"repos/{self.repo}/{path}", *args, capture=True))

    def raw(self, path, ref):
        return gh("api", "-H", "Accept: application/vnd.github.raw+json",
                  f"repos/{self.repo}/contents/{path}?ref={ref}", capture=True)

    def release(self, *args):
        # Verification uses the Actions token with attestations:read/write,
        # while release uploads/edits keep using the narrowly scoped App token.
        token = os.environ.get("ATTESTATION_TOKEN") if args[0] in ("verify", "verify-asset") else None
        return gh("release", *args, "--repo", self.repo, token=token)

    def require_immutable_setting(self):
        if self.api("immutable-releases", "-H", "X-GitHub-Api-Version: 2026-03-10").get("enabled") is not True:
            raise RuntimeError("Immutable releases must be enabled")

    def tag_commit(self):
        refs = self.api(f"git/matching-refs/tags/{self.tag}")
        exact = [r["object"] for r in refs if r["ref"] == f"refs/tags/{self.tag}"]
        if not exact:
            return None
        if len(exact) != 1:
            raise RuntimeError("Duplicate matching release tags")
        obj, seen = exact[0], set()
        for _ in range(16):
            sha, kind = obj["sha"], obj["type"]
            if not re.fullmatch(r"[0-9a-f]{40}", sha) or sha in seen:
                break
            if kind == "commit":
                return sha
            if kind != "tag":
                break
            seen.add(sha)
            obj = self.api(f"git/tags/{sha}")["object"]
        raise RuntimeError("Invalid annotated release tag")

    def inspect(self):
        ref = self.tag_commit()
        pages = self.api("releases?per_page=100", "--paginate", "--slurp")
        matches = [r for page in pages for r in page if r["tag_name"] == self.tag]
        if len(matches) > 1:
            raise RuntimeError("Duplicate matching releases")
        if not matches:
            if ref and ref != self.commit:
                raise RuntimeError("Existing tag points at another commit")
            return "absent", None, self.commit
        release = matches[0]
        if release["draft"]:
            if release["target_commitish"] != self.commit or (ref and ref != self.commit):
                raise RuntimeError("Draft or tag points at another commit")
            return "draft", release, self.commit
        if not ref or release.get("immutable") is not True:
            raise RuntimeError("Published release must have an exact immutable tag")
        if json.loads(self.raw("src/manyan-windows.json", ref)) != self.manifest:
            raise RuntimeError("Published tag manifest differs from workflow manifest")
        return "published", release, ref

    def verify_binary(self, name, data):
        target = self.targets[name]
        if len(data) != target["size"] or hashlib.sha256(data).hexdigest() != target["sha256"]:
            raise RuntimeError(f"Binary differs from pinned manifest: {name}")
        if self.candidate is not None and data != (self.candidate / name).read_bytes():
            raise RuntimeError(f"Downloaded binary differs from rebuilt candidate: {name}")

    def candidate_files(self):
        if not self.candidate or {p.name for p in self.candidate.iterdir()} != self.targets.keys():
            raise RuntimeError("Expected both rebuilt executables and no extra candidate files")
        for name in self.targets:
            p = self.candidate / name
            if not p.is_file() or p.is_symlink():
                raise RuntimeError("Invalid rebuilt candidate")
            self.verify_binary(name, p.read_bytes())

    def expected_notices(self, ref):
        # Existing releases must retain their own revision's notices, even
        # when the README or another tool's license changes on main.
        return {name: self.raw(path, ref) for name, path in NOTICE_PATHS.items()}

    def provenance(self, path):
        # The workflow always freshly rebuilds and attests these exact bytes
        # at self.commit, including when the immutable release has an older
        # tag. The release attestation and compare() verify the historical tag's
        # assets separately; never require a build attestation from that tag.
        gh("attestation", "verify", str(path), "--repo", self.repo,
           "--source-digest", self.commit, "--source-ref", "refs/heads/main",
           "--signer-workflow", f"{self.repo}/.github/workflows/publish-manyan-windows.yml",
           "--deny-self-hosted-runners", token=os.environ.get("ATTESTATION_TOKEN"))

    def uploaded(self, release):
        assets = release["assets"]
        names = [a["name"] for a in assets]
        if len(names) != len(set(names)) or not set(names) <= self.names:
            raise RuntimeError("Unexpected or duplicate release assets")
        if any(a.get("state") != "uploaded" for a in assets):
            raise RuntimeError("Incomplete asset: stop concurrent uploads and review the abandoned placeholder manually")
        return set(names)

    def download(self, name, directory):
        for attempt in range(3):
            with tempfile.TemporaryDirectory(dir=directory) as tmp:
                try:
                    self.release("download", self.tag, "--pattern", name, "--dir", tmp)
                except subprocess.CalledProcessError as error:
                    status = re.search(rb"^HTTP (500|502|503|504)\b", error.stderr or b"", re.MULTILINE)
                    if not status or attempt == 2:
                        if error.stderr:
                            print(error.stderr.decode(errors="replace").rstrip(), file=sys.stderr)
                        raise
                    print(f"Retrying download of {name} after HTTP {status[1].decode()}", flush=True)
                else:
                    (pathlib.Path(tmp) / name).rename(directory / name)
                    return
            time.sleep(2 ** attempt)

    def compare(self, release, ref, directory, *, allow_missing=False):
        current = self.uploaded(release)
        missing = self.names - current
        if missing and not allow_missing:
            raise RuntimeError(f"Missing release assets: {sorted(missing)}")
        notices = self.expected_notices(ref)
        for name in sorted(current):
            self.download(name, directory)
            data = (directory / name).read_bytes()
            if name in self.targets:
                self.verify_binary(name, data)
            elif data != notices[name]:
                raise RuntimeError(f"Notice differs from release commit: {name}")
        return missing

    def preflight(self):
        self.candidate_files()
        state, release, ref = self.inspect()
        if state == "published":
            with tempfile.TemporaryDirectory() as tmp:
                self.compare(release, ref, pathlib.Path(tmp))
        return state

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
        self.candidate_files()
        self.require_immutable_setting()
        state, release, ref = self.inspect()
        if state == "published":
            raise RuntimeError("Published releases cannot be modified")
        for name in self.targets:
            self.provenance(self.candidate / name)
        if state == "absent":
            self.release("create", self.tag, "--target", self.commit, "--draft", "--prerelease",
                         "--latest=false", "--title", f"Manyan {self.manifest['version']} Windows native binaries",
                         "--notes", "Pinned reproducible Windows binaries; see src/manyan-windows.json for source and SHA-256.")
            state, release, ref = self.inspect()
        if state != "draft":
            raise RuntimeError("Expected unpublished draft")
        # Incomplete starter placeholders deliberately require coordinated
        # manual recovery. No conditional asset DELETE API exists, and an
        # in-flight upload may complete between an observation and deletion.
        with tempfile.TemporaryDirectory() as tmp:
            directory = pathlib.Path(tmp)
            missing = self.compare(release, ref, directory, allow_missing=True)
            notices = self.expected_notices(ref)
            for name in sorted(missing):
                if name in self.targets:
                    p = self.candidate / name
                else:
                    p = directory / name
                    p.write_bytes(notices[name])
                self.release("upload", self.tag, str(p))
        state, release, ref = self.inspect()
        if state != "draft":
            raise RuntimeError("Expected unpublished draft")
        with tempfile.TemporaryDirectory() as tmp:
            directory = pathlib.Path(tmp)
            self.compare(release, ref, directory)
            for name in self.targets:
                self.provenance(directory / name)
        self.require_immutable_setting()
        # Repository writers must not edit draft assets during this workflow:
        # GitHub does not expose an atomic compare-and-publish API. This
        # recheck narrows but cannot eliminate the race.
        state, current, _ = self.inspect()
        if state != "draft" or self.release_snapshot(current) != self.release_snapshot(release):
            raise RuntimeError("Draft changed before publication")
        self.release("edit", self.tag, "--draft=false", "--prerelease", "--latest=false")

    def verify(self):
        state, release, ref = self.inspect()
        if state != "published":
            raise RuntimeError("Expected published immutable release")
        # Release attestations can take a short time to become available.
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
            self.compare(release, ref, directory)
            for name in sorted(self.names):
                self.release("verify-asset", self.tag, str(directory / name))
            for name in self.targets:
                self.provenance(directory / name)


def require_publication_workflow(env):
    repo = env.get("GITHUB_REPOSITORY", "")
    workflows = {f"{repo}/.github/workflows/{name}@refs/heads/main"
                 for name in ("release.yml", "publish-manyan-windows.yml")}
    if (not repo or env.get("GITHUB_ACTIONS") != "true"
            or env.get("GITHUB_WORKFLOW_REF") not in workflows
            or env.get("GITHUB_REF") != "refs/heads/main"):
        raise RuntimeError("Only the serialized main Manyan publication workflow may write releases")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=("preflight", "publish", "verify"))
    p.add_argument("--candidate", type=pathlib.Path)
    a = p.parse_args()
    manifest = json.loads((ROOT / "src/manyan-windows.json").read_text())
    publisher = Publisher(os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_SHA"], manifest, a.candidate)
    if a.phase == "preflight":
        status = publisher.preflight()
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            output.write(f"state={status}\n")
    elif a.phase == "publish":
        require_publication_workflow(os.environ)
        publisher.publish()
    else:
        publisher.verify()


if __name__ == "__main__":
    main()
