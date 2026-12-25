"""Query exact native/build input identities; advisory coverage is incomplete."""
import argparse
import ast
import json
import pathlib
import re
import sys
import urllib.request
from urllib.parse import urlsplit

ROOT = pathlib.Path(__file__).resolve().parents[1]
OSV = "https://api.osv.dev/v1/query"
COMMIT = re.compile(r"[a-f0-9]{40}")
PIN = re.compile(r"([a-zA-Z0-9_-]+)==([0-9]+(?:\.[0-9]+)+)((?:\s+--hash=sha256:[a-f0-9]{64})+)")
NPM_VERSION = re.compile(r"(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)")
PYPI_VERSION = re.compile(r"[0-9]+(?:\.[0-9]+)+")
# Source tags resolved to commits independently of the advisory service.
# Do not guess an upstream source commit for a new compiler/package release.
SOURCE_COMMITS = {
    ("z3", "5.5.0"): "a73b5d76aeb833b3e5a7cc4be0d5d4a300994b6c",
    ("zig", "0.17.1"): "be248cc1fdc3cc654f9ec8ba68514bcb93b204fe",
    ("zig", "0.15.2"): "e4cbd752c8c05f131051f8c873cff7823177d7d3",
}
LINUX_X64_WHEELS = {
    "0.17.1": "ea6cc5d87b033cf0aedfbc8f9549a908cae6c50ac31f1698188fa48a74524b54",
    "0.15.2": "806316453d1ede7174ed3fefb8e5348154629089c3bb5fe812dfd0e172fac130",
}


def pinned_requirements(path):
    """Parse just the fully pinned, hashed syntax used by the input files."""
    pending = ""
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            if pending:
                raise ValueError(f"Interrupted build tool continuation: {path.name}")
            continue
        if line.endswith("\\"):
            pending += line[:-1].rstrip() + " "
            continue
        logical = pending + line
        pending = ""
        match = PIN.fullmatch(logical)
        if not match:
            raise ValueError(f"Invalid hashed build tool pin: {path.name}")
        hashes = match[3].split()
        if len(hashes) != len(set(hashes)):
            raise ValueError(f"Duplicate build tool hash: {path.name}")
        yield match[1], match[2], {item.removeprefix("--hash=sha256:") for item in hashes}
    if pending:
        raise ValueError(f"Unterminated build tool continuation: {path.name}")


def identities(root):
    results = []
    def add(scope, name, query):
        item = {"scope": scope, "name": name, "query": query}
        if item not in results:
            results.append(item)
    def package(scope, ecosystem, name, version):
        pattern = NPM_VERSION if ecosystem == "npm" else PYPI_VERSION
        if not isinstance(version, str) or not pattern.fullmatch(version):
            raise ValueError(f"Missing or invalid version: {name}")
        add(scope, name, {"package": {"ecosystem": ecosystem, "name": name}, "version": version})
    def commit(scope, name, digest):
        if not isinstance(digest, str) or not COMMIT.fullmatch(digest):
            raise ValueError(f"Missing or invalid commit: {name}")
        add(scope, name, {"commit": digest})

    manyan = json.loads((root / "src/manyan-windows.json").read_text())
    package("runtime", "npm", "@soasme/manyan", manyan["version"])
    commit("runtime", "Manyan upstream", manyan["sourceCommit"])
    z3 = json.loads((root / "src/z3-assets.json").read_text())
    # Read the distribution version from the exact pinned wheel URLs,
    # not a guessed equivalence between Z3's source and Python versions.
    wheels = set()
    for target in z3["targets"].values():
        url = urlsplit(target["url"])
        if url.scheme != "https" or url.netloc != "files.pythonhosted.org":
            raise ValueError("Unexpected Z3 wheel source")
        match = re.fullmatch(r"z3_solver-([0-9]+(?:\.[0-9]+)+)-[^/]+\.whl", url.path.rsplit("/", 1)[-1])
        if not match:
            raise ValueError("Unexpected Z3 wheel filename")
        wheels.add(match[1])
    if len(wheels) != 1:
        raise ValueError("Inconsistent Z3 wheel versions")
    package("runtime", "PyPI", "z3-solver", wheels.pop())
    commit("runtime", "Z3 upstream", SOURCE_COMMITS[("z3", z3["version"])])
    builder = ast.parse((root / "scripts/build-z3-windows.py").read_text())
    builder_versions = [
        ast.literal_eval(node.value) for node in builder.body
        if isinstance(node, ast.Assign) and any(isinstance(target, ast.Name) and target.id == "VERSION"
                                                for target in node.targets)
    ]
    if builder_versions != [z3["version"]]:
        raise ValueError("Windows Z3 builder version differs from the scanned Z3 pin")
    for requirements, scope, required in (
        ("zig-requirements.txt", "build-tool", {"ziglang"}),
        ("z3-windows-build-requirements.txt", "build-tool", {"ziglang", "cmake", "ninja"}),
        ("elf-audit-requirements.txt", "audit-tool", {"pyelftools"}),
    ):
        seen = set()
        for name, version, hashes in pinned_requirements(root / "scripts" / requirements):
            if name in seen:
                raise ValueError(f"Duplicate build tool pin: {name}")
            seen.add(name)
            if requirements == "zig-requirements.txt" and name == "ziglang" and version != manyan["zigVersion"]:
                raise ValueError("Manyan compiler pin differs from scanned requirements")
            package(scope, "PyPI", name, version)
            if name == "ziglang":
                source = SOURCE_COMMITS.get(("zig", version))
                if not source or LINUX_X64_WHEELS.get(version) not in hashes:
                    raise ValueError(f"Missing reviewed Zig source or Linux x64 wheel pin for {version}")
                commit("compiler-and-runtime", "Zig upstream", source)
        if seen != required:
            raise ValueError(f"Build tool inventory changed: {requirements}")
    return results


def query_one(query, fetch):
    advisories = []
    page_tokens = set()
    for _ in range(100):
        response = fetch(query)
        if not isinstance(response, dict) or set(response) - {"vulns", "next_page_token"}:
            raise ValueError("Invalid OSV response")
        vulns = response.get("vulns", [])
        if not isinstance(vulns, list) or any(not isinstance(v, dict) or not isinstance(v.get("id"), str)
                                              or not v["id"] for v in vulns):
            raise ValueError("Invalid OSV advisory list")
        advisories.extend(v["id"] for v in vulns)
        token = response.get("next_page_token")
        if token is None:
            return sorted(set(advisories))
        if not isinstance(token, str) or not token or token in page_tokens:
            raise ValueError("Invalid OSV pagination token")
        page_tokens.add(token)
        query = {**query, "page_token": token}
    raise ValueError("OSV pagination limit exceeded")


def fetch(query):
    req = urllib.request.Request(OSV, data=json.dumps(query).encode(), headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as result:
        if result.status != 200:
            raise RuntimeError(f"OSV HTTP {result.status}")
        data = result.read(8 * 1024 * 1024 + 1)
    if len(data) > 8 * 1024 * 1024:
        raise ValueError("OSV response exceeds size limit")
    return json.loads(data)


def scan(root, get=fetch):
    report = []
    for item in identities(root):
        try:
            advisories = query_one(item["query"], get)
            report.append({**item, "advisories": advisories})
        except (ValueError, RuntimeError, OSError) as exc:
            # Record per-query service failures without claiming a clean scan.
            report.append({**item, "error": str(exc)})
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args()
    try:
        report = scan(ROOT)
    except (KeyError, TypeError, ValueError, OSError, SyntaxError) as exc:
        report = [{"scope": "input", "name": "native pinned inputs", "query": {}, "error": str(exc)}]
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({
        "service": OSV, "queries": report,
        "coverageLimitations": [
            "Package/commit queries are limited to indexed advisories.",
            "A ziglang packaging query does not cover all embedded compiler/runtime source.",
            "No claim of complete native linked or header-level vulnerability coverage.",
        ],
    }, indent=2) + "\n")
    for item in report:
        print(item["scope"], item["name"], item["query"], item.get("error", item.get("advisories")))
    return int(any("error" in item or item["advisories"] for item in report))


if __name__ == "__main__":
    sys.exit(main())
