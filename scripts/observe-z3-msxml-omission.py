"""Read-only, disposable-toolchain MSXML omission counterfactual.

Compare a clean whole build (including runtime/CRT archives) to the exact
reviewed executable. Never publish, alter the pinned production builder, or
interpret matching bytes as a legal conclusion.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

from z3_link_audit import MSXML_HEADER, MSXML_HEADER_SHA256, msxml_patterns, write_json

REPLACEMENT = b"/* Candidate-only experiment: omit the generated MSXML declarations. */\n"
SCOPE = ("A separate clean cross-build with one changed header; not a production build, "
         "not a complete source attribution or legal clearance.")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_inventory(root):
    result = {}
    for path in sorted(root.rglob("*")):
        if path.is_symlink():
            raise RuntimeError(f"Unexpected symlink in disposable Zig library: {path}")
        if path.is_file():
            result[path.relative_to(root).as_posix()] = sha(path.read_bytes())
    return result


def check_changed(before, after):
    expected = dict(before)
    if expected.get(MSXML_HEADER) != MSXML_HEADER_SHA256:
        raise RuntimeError("Wrong reviewed header in disposable library")
    expected[MSXML_HEADER] = sha(REPLACEMENT)
    if after != expected:
        raise RuntimeError("Unexpected library changes beyond the reviewed omission")


def manifest_observation(caches, required):
    """Record what this variant actually observed, rather than assuming coverage."""
    count = 0
    coobserved = set()
    sizes = set()
    manifest_paths = []
    for label, cache in caches.items():
        for path in sorted(cache.glob("**/h/*.txt")):
            fields = [line.split(maxsplit=5) for line in path.read_text(errors="replace").splitlines()]
            records = [(int(f[0]), f[5]) for f in fields if len(f) == 6 and f[0].isdigit()]
            inputs = {name for _, name in records}
            header_sizes = {size for size, name in records
                            if name.replace("\\", "/").lower().endswith("/msxml.h")
                            or name.lower() == "msxml.h"}
            if header_sizes:
                count += 1
                sizes.update(header_sizes)
                coobserved.update(inputs & required)
                manifest_paths.append(f"{label}/{path.relative_to(cache)}")
    return {"manifestsWithMsxml": count, "msxmlRecordedSizes": sorted(sizes),
            "reviewedSourcePathsCoobserved": sorted(coobserved),
            "reviewedSourcePathsNotCoobserved": sorted(required - coobserved),
            "manifestPaths": manifest_paths}


def classify(exit_code, candidate, build_result, pinned, log):
    if exit_code == 0:
        if not candidate.is_file() or not build_result.is_file():
            raise RuntimeError("Successful builder did not leave both executable copies")
        observed = (candidate.stat().st_size, sha(candidate.read_bytes()))
        if observed != pinned or (build_result.stat().st_size, sha(build_result.read_bytes())) != pinned:
            raise RuntimeError("Successful builder result disagrees with exact pin")
        return {"outcome": "exact-byte-match", "bytes": observed[0], "sha256": observed[1]}
    if build_result.is_file():
        size, digest = build_result.stat().st_size, sha(build_result.read_bytes())
        # The unchanged builder checks PE structure/imports before the hash gate.
        # Only that exact message indicates a completed but different PE.
        if (size, digest) != pinned and re.search(
                rf"binary differs from the independently verified build: {size} bytes SHA-256 {digest}",
                log):
            return {"outcome": "different-verified-PE", "bytes": size, "sha256": digest}
    return {"outcome": "build-or-verification-failed", "scope": "see actual raw build log, no executable result established"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", choices=["x64", "arm64"], required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    work, out = args.work_dir.resolve(), args.out_dir.resolve()
    # Only a dedicated disposable venv, never the normal pinned production
    # toolchain. The workflow creates it separately for each architecture.
    if (sys.prefix == sys.base_prefix or os.environ.get("CHISEL_Z3_MSXML_EXPERIMENT") != "disposable-candidate-only"
            or not Path(sys.prefix).resolve().is_relative_to(work)):
        raise RuntimeError("Require explicit disposable venv inside the experiment work directory")
    out.mkdir(parents=True, exist_ok=False)
    spec = importlib.util.find_spec("ziglang")
    if not spec or not spec.submodule_search_locations:
        raise RuntimeError("Missing hash-installed pinned wheel")
    root = (Path(next(iter(spec.submodule_search_locations))) / "lib").resolve()
    if not root.is_relative_to(Path(sys.prefix).resolve()):
        raise RuntimeError("Zig library not in disposable venv")
    if subprocess.check_output([sys.executable, "-m", "ziglang", "version"], text=True).strip() != "0.15.2":
        raise RuntimeError("Expected Zig 0.15.2")
    header = root / MSXML_HEADER
    original = header.read_bytes()
    msxml_patterns(original)
    before = file_inventory(root)

    caches = {"ZIG_GLOBAL_CACHE_DIR": work / "global-cache", "ZIG_LOCAL_CACHE_DIR": work / "local-cache"}
    for name, path in caches.items():
        path.mkdir(exist_ok=False)
        os.environ[name] = str(path)
    build_work = work / "clean-build"
    build_work.mkdir(exist_ok=False)
    candidate_dir = work / "candidate"
    builder_path = Path(__file__).with_name("build-z3-windows.py")
    builder_spec = importlib.util.spec_from_file_location("pinned_builder", builder_path)
    builder = importlib.util.module_from_spec(builder_spec)
    builder_spec.loader.exec_module(builder)
    build_directory = build_work / args.arch / "build"
    candidate = candidate_dir / f"z3-5.5.0-windows-{args.arch}.exe"
    pins = json.loads(Path(__file__).with_name("z3-link-audit-pins.json").read_text())
    mapped = set(pins["architectures"][args.arch]["mappedArchiveSources"].values())
    required = mapped | set(pins["runtimeSourceCandidates"])
    try:
        header.write_bytes(REPLACEMENT)
        check_changed(before, file_inventory(root))
        with (out / "build.log").open("wb") as stream:
            result = subprocess.run([sys.executable, str(builder_path), "--arch", args.arch,
                                     "--work-dir", str(build_work), "--out-dir", str(candidate_dir)],
                                    stdout=stream, stderr=subprocess.STDOUT, check=False)
        check_changed(before, file_inventory(root))
        # Retain raw manifest records, but never the resulting executable.
        with tarfile.open(out / "variant-cache-manifests.tar.gz", "w:gz") as archive:
            for label, cache in caches.items():
                for path in sorted(cache.glob("**/h/*.txt")):
                    if path.is_file() and not path.is_symlink():
                        archive.add(path, arcname=f"{label}/{path.relative_to(cache)}")
        if (build_directory / "build.ninja").is_file():
            _, ninja = builder.build_tools()
            with (out / "variant-ninja-deps.txt").open("wb") as stream:
                subprocess.run([ninja, "-t", "deps"], cwd=build_directory,
                               stdout=stream, stderr=subprocess.STDOUT, check=True)
        report = classify(result.returncode, candidate, build_directory / "z3.exe",
                          builder.PINNED[args.arch], (out / "build.log").read_text(errors="replace"))
        report.update({"arch": args.arch, "sourceCommit": os.environ.get("GITHUB_SHA"),
                       "originalHeaderSha256": MSXML_HEADER_SHA256, "replacementHeaderSha256": sha(REPLACEMENT),
                       "replacementHeaderBytes": len(REPLACEMENT), "builderExitCode": result.returncode,
                       "unchangedLibraryFileCount": len(before)-1,
                       "pinnedBinaryBytes": builder.PINNED[args.arch][0],
                       "pinnedBinarySha256": builder.PINNED[args.arch][1],
                       "scope": SCOPE, "cacheObservation": manifest_observation(caches, required)})
        write_json(out / "observation.json", report)
        print(json.dumps(report, indent=2))
        if any(size != len(REPLACEMENT) for size in report["cacheObservation"]["msxmlRecordedSizes"]):
            raise RuntimeError("Unexpected original or alternate MSXML header cache evidence")
        if report["outcome"] == "exact-byte-match" and not report["cacheObservation"]["manifestsWithMsxml"]:
            raise RuntimeError("Exact output but no cache evidence of replaced header")
        if report["outcome"] == "build-or-verification-failed":
            raise RuntimeError("Variant did not establish a completed PE result; inspect raw diagnostic")
    finally:
        # No variant toolchain bytes or executable are passed to publication.
        header.write_bytes(original)
        if file_inventory(root) != before:
            raise RuntimeError("Disposable toolchain restoration mismatch")


if __name__ == "__main__":
    main()
