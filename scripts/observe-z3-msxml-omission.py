"""Read-only, disposable-toolchain MSXML and stdarg counterfactuals.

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
STDARG_HEADER = "libc/include/any-windows-any/stdarg.h"
STDARG_HEADER_SHA256 = "a8d9a1579cba5e022684e5b01b6a210a3939a6513f3a5edb7590bd3fb5b18f4b"
LLVM_STDARG_HEADER = "include/stdarg.h"
LLVM_STDARG_SHA256 = "ce6e43d79dc89b50208ecf259b1ffd519f5a78cd3a2c7fcaac6386f376b89fef"
SCOPE = ("A separate clean cross-build with isolated reviewed header changes; not a production build, "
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


def variants(variant):
    return ("msxml", "stdarg-llvm") if variant == "combined" else (variant,)


def check_inventory(before, after, changes):
    expected = dict(before)
    for header_path, original_sha, replacement in changes.values():
        if expected.get(header_path) != original_sha:
            raise RuntimeError("Wrong reviewed header in disposable library")
        expected[header_path] = sha(replacement)
    if after != expected:
        raise RuntimeError("Unexpected library changes beyond the reviewed headers")


def reviewed_variant(root, variant):
    if variant == "msxml":
        msxml_patterns((root / MSXML_HEADER).read_bytes())
        return MSXML_HEADER, MSXML_HEADER_SHA256, REPLACEMENT
    if variant != "stdarg-llvm":
        raise RuntimeError("Unknown reviewed header variant")
    original = (root / STDARG_HEADER).read_bytes()
    replacement = (root / LLVM_STDARG_HEADER).read_bytes()
    if (len(original), sha(original)) != (4456, STDARG_HEADER_SHA256):
        raise RuntimeError("Wrong reviewed Windows stdarg header")
    if (len(replacement), sha(replacement)) != (2497, LLVM_STDARG_SHA256):
        raise RuntimeError("Wrong reviewed LLVM stdarg replacement")
    return STDARG_HEADER, STDARG_HEADER_SHA256, replacement


def manifest_observation(caches, required, header_path=MSXML_HEADER, *, exact_path=False):
    """Record what this variant actually observed, rather than assuming coverage."""
    count = 0
    coobserved = set()
    sizes = set()
    manifest_paths = []
    header_records = set()
    record_count = 0
    unexpected_paths = set()
    is_msxml = header_path == MSXML_HEADER
    count_key = "manifestsWithMsxml" if is_msxml else "manifestsWithWindowsStdarg"
    size_key = "msxmlRecordedSizes" if is_msxml else "windowsStdargRecordedSizes"
    def matches(name):
        normalized = name.replace("\\", "/").lower()
        reviewed = normalized == header_path or normalized.endswith("/" + header_path)
        if is_msxml and (normalized.endswith("/msxml.h") or normalized == "msxml.h"):
            if exact_path and not reviewed:
                unexpected_paths.add(normalized)
            return True
        return reviewed
    for label, cache in caches.items():
        for path in sorted(cache.glob("**/h/*.txt")):
            fields = [line.split(maxsplit=5) for line in path.read_text(errors="replace").splitlines()]
            records = [(int(f[0]), f[5]) for f in fields if len(f) == 6 and f[0].isdigit()]
            inputs = {name for _, name in records}
            matching = [(size, name) for size, name in records if matches(name)]
            header_records.update(matching)
            record_count += len(matching)
            header_sizes = {size for size, _ in matching}
            if header_sizes:
                count += 1
                sizes.update(header_sizes)
                coobserved.update(inputs & required)
                manifest_paths.append(f"{label}/{path.relative_to(cache)}")
    return {count_key: count, size_key: sorted(sizes),
            **({"recordCount": record_count} if exact_path else {}),
            "reviewedSourcePathsCoobserved": sorted(coobserved),
            "reviewedSourcePathsNotCoobserved": sorted(required - coobserved),
            "manifestPaths": manifest_paths,
            "headerRecords": [{"path": name, "bytes": size} for size, name in sorted(header_records)],
            "unexpectedHeaderPaths": sorted(unexpected_paths)}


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


def check_variant_evidence(report, variant, replacement_size):
    size_key = "msxmlRecordedSizes" if variant == "msxml" else "windowsStdargRecordedSizes"
    count_key = "manifestsWithMsxml" if variant == "msxml" else "manifestsWithWindowsStdarg"
    observation = report["cacheObservation"]
    if observation.get("unexpectedHeaderPaths"):
        raise RuntimeError("Unexpected MSXML header path in joint experiment")
    if any(size != replacement_size for size in observation[size_key]):
        raise RuntimeError("Unexpected original or alternate replaced-header cache evidence")
    if report["outcome"] in ("exact-byte-match", "different-verified-PE") and (
            not observation[count_key] or observation[size_key] != [replacement_size]):
        raise RuntimeError("Completed output but no cache evidence of replaced header")
    if report["outcome"] == "build-or-verification-failed":
        raise RuntimeError("Variant did not establish a completed PE result; inspect raw diagnostic")


def validate_observations(outcome, changes, caches, required, observed=None):
    if observed is None:
        observed = {}
    combined = len(changes) > 1
    # Collect both headers before enforcing either gate, so failed builds
    # retain the actual path and size evidence for diagnosis.
    for name, (path, _, _) in changes.items():
        observed[name] = manifest_observation(caches, required, path, exact_path=combined)
    if combined and outcome != "exact-byte-match":
        raise RuntimeError("Joint substitution did not reproduce the exact pinned executable")
    for name, (_, _, replacement) in changes.items():
        check_variant_evidence({"outcome": outcome, "cacheObservation": observed[name]}, name, len(replacement))
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--variant", choices=["msxml", "stdarg-llvm", "combined"], default="msxml")
    parser.add_argument("--arch", choices=["x64", "arm64"], required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    work, out = args.work_dir.resolve(), args.out_dir.resolve()
    # Only a dedicated disposable venv, never the normal pinned production
    # toolchain. The workflow creates it separately for each architecture.
    guard = {"msxml": "CHISEL_Z3_MSXML_EXPERIMENT", "stdarg-llvm": "CHISEL_Z3_STDARG_EXPERIMENT",
             "combined": "CHISEL_Z3_COMBINED_EXPERIMENT"}[args.variant]
    if (sys.prefix == sys.base_prefix or os.environ.get(guard) != "disposable-candidate-only"
            or os.environ.get("GITHUB_EVENT_NAME") == "push"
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
    before = file_inventory(root)
    changes = {name: reviewed_variant(root, name) for name in variants(args.variant)}
    originals = {path: (root / path).read_bytes() for path, _, _ in changes.values()}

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
        for path, _, replacement in changes.values():
            (root / path).write_bytes(replacement)
        check_inventory(before, file_inventory(root), changes)
        with (out / "build.log").open("wb") as stream:
            result = subprocess.run([sys.executable, str(builder_path), "--arch", args.arch,
                                     "--work-dir", str(build_work), "--out-dir", str(candidate_dir)],
                                    stdout=stream, stderr=subprocess.STDOUT, check=False)
        check_inventory(before, file_inventory(root), changes)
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
                       "variant": args.variant, "builderExitCode": result.returncode,
                       "sourceRef": os.environ.get("GITHUB_REF"), "event": os.environ.get("GITHUB_EVENT_NAME"),
                       "runId": os.environ.get("GITHUB_RUN_ID"), "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
                       "unchangedLibraryFileCount": len(before)-len(changes),
                       "pinnedBinaryBytes": builder.PINNED[args.arch][0],
                       "pinnedBinarySha256": builder.PINNED[args.arch][1], "scope": SCOPE})
        headers = {name: {"headerPath": path, "originalHeaderSha256": original_sha,
                          "originalHeaderBytes": len(originals[path]), "replacementHeaderSha256": sha(replacement),
                          "replacementHeaderBytes": len(replacement)}
                   for name, (path, original_sha, replacement) in changes.items()}
        observations = {}
        try:
            validate_observations(report["outcome"], changes, caches, required, observations)
        except RuntimeError as error:
            for name, observation in observations.items():
                headers[name]["cacheObservation"] = observation
            report.update({"validationError": str(error), "headers": headers})
            write_json(out / "observation.json", report)
            raise
        for name, observation in observations.items():
            headers[name]["cacheObservation"] = observation
        # Preserve the single-header reports consumed by the earlier audit.
        report.update({"headers": headers} if args.variant == "combined" else headers[args.variant])
        write_json(out / "observation.json", report)
        if args.variant == "combined":
            from z3_combined_audit import audit_candidate
            commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
            audit_candidate(args.arch, root, candidate, out, report, commit, build_work)
            check_inventory(before, file_inventory(root), changes)
        print(json.dumps(report, indent=2))
    finally:
        for path, original in originals.items():
            (root / path).write_bytes(original)
        if file_inventory(root) != before:
            raise RuntimeError("Disposable toolchain restoration mismatch")


if __name__ == "__main__":
    main()
