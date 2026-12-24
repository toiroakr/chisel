"""Observe header dependencies with the exact pinned Manyan compile flags.

The separate preprocessor pass is input evidence, not a proof of retained
header expressions, compiler-runtime transitive dependencies or license clearance.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

TARGET = "chisel_manyan_header_dependencies"
NOTICE = re.compile(r"copyright|licen[cs]e|permission to|redistribut|public domain|no warranty", re.I)


# Reviewed candidate-only observation, run 51426016161. These fingerprints
# include BOTH translation units' full path/size/SHA maps and exact extracted
# comment blocks, rather than counts or a union that hides per-unit changes.
REVIEWED_TRANSLATION_UNITS = {
    "x64": "f3d78c649b5803f1b39cd73bc1af6e52c579e9f866d9d15882310461b4daeb14",
    "arm64": "696ce72d2f19538c1993a3bc3fe96520639f4c7a53cb6ca566a14b2d7ed4ed50",
}


def check_reviewed_observation(arch, units):
    encoded = json.dumps(units, sort_keys=True, separators=(",", ":")).encode("utf-8")
    observed = hashlib.sha256(encoded).hexdigest()
    expected = REVIEWED_TRANSLATION_UNITS.get(arch)
    if observed != expected:
        raise RuntimeError(f"{arch}: header inventory changed: expected {expected}; observed {observed}")
    return observed


def dependency_paths(text):
    # Clang emits a Make dependency rule with escaped paths and continuation lines.
    line = re.sub(r"\\\r?\n", " ", text).strip()
    if "\n" in line or "\r" in line or not line.startswith(TARGET + ":"):
        raise RuntimeError("Expected one dependency rule for the explicit target")
    body = line[len(TARGET) + 1:]
    parts = []
    current = []
    i = 0
    while i < len(body):
        c = body[i]
        if c == "\\":
            i += 1
            if i == len(body):
                raise RuntimeError("Malformed escaped dependency path")
            current.append(body[i])
        elif c == "$":
            i += 1
            if i == len(body) or body[i] != "$":
                raise RuntimeError("Unexpected Make expansion")
            current.append("$")
        elif c.isspace():
            if current:
                parts.append("".join(current))
                current.clear()
        elif c in "#:":
            raise RuntimeError("Unexpected unescaped Make syntax")
        else:
            current.append(c)
        i += 1
    if current:
        parts.append("".join(current))
    if not parts:
        raise RuntimeError("Empty dependency rule")
    return parts


def inventory(text, work, root, sources, unit):
    work = work.resolve()
    root = root.resolve()
    toolchain = {}
    project = {}
    comments = {}
    for name in dependency_paths(text):
        path = (work / name).resolve(strict=True)
        if not path.is_file():
            raise RuntimeError(f"Dependency is not a regular file: {name}")
        if path.is_relative_to(root):
            key = path.relative_to(root).as_posix()
            result = toolchain
        elif path.is_relative_to(work):
            key = path.relative_to(work).as_posix()
            if key not in sources:
                raise RuntimeError(f"Unpinned project dependency: {key}")
            result = project
        else:
            raise RuntimeError(f"Dependency outside the pinned project and toolchain: {name}")
        data = path.read_bytes()
        pin = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
        if result is project and pin["sha256"] != sources[key]:
            raise RuntimeError(f"Project dependency hash changed: {key}")
        result[key] = pin
        if result is toolchain:
            for comment in re.findall(r"/\*.*?\*/|(?:^[ \t]*//[^\n]*(?:\n|$))+", data.decode("utf-8", errors="replace"), re.S | re.M):
                if NOTICE.search(comment):
                    comments.setdefault(comment.strip(), set()).add(key)
    if unit not in project or not toolchain:
        raise RuntimeError("Missing translation unit or toolchain dependencies")
    return {"project": project, "toolchain": toolchain,
            "noticeObservations": [{"paths": sorted(paths), "comment": c}
                                   for c, paths in sorted(comments.items())]}


def observe(compiler_flags, work, target, output_dir, sources, patched_hash):
    spec = importlib.util.find_spec("ziglang")
    if not spec or not spec.submodule_search_locations:
        raise RuntimeError("Missing pinned Zig wheel")
    root = Path(next(iter(spec.submodule_search_locations))) / "lib"
    arch = {"x86_64": "x64", "aarch64": "arm64"}[target["arch"]]
    destination = output_dir / arch
    destination.mkdir(parents=True, exist_ok=False)
    exe = work / f'manyan-{target["arch"]}.exe'
    source_pins = dict(sources, **{"manyan.c": patched_hash})
    result = {}
    for unit in ("manyan.c", "manyan-std.c"):
        with (destination / f"{unit}.d").open("wb") as stdout, (destination / f"{unit}.stderr").open("wb") as stderr:
            subprocess.run([*compiler_flags, "-M", "-MT", TARGET, unit], cwd=work,
                           stdout=stdout, stderr=stderr, check=True)
        result[unit] = inventory((destination / f"{unit}.d").read_text(encoding="utf-8"),
                                 work, root, source_pins, unit)
    binary_hash = hashlib.sha256(exe.read_bytes()).hexdigest()
    if binary_hash != target["sha256"]:
        raise RuntimeError("Header observation does not match the pinned executable")
    evidence = {"arch": arch, "sourceCommit": os.environ.get("GITHUB_SHA"), "binarySha256": binary_hash,
                "compileFlags": compiler_flags[4:],
                "zigVersion": subprocess.check_output([compiler_flags[0], "-m", "ziglang", "version"], text=True).strip(),
                "scope": "separate preprocessor observation with original compile flags; not complete retention or attribution",
                "translationUnits": result}
    (destination / "observed-headers.json").write_text(json.dumps(evidence, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    fingerprint = check_reviewed_observation(arch, result)
    print(f"{arch}: reviewed translation-unit inventory {fingerprint}")
    print(f'{arch}: observed {len(set().union(*(set(x["toolchain"]) for x in result.values())))} toolchain header paths')


# Historical immutable release subjects. These are deliberately not inferred
# from the observation being checked.
REVIEWED_SUBJECTS = {
    "x64": "6886ad7067e68249eb80eafc53c2e907fa679c1ab80105264f68c26ed3a170ee",
    "arm64": "1352fc909db8f6ea8b033b6abd3c06dd73136200603d6d4d0e1b0c49cd5ad5e1",
}


def render_observed_notices(observations):
    """Produce a stable audit index of exact matched blocks, not a license bundle."""
    if set(observations) != set(REVIEWED_SUBJECTS):
        raise RuntimeError("Both reviewed architectures must be present")
    comments = {}
    commits = set()
    for arch, evidence in sorted(observations.items()):
        target = {"x64": "x86_64-windows-gnu", "arm64": "aarch64-windows-gnu"}[arch]
        expected_flags = ["-D__USE_MINGW_SETJMP_NON_SEH", "-target", target,
                          "-O2", "-std=c11", "-static", "-g0"]
        if (evidence["arch"] != arch or evidence["zigVersion"] != "0.17.1"
                or evidence["binarySha256"] != REVIEWED_SUBJECTS[arch]
                or evidence["compileFlags"] != expected_flags):
            raise RuntimeError(f"{arch}: unexpected header evidence subject or Zig version")
        commit = evidence["sourceCommit"]
        if not isinstance(commit, str) or not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise RuntimeError(f"{arch}: missing exact observation commit")
        commits.add(commit)
        units = evidence["translationUnits"]
        check_reviewed_observation(arch, units)
        for unit, data in sorted(units.items()):
            for item in data["noticeObservations"]:
                for path in item["paths"]:
                    if path not in data["toolchain"]:
                        raise RuntimeError(f"{arch}: notice path missing from inventory")
                    comments.setdefault(item["comment"], set()).add((arch, unit, path))
    if len(commits) != 1:
        raise RuntimeError("Mixed observation commits")
    lines = [
        "Windows Manyan / Zig 0.17.1: observed header comment blocks",
        "",
        "Candidate audit evidence, not a distribution notice bundle or legal conclusion.",
        "Extracted by a separate preprocessor dependency pass using original compile flags.",
        "Keyword-selected full comment blocks are deduplicated by exact text; paths are",
        "relative to the pinned Zig wheel lib directory. No retention or completeness claim.",
        "Do not use this index to replace the original files, licenses, or release assets.",
        "",
    ]
    for arch in sorted(REVIEWED_SUBJECTS):
        lines.append(f"{arch} executable SHA-256: {REVIEWED_SUBJECTS[arch]}")
        lines.append(f"{arch} translation-unit fingerprint: {REVIEWED_TRANSLATION_UNITS[arch]}")
    lines.extend(["", f"Distinct observed comment blocks: {len(comments)}", ""])
    for comment, locations in sorted(comments.items()):
        lines.append("=" * 72)
        # Group unit/arch labels per path to retain complete provenance compactly.
        paths = {}
        for arch, unit, path in sorted(locations):
            paths.setdefault(path, []).append(f"{arch}/{unit}")
        for path, labels in sorted(paths.items()):
            lines.append(f"{path} [{', '.join(labels)}]")
        lines.extend(["", comment, ""])
    return ("\n".join(lines) + "\n").encode("utf-8")


def verify_observed_notices(evidence_dir, notice_file, expected_commit=None):
    observations = {
        arch: json.loads((evidence_dir / arch / "observed-headers.json").read_bytes())
        for arch in REVIEWED_SUBJECTS
    }
    if expected_commit is not None and any(x["sourceCommit"] != expected_commit for x in observations.values()):
        raise RuntimeError("Observation does not match the expected workflow commit")
    if notice_file.read_bytes() != render_observed_notices(observations):
        raise RuntimeError("Checked-in observed header comment index differs from reviewed evidence")


def header_supplement(root):
    """Preserve exact observed header blocks and shared license texts for review."""
    def pinned(path, expected):
        data = (root / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise RuntimeError(f"Changed Manyan supplement input: {path}")
        return data

    index = pinned("docs/audit/windows-manyan-observed-header-comments.txt",
                   "78488d88f3850b721e7d26fdc4614f2c9caa56c3f31e94f08c765eb025c27cc4")
    mingw = pinned("licenses/mingw-w64.txt",
                   "99a69660981156c21336fdb5661f89341b013c94e4bf9e1c7467b4745718397f")
    referenced = pinned("docs/audit/mingw-w64-referenced-notices.txt",
                        "69cfd07af026df28d20298a85da2ec0349aed469bb017e9af91f76e75a976a01")
    llvm = pinned("licenses/zig-libcxx.txt",
                  "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b")
    # Reuse only the standard license and exceptions text. The libc++ source
    # notices below that boundary refer to a different toolchain component.
    llvm_terms, boundary, _ = llvm.partition(b"=" * 78 + b"\nSoftware from third parties")
    if not boundary or b"LLVM Exceptions to the Apache 2.0 License" not in llvm_terms:
        raise RuntimeError("Missing LLVM license or exceptions")
    return (b"Supplemental header notices for Windows Manyan 0.33.2 (Zig 0.17.1)\n"
            b"Candidate for review. Header observation does not establish retention.\n"
            b"Keep the accompanying solver, toolchain and runtime notices.\n\n"
            b"MinGW-w64 COPYING\n\n" + mingw + b"\n" + referenced + b"\n" + llvm_terms + index)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Verify the reviewed Manyan header comment index")
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--notice-file", type=Path, required=True)
    parser.add_argument("--expected-commit", required=True)
    parser.add_argument("--supplement", type=Path, required=True)
    args = parser.parse_args()
    verify_observed_notices(args.evidence_dir, args.notice_file, args.expected_commit)
    with args.supplement.open("xb") as output:
        output.write(header_supplement(Path(__file__).resolve().parents[1]))
