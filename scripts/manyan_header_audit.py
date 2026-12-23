"""Observe header dependencies with the exact pinned Manyan compile flags.

The separate preprocessor pass is input evidence, not a proof of retained
header expressions, compiler-runtime transitive dependencies or license clearance.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

TARGET = "chisel_manyan_header_dependencies"
NOTICE = re.compile(r"copyright|licen[cs]e|permission to|redistribut|public domain|no warranty", re.I)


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
    print(f'{arch}: observed {len(set().union(*(set(x["toolchain"]) for x in result.values())))} toolchain header paths')
