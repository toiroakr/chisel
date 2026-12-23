"""Audit-only linker replay for the exact Zig 0.15.2 Windows Z3 candidates.

Reports observed link inputs, selected archive members, toolchain header hashes
and notice blocks. These do not establish complete source attribution or authorize
publication. The original and replay executable must both match the production pin.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tarfile

MEMBER = re.compile(r"^lld-link: Loaded ([^()]+)\(([^()]+)\) for (.+)$")
NOTICE = re.compile(r"copyright|licen[cs]e|permission to|redistribut|public domain|no warranty", re.I)
# Historical exact Zig 0.15.2 audit run 51248454566, both architecture logs.
EXPECTED_SOURCE_OBJECTS_SHA256 = "91439b592b0c3b96e2170216360fab8f34bd07ecd8d9fe9c30611aebb25610d6"
EXPECTED_LIBRARIES = {
    "advapi32.lib",
    "api-ms-win-crt-conio-l1-1-0.lib",
    "api-ms-win-crt-convert-l1-1-0.lib",
    "api-ms-win-crt-environment-l1-1-0.lib",
    "api-ms-win-crt-filesystem-l1-1-0.lib",
    "api-ms-win-crt-heap-l1-1-0.lib",
    "api-ms-win-crt-locale-l1-1-0.lib",
    "api-ms-win-crt-math-l1-1-0.lib",
    "api-ms-win-crt-multibyte-l1-1-0.lib",
    "api-ms-win-crt-private-l1-1-0.lib",
    "api-ms-win-crt-process-l1-1-0.lib",
    "api-ms-win-crt-runtime-l1-1-0.lib",
    "api-ms-win-crt-stdio-l1-1-0.lib",
    "api-ms-win-crt-string-l1-1-0.lib",
    "api-ms-win-crt-time-l1-1-0.lib",
    "api-ms-win-crt-utility-l1-1-0.lib",
    "c++.lib",
    "c++abi.lib",
    "comdlg32.lib",
    "compiler_rt.lib",
    "dbghelp.lib",
    "gdi32.lib",
    "kernel32.lib",
    "libmingw32.lib",
    "ntdll.lib",
    "ole32.lib",
    "oleaut32.lib",
    "shell32.lib",
    "unwind.lib",
    "user32.lib",
    "winspool.lib",
    "zigc.lib",
}
MACHINES = {"x64": "X64", "arm64": "ARM64"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def link_arguments(log, arch, map_path):
    lines = [line for line in log.splitlines() if line.startswith("lld-link ")]
    if len(lines) != 1:
        raise RuntimeError("Expected one verbose lld-link invocation")
    args = shlex.split(lines[0])[1:]
    if ([a for a in args if a.upper().startswith("-OUT:")] != ["-OUT:z3.exe"] or
            [a for a in args if a.upper().startswith("-IMPLIB:")] != ["-IMPLIB:libz3.dll.a"] or
            [a for a in args if a.upper().startswith("-MACHINE:")] != ["-MACHINE:" + MACHINES[arch]]):
        raise RuntimeError("Unexpected linker outputs or architecture")
    if any(a.lower().startswith(("/map", "-map", "/verbose", "-verbose", "@")) for a in args):
        raise RuntimeError("Unexpected linker diagnostics or response-file input")
    objects = [a for a in args if a.lower().endswith(".obj") and not a.startswith("-")]
    crt = [a for a in objects if Path(a).name == "crt2.obj"]
    sources = [a for a in objects if a.startswith("src/") and a.endswith(".cpp.obj")]
    source_fingerprint = hashlib.sha256(json.dumps(sorted(sources), separators=(",", ":")).encode()).hexdigest()
    if (len(objects) != 905 or len(set(objects)) != 905 or len(crt) != 1 or len(sources) != 904 or
            source_fingerprint != EXPECTED_SOURCE_OBJECTS_SHA256):
        raise RuntimeError("Direct object inventory differs from the pinned historical build")
    libs = [a for a in args if a.lower().endswith(".lib") and not a.startswith("-")]
    if len(libs) != 32 or {Path(a).name for a in libs} != EXPECTED_LIBRARIES:
        raise RuntimeError("Archive inventory differs from the pinned historical build")
    replay = ["/verbose", "/map:" + str(map_path), *[
        "-OUT:audit-relink.exe" if a == "-OUT:z3.exe" else
        "-IMPLIB:audit-relink.lib" if a == "-IMPLIB:libz3.dll.a" else a
        for a in args]]
    return replay, objects, libs


def archive_members(trace):
    records = []
    keys = set()
    for line in trace.splitlines():
        if not line.startswith("lld-link: Loaded "):
            continue
        match = MEMBER.fullmatch(line)
        if not match:
            raise RuntimeError(f"Unknown loaded-member record: {line}")
        archive, member, trigger = match.groups()
        kind = "import" if member.lower().endswith(".dll") else "object"
        if kind == "object" and not member.lower().endswith((".obj", ".o")):
            raise RuntimeError(f"Unknown archive member kind: {member}")
        key = (archive, member)
        if key in keys:
            raise RuntimeError(f"Ambiguous duplicate archive member: {key}")
        keys.add(key)
        records.append({"archive": archive, "member": member, "trigger": trigger, "kind": kind})
    if not any(r["kind"] == "object" for r in records):
        raise RuntimeError("No selected implementation archive members observed")
    return sorted(records, key=lambda r: (r["archive"], r["member"]))


def header_inventory(deps, root):
    marker = str(root) + "/"
    files = set()
    with deps.open(encoding="utf-8") as stream:
        for line in stream:
            if marker in line:
                relative = line.strip().split(marker, 1)[1]
                path = root / relative
                if not path.is_file() or not path.resolve().is_relative_to(root.resolve()):
                    raise RuntimeError(f"Missing or out-of-root dependency: {relative}")
                files.add(relative)
    if not files:
        raise RuntimeError("No toolchain header inputs")
    result = {}
    blocks = {}
    for name in sorted(files):
        data = (root / name).read_bytes()
        result[name] = {"sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}
        # Collect complete, conservatively matched source comments. This does not
        # prove which header expressions or comments survive in binary code.
        comments = re.findall(r"/\*.*?\*/|(?:^[ \t]*//[^\n]*(?:\n|$))+", data.decode("utf-8", errors="replace"), re.S | re.M)
        for comment in comments:
            if NOTICE.search(comment):
                blocks.setdefault(comment.strip(), set()).add(name)
    return result, [{"paths": sorted(paths), "comment": comment}
                    for comment, paths in sorted(blocks.items())]


def canonical_sha256(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def verify_observed_inputs(arch, members, headers, root, manifests, pins):
    expected = pins["architectures"][arch]
    if (len(members) != expected["selectedMemberCount"] or
            canonical_sha256(members) != expected["selectedMembersSha256"]):
        raise RuntimeError("Selected member records differ from the audited baseline")
    if (len(headers) != expected["headerCount"] or
            canonical_sha256(headers) != expected["headersSha256"]):
        raise RuntimeError("Observed header inventory differs from the audited baseline")
    mapped = expected["mappedArchiveSources"]
    implementation = {r["archive"] + "/" + r["member"] for r in members
                      if r["kind"] == "object" and r["archive"] != "compiler_rt.lib"}
    if set(mapped) != implementation:
        raise RuntimeError("Selected implementation member/source mapping differs")
    all_mapped = {path for architecture in pins["architectures"].values()
                  for path in architecture["mappedArchiveSources"].values()}
    runtime = pins["runtimeSourceCandidates"]
    if len(runtime) != len(set(runtime)) or set(pins["sources"]) != all_mapped | set(runtime):
        raise RuntimeError("Incomplete or inconsistent source inventory")
    required = set(mapped.values()) | set(runtime)
    observed = {}
    compiler_paths = {}
    zero_tests = pins["zeroSizeCompilerRtTestPlaceholders"]
    expected_compiler_paths = {p: {pins["sources"][p]["bytes"]}
                               for p in runtime if p == "compiler_rt.zig" or p.startswith("compiler_rt/")}
    if (len(zero_tests) != len(set(zero_tests)) or
            any(not p.startswith("compiler_rt/") or not p.endswith("_test.zig") or p in expected_compiler_paths
                for p in zero_tests)):
        raise RuntimeError("Invalid zero-size runtime test placeholders")
    expected_compiler_paths.update({p: {0} for p in zero_tests})
    # Manifests describe observed compiler inputs, not a complete retained-code
    # or attribution inventory. Require the reviewed paths and their lengths.
    with tarfile.open(manifests, "r:gz") as archive:
        for entry in archive:
            if not entry.isfile():
                continue
            with archive.extractfile(entry) as stream:
                for line in stream:
                    fields = line.decode("utf-8", errors="replace").strip().split(maxsplit=5)
                    if len(fields) != 6 or not fields[0].isdigit():
                        continue
                    name, size = fields[5], int(fields[0])
                    if name in required:
                        observed.setdefault(name, set()).add(size)
                    if name == "compiler_rt.zig" or name.startswith("compiler_rt/"):
                        compiler_paths.setdefault(name, set()).add(size)
    if compiler_paths != expected_compiler_paths:
        raise RuntimeError("Compiler runtime cache inventory differs from reviewed inputs")
    if set(observed) != required:
        raise RuntimeError(f"Reviewed source absent from cache inputs: {sorted(required - set(observed))}")
    verified = {}
    for name in sorted(required):
        path = root / name
        pin = pins["sources"][name]
        if (not path.is_file() or not path.resolve().is_relative_to(root.resolve()) or
                observed[name] != {pin["bytes"]} or path.stat().st_size != pin["bytes"] or
                digest(path) != pin["sha256"]):
            raise RuntimeError(f"Reviewed source differs from pinned bytes: {name}")
        verified[name] = pin
    return verified


def capture(command, cwd, output):
    with output.open("wb") as stream:
        subprocess.run(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", choices=MACHINES, required=True)
    parser.add_argument("--work-dir", required=True, type=Path)
    parser.add_argument("--out-dir", required=True, type=Path)
    args = parser.parse_args()
    work = args.work_dir.resolve()
    out = args.out_dir.resolve()
    out.mkdir(parents=True, exist_ok=False)
    builder_path = Path(__file__).with_name("build-z3-windows.py")
    spec = importlib.util.spec_from_file_location("pinned_z3_builder", builder_path)
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    toolspec = importlib.util.find_spec("ziglang")
    if not toolspec or not toolspec.submodule_search_locations:
        raise RuntimeError("Missing pinned Zig wheel")
    root = Path(next(iter(toolspec.submodule_search_locations))) / "lib"
    cmake, ninja = builder.build_tools()
    if subprocess.check_output([sys.executable, "-m", "ziglang", "version"], text=True).strip() != "0.15.2":
        raise RuntimeError("Expected Zig 0.15.2")
    candidate = work / "candidate"
    capture([sys.executable, str(builder_path), "--arch", args.arch, "--work-dir", str(work),
             "--out-dir", str(candidate)], None, out / "build.log")
    build = work / args.arch / "build"
    original = candidate / f"z3-5.5.0-windows-{args.arch}.exe"
    builder.verify(original, args.arch)
    capture([ninja, "-t", "deps"], build, out / "ninja-deps.txt")
    capture([ninja, "-t", "commands", "shell"], build, out / "ninja-commands.txt")
    capture([sys.executable, "-m", "ziglang", "env"], build, out / "zig-env.txt")
    capture([sys.executable, "-m", "pip", "freeze"], build, out / "toolchain.txt")
    wrapper = work / args.arch / "cxx"
    wrapper_data = wrapper.read_text()
    if not wrapper_data.endswith(' "$@"\n'):
        raise RuntimeError("Unexpected pinned C++ wrapper")
    wrapper.write_text(wrapper_data[:-6] + ' -v "$@"\n')
    (build / "z3.exe").unlink()
    capture([cmake, "--build", str(build), "--target", "shell", "--parallel", "4", "--verbose"],
            build, out / "driver.log")
    builder.verify(build / "z3.exe", args.arch)
    if digest(build / "z3.exe") != digest(original):
        raise RuntimeError("Verbose driver relink differs from the original")
    replay, objects, libs = link_arguments((out / "driver.log").read_text(), args.arch, out / "link.map")
    capture([sys.executable, "-m", "ziglang", "lld-link", *replay], build, out / "link.trace")
    builder.verify(build / "audit-relink.exe", args.arch)
    if digest(build / "audit-relink.exe") != digest(original) or not (out / "link.map").stat().st_size:
        raise RuntimeError("Audited relink differs or lacks map")
    members = archive_members((out / "link.trace").read_text())
    headers, notices = header_inventory(out / "ninja-deps.txt", root)
    write_json(out / "headers.json", headers)
    write_json(out / "header-notice-observations.json", notices)
    # Compiler cache manifests are evidence of inputs, not proof of retention.
    with tarfile.open(out / "zig-cache-manifests.tar.gz", "w:gz") as archive:
        for var in ("ZIG_GLOBAL_CACHE_DIR", "ZIG_LOCAL_CACHE_DIR"):
            cache = Path(os.environ[var]).resolve()
            for path in sorted(cache.glob("**/h/*.txt")):
                if path.is_file() and not path.is_symlink():
                    archive.add(path, arcname=f"{var}/{path.relative_to(cache)}")
    write_json(out / "observed-link.json", {
        "sourceCommit": os.environ.get("GITHUB_SHA"),
        "arch": args.arch, "zigVersion": "0.15.2", "binarySha256": digest(original),
        "mapSha256": digest(out / "link.map"), "traceSha256": digest(out / "link.trace"),
        "directObjects": [{"path": p, "sha256": digest(build / p)} for p in objects],
        "archiveInputs": [{"path": p, "sha256": digest(build / p)} for p in libs],
        "selectedMembers": members, "headerCount": len(headers),
        "scope": "observed inputs and archive selection; not complete attribution or permission to publish"})
    pins = json.loads(Path(__file__).with_name("z3-link-audit-pins.json").read_text())
    verified = verify_observed_inputs(args.arch, members, headers, root,
                                      out / "zig-cache-manifests.tar.gz", pins)
    write_json(out / "verified-reviewed-sources.json", {
        "zigSourceCommit": pins["zigSourceCommit"],
        "arch": args.arch, "mappedArchiveSources": pins["architectures"][args.arch]["mappedArchiveSources"],
        "runtimeSourceCandidates": pins["runtimeSourceCandidates"],
        "zeroSizeCompilerRtTestPlaceholders": pins["zeroSizeCompilerRtTestPlaceholders"],
        "verified": verified,
        "scope": "reviewed observed sources; not an exhaustive retained-code attribution"})
    print(f"{args.arch}: verified {len(verified)} reviewed source files")
    print(f"{args.arch}: exact binary and audited replay verified; {len(members)} selected member records, {len(headers)} observed headers")


if __name__ == "__main__":
    main()
