"""Audit-only linker replay for the exact Zig 0.15.2 Windows Z3 candidates.

Reports observed link inputs, selected archive members, toolchain header hashes
and notice blocks. These do not establish complete source attribution or authorize
publication. The original and replay executable must both match the production pin.
"""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tarfile
import uuid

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
    # Both historical verbose driver invocations contain exactly these flags.
    # Do not permit additional inputs, directives, or duplicated switches.
    expected_options = [
        "-lldmingw", "-ERRORLIMIT:0", "-NOLOGO", "-VERSION:0.0",
        "-MLLVM:-float-abi=hard", "-STACK:8388608", "-BASE:5368709120",
        "-BUILD-ID:NO", "-MACHINE:" + MACHINES[arch], "-BREPRO",
        "-OUT:z3.exe", "-IMPLIB:libz3.dll.a",
        "-ALTERNATENAME:__image_base__=__ImageBase",
    ]
    inputs = set(objects) | set(libs)
    if sorted(a for a in args if a not in inputs) != sorted(expected_options):
        raise RuntimeError("Linker options or untracked inputs differ from the historical build")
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


def map_rows(binary, arch, link_map, marker, selected):
    pe = struct.unpack_from("<I", binary, 60)[0]
    signature, machine, count, size = struct.unpack_from("<4sHH12xH", binary, pe)
    optional = pe + 24
    magic, base = struct.unpack_from("<H22xQ", binary, optional)
    if (binary[:2] != b"MZ" or signature != b"PE\0\0" or magic != 0x20b or size != 240
            or machine != {"x64": 0x8664, "arm64": 0xaa64}[arch]):
        raise RuntimeError("Unexpected candidate PE for linker map")
    sections = [struct.unpack_from("<8sIIII", binary, optional + size + 40*i) for i in range(count)]
    rows = []
    for line in link_map.splitlines():
        if not marker.search(line):
            continue
        match = re.fullmatch(r"\s*([0-9a-fA-F]{4}):([0-9a-fA-F]{8})\s+(\S+)\s+"
                             r"([0-9a-fA-F]{16})\s+(\S+)\s*", line)
        if not match or match[5] not in selected:
            raise RuntimeError("Malformed or unselected linker map entry")
        index, offset = int(match[1], 16), int(match[2], 16)
        if not 1 <= index <= count:
            raise RuntimeError("Unknown PE section")
        name, length, va, raw_size, raw = sections[index-1]
        rva = va + offset
        if (offset >= length or base + rva != int(match[4], 16) or raw + raw_size > len(binary)
                or sum(start <= rva < start + n for _, n, start, _, _ in sections) != 1):
            raise RuntimeError("Symbol outside its PE section or at a different address")
        rows.append([match[5], match[3], index, name.rstrip(b"\0").decode("ascii"), offset,
                     rva, raw + offset if offset < raw_size else None])
    if not rows:
        raise RuntimeError("Missing implementation map entries")
    return rows


def map_summary(rows):
    return {
        "rows": len(rows), "distinctRvas": len({r[5] for r in rows}),
        "fileBacked": dict(Counter(r[3] for r in rows if r[6] is not None)),
        "zeroFilled": dict(Counter(r[3] for r in rows if r[6] is None)),
        "sha256": canonical_sha256(sorted(rows)),
    }


def unwind_ends(binary, arch):
    optional = struct.unpack_from("<I", binary, 60)[0] + 24
    if struct.unpack_from("<I", binary, optional + 108)[0] < 4:
        raise RuntimeError("Missing PE exception directory")
    count = struct.unpack_from("<H", binary, optional - 18)[0]
    sections = [struct.unpack_from("<8sIIII12xI", binary, optional + 240 + i*40)
                for i in range(count)]

    def locate(rva, size, code=False):
        matches = [(name, start, length, raw_size, raw, flags)
                   for name, length, start, raw_size, raw, flags in sections
                   if start < rva + size and rva < start + length]
        if len(matches) != 1:
            raise RuntimeError("Ambiguous or missing PE interval")
        name, start, length, raw_size, raw, flags = matches[0]
        if (rva < start or rva + size > start + min(length, raw_size)
                or raw + raw_size > len(binary) or
                (code and (name.rstrip(b"\0") != b".text" or not flags & 0x20000000))):
            raise RuntimeError("Invalid file-backed PE interval")
        return raw + rva - start

    table, size = struct.unpack_from("<II", binary, optional + 136)
    record = struct.Struct("<III" if arch == "x64" else "<II")
    if not size or table % 4 or size % record.size:
        raise RuntimeError("Malformed PE exception directory")
    offset = locate(table, size)
    ends = {}
    last = 0
    for start, value, *rest in record.iter_unpack(binary[offset:offset + size]):
        if arch == "x64":
            end = value
        else:
            flag = value & 3
            if start % 4 or flag not in (0, 1):
                raise RuntimeError("Unexpected ARM64 unwind encoding")
            if flag == 1:
                words = (value >> 2) & 0x7ff
            else:
                header = struct.unpack_from("<I", binary, locate(value, 4))[0]
                if (header >> 18) & 3:
                    raise RuntimeError("Unsupported ARM64 xdata version")
                words = header & 0x3ffff
            end = start + 4 * words
        if start < last or end <= start:
            raise RuntimeError("Overlapping or invalid unwind intervals")
        locate(start, end - start, code=True)
        ends[start] = end
        last = end
    return ends


def runtime_ranges(binary, arch, rows):
    ends = unwind_ends(binary, arch)
    labels, offsets = {}, {}
    for member, symbol, _, section, _, rva, offset in rows:
        if section == ".text":
            labels.setdefault(rva, []).append([member, symbol])
            offsets[rva] = offset
    ranges = []
    for start in sorted(labels.keys() & ends.keys()):
        end = ends[start]
        offset = offsets[start]
        data = binary[offset:offset + end - start]
        ranges.append([start, end, offset, hashlib.sha256(data).hexdigest(), sorted(labels[start])])
    return {
        "exceptionRecords": len(ends), "textStarts": len(labels), "matchedStarts": len(ranges),
        "bytes": sum(row[1] - row[0] for row in ranges), "sha256": canonical_sha256(ranges),
    }, ranges


def archive_rows(binary, arch, members, link_map):
    selected = {m["archive"].removesuffix(".lib") + ":" + m["member"]
                for m in members if m["kind"] == "object"}
    archives = {key.split(":")[0] for key in selected}
    marker = re.compile(r"(?:^|\s)(?:" + "|".join(map(re.escape, archives)) + "):", re.I)
    rows = map_rows(binary, arch, link_map, marker, selected)
    return selected, rows


def archive_map(binary, arch, members, link_map):
    selected, rows = archive_rows(binary, arch, members, link_map)
    mapped = {row[0] for row in rows}
    return {
        **map_summary(rows),
        "byArchive": dict(Counter(r[0].split(":")[0] for r in rows)),
        "mappedMembers": len(mapped), "unmappedMembers": sorted(selected - mapped),
    }


def direct_crt_map(binary, arch, link_map, object_sha256):
    rows = map_rows(binary, arch, link_map, re.compile(r"\bcrt2\.obj\b", re.I), {"crt2.obj"})
    startup = [r for r in rows if r[1] == "mainCRTStartup"]
    entries = [line.split() for line in link_map.splitlines() if re.match(r"\s*entry\s+point\b", line, re.I)]
    if len(startup) != 1:
        raise RuntimeError("Expected one direct CRT startup symbol")
    _, _, index, section, offset, rva, position = startup[0]
    optional = struct.unpack_from("<I", binary, 60)[0] + 24
    entry = struct.unpack_from("<I", binary, optional + 16)[0]
    flags = struct.unpack_from("<I", binary, optional + 240 + 40*(index-1) + 36)[0]
    if (entries != [["entry", "point", "at", f"{index:04x}:{offset:08x}"]] or entry != rva
            or position is None or section != ".text" or not flags & 0x20000000):
        raise RuntimeError("Direct CRT startup differs from the executable entry point")
    return {**map_summary(rows), "entryRva": rva, "entryFileOffset": position,
            "objectSha256": object_sha256}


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


def verify_header_notices(arch, headers, notices, pins):
    expected = pins["architectures"][arch]
    if (len(notices) != expected["headerNoticeCount"] or
            canonical_sha256(notices) != expected["headerNoticesSha256"]):
        raise RuntimeError("Observed header comment blocks or path assignments changed")
    observed_paths = {path for item in notices for path in item["paths"]}
    if not observed_paths <= set(headers):
        raise RuntimeError("Observed comment path outside the reviewed header inventory")
    if sorted(set(headers) - observed_paths) != pins["headersWithoutMatchedComments"]:
        raise RuntimeError("Header paths without matched comment blocks changed")


def verify_reviewed_comment_index(arch, notices, pins, index):
    """The checked-in audit view must preserve both historical inventories.

    Not a complete attribution or retention assertion. The independent
    per-architecture fingerprints are unchanged by adding the index.
    """
    if (not isinstance(index, dict) or set(index) != {"schema", "blocks"}
            or type(index["schema"]) is not int or index["schema"] != 1
            or not isinstance(index["blocks"], list)):
        raise RuntimeError("Malformed reviewed header comment index")
    reconstructed = {"x64": [], "arm64": []}
    previous = None
    for block in index["blocks"]:
        if (not isinstance(block, dict) or set(block) != {"comment", "paths"}
                or not isinstance(block["comment"], str) or not block["comment"]
                or (previous is not None and previous >= block["comment"])
                or not isinstance(block["paths"], dict) or not block["paths"]
                or not set(block["paths"]) <= set(reconstructed)):
            raise RuntimeError("Malformed reviewed header comment block")
        previous = block["comment"]
        for target, paths in block["paths"].items():
            if (not isinstance(paths, list) or not paths
                    or any(not isinstance(path, str) for path in paths)
                    or paths != sorted(set(paths))):
                raise RuntimeError("Malformed reviewed header comment paths")
            reconstructed[target].append({"comment": block["comment"], "paths": paths})
    for target, items in reconstructed.items():
        expected = pins["architectures"][target]
        if (len(items) != expected["headerNoticeCount"]
                or canonical_sha256(items) != expected["headerNoticesSha256"]):
            raise RuntimeError("Reviewed header comment index differs from historical pins")
    if reconstructed[arch] != notices:
        raise RuntimeError("Current header comments differ from reviewed index")


MSXML_HEADER = "libc/include/any-windows-any/msxml.h"
MSXML_HEADER_SHA256 = "de47b809f1239080b4d57ed9a1686d77f4cb91e0e6d5025c51f90ce363e4d0eb"
MSXML_GUIDS_SHA256 = "bd7630ad143c220ff4593ad7e0040b24fe3dd9c2035e7f853e06b1dc3c0f5de4"
MSXML_WRAPPERS_SHA256 = "dd84134a3ecddf9253a91484252be42919fc74fc65c74695dcc653d986daadda"


def msxml_patterns(header):
    if hashlib.sha256(header).hexdigest() != MSXML_HEADER_SHA256:
        raise RuntimeError("Reviewed generated MSXML header changed")
    text = header.decode("utf-8")
    if not text.startswith("/*** Autogenerated by WIDL 10.4 from include/msxml.idl"):
        raise RuntimeError("Unexpected generated MSXML header provenance marker")
    calls = re.findall(r"\b(?:DEFINE_GUID|__CRT_UUID_DECL)\s*\(([^\n]+)\)", text)
    guids = set()
    for call in calls:
        fields = call.split(",")
        if len(fields) != 12:
            raise RuntimeError("Unexpected generated GUID format")
        guids.add(uuid.UUID(bytes_le=struct.pack("<IHH8B", *(int(v.strip(), 0) for v in fields[1:]))))
    guids.update(uuid.UUID(value) for value in
                 re.findall(r'\bMIDL_INTERFACE\("([0-9a-fA-F-]{36})"\)', text))
    guids = sorted(str(g) for g in guids)
    wrappers = sorted(set(re.findall(r"\bstatic\s+inline\s+[^\n{]+?\b(\w+)\s*\(", text)))
    if (len(calls) != 69 or len(guids) != 35 or len(wrappers) != 898
            or canonical_sha256(guids) != MSXML_GUIDS_SHA256
            or canonical_sha256(wrappers) != MSXML_WRAPPERS_SHA256):
        raise RuntimeError("Reviewed MSXML GUID or wrapper-name inventory changed")
    return guids, wrappers


def msxml_observation(header, binary, link_map):
    """Record limited pattern matches, never infer non-retention of inlined code."""
    guids, wrappers = msxml_patterns(header)
    lower_binary = binary.lower()
    matches = []
    for value in guids:
        guid = uuid.UUID(value)
        if (guid.bytes_le in binary or guid.bytes in binary
                or value.encode("ascii") in lower_binary):
            matches.append(value)
    return {"header": MSXML_HEADER, "headerSha256": MSXML_HEADER_SHA256,
            "guidCount": len(guids), "guidInventorySha256": canonical_sha256(guids),
            "wrapperNameCount": len(wrappers), "wrapperInventorySha256": canonical_sha256(wrappers),
            "binarySha256": hashlib.sha256(binary).hexdigest(),
            "mapSha256": hashlib.sha256(link_map).hexdigest(),
            "guidMatches": matches,
            "mapWrapperSubstringMatches": [name for name in wrappers if name.encode("ascii") in link_map],
            "scope": "fixed GUID byte/ASCII and map-name observations; no claim of no retained inline code or license clearance"}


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
    pins = json.loads(Path(__file__).with_name("z3-link-audit-pins.json").read_text())
    binary = original.read_bytes()
    link_map = (out / "link.map").read_text()
    direct = [{"path": p, "sha256": digest(build / p)} for p in objects]
    crt, = [item for item in direct if Path(item["path"]).name == "crt2.obj"]
    startup = direct_crt_map(binary, args.arch, link_map, crt["sha256"])
    if startup != pins["architectures"][args.arch]["directCrt"]:
        raise RuntimeError("Direct CRT object or startup map differs from reviewed PE evidence")
    locations = archive_map(binary, args.arch, members, link_map)
    if locations != pins["architectures"][args.arch]["archiveMap"]:
        raise RuntimeError("Implementation symbol locations differ from reviewed PE evidence")
    _, rows = archive_rows(binary, args.arch, members, link_map)
    rows.extend(map_rows(binary, args.arch, link_map, re.compile(r"\bcrt2\.obj\b", re.I), {"crt2.obj"}))
    summary, ranges = runtime_ranges(binary, args.arch, rows)
    write_json(out / "runtime-ranges.json", ranges)
    if summary != pins["architectures"][args.arch]["runtimeRanges"]:
        raise RuntimeError("Runtime unwind ranges differ from reviewed PE evidence")
    write_json(out / "observed-link.json", {
        "runtimeRanges": summary,
        "archiveMap": locations,
        "sourceCommit": os.environ.get("GITHUB_SHA"),
        "arch": args.arch, "zigVersion": "0.15.2", "binarySha256": digest(original),
        "mapSha256": digest(out / "link.map"), "traceSha256": digest(out / "link.trace"),
        "directObjects": direct, "directCrt": startup,
        "archiveInputs": [{"path": p, "sha256": digest(build / p)} for p in libs],
        "selectedMembers": members, "headerCount": len(headers),
        "scope": "observed inputs and archive selection; not complete attribution or permission to publish"})
    verify_header_notices(args.arch, headers, notices, pins)
    index = json.loads((Path(__file__).resolve().parents[1] /
                        "docs/audit/windows-z3-observed-header-comments.json").read_text())
    verify_reviewed_comment_index(args.arch, notices, pins, index)
    verified = verify_observed_inputs(args.arch, members, headers, root,
                                      out / "zig-cache-manifests.tar.gz", pins)
    write_json(out / "verified-reviewed-sources.json", {
        "zigSourceCommit": pins["zigSourceCommit"],
        "arch": args.arch, "mappedArchiveSources": pins["architectures"][args.arch]["mappedArchiveSources"],
        "runtimeSourceCandidates": pins["runtimeSourceCandidates"],
        "zeroSizeCompilerRtTestPlaceholders": pins["zeroSizeCompilerRtTestPlaceholders"],
        "verified": verified,
        "scope": "reviewed observed sources; not an exhaustive retained-code attribution"})
    msxml = msxml_observation((root / MSXML_HEADER).read_bytes(), original.read_bytes(),
                              (out / "link.map").read_bytes())
    write_json(out / "msxml-pattern-observation.json", msxml)
    if msxml["guidMatches"] or msxml["mapWrapperSubstringMatches"]:
        raise RuntimeError("MSXML pattern observation changed; review retained-code evidence")
    print(f"{args.arch}: verified {len(verified)} reviewed source files")
    print(f"{args.arch}: exact binary and audited replay verified; {len(members)} selected member records, {len(headers)} observed headers")


if __name__ == "__main__":
    main()
