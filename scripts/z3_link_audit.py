"""Audit-only linker replay for the exact Zig 0.15.2 Windows Z3 candidates.

Reports observed link inputs, selected archive members, toolchain header hashes
and notice blocks. These do not establish complete source attribution or authorize
publication. The original and replay executable must both match the production pin.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from contextlib import contextmanager
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import struct
import subprocess
import sys
import tarfile
import uuid

from manyan_zig_text import archive_members as coff_members
from pe_runtime import (
    arm64_relocation_matches, canonical_sha256, coff_sections, coff_symbol, crt_code_fixups,
    interval_locator, map_rows, runtime_ranges,
)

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
    replay = ["/verbose", "/map:" + str(map_path), "/lldmap:" + str(map_path.with_suffix(".lldmap")), *[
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


def map_summary(rows):
    return {
        "rows": len(rows), "distinctRvas": len({r[5] for r in rows}),
        "fileBacked": dict(Counter(r[3] for r in rows if r[6] is not None)),
        "zeroFilled": dict(Counter(r[3] for r in rows if r[6] is None)),
        "sha256": canonical_sha256(sorted(rows)),
    }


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


ARCHIVE_PAYLOADS = {
    "x64": {"count": 108, "sha256": "45b6e9bce6a1ee4d8919e4bf5ce90ac6d1dc513bb210c8080daef2fc64a80330"},
    "arm64": {"count": 105, "sha256": "a42f6d3ad46af5a0728f4ba9d1a34d20356c8b12bb5f389eba8d86596f5aea2d"},
}


HEADER_OBJECTS = {
    f"libmingw32:{stem}.obj" for stem in (
        "dmoguids", "dxguid", "dxva-uuid", "ksuser", "msxml2", "msxml6", "strmiids", "uuid", "wbemuuid", "wia-uuid",
    )
}
ARCHIVE_INVENTORY = {
    "x64": {
        "shared": {"count": 570, "sha256": "933f9248cc5651578130d5a479fb265088ceb374efec569a0ee3366f1d547570"},
        "original": {"count": 10, "sha256": "dd8fd101474358804959bf12536910e7ad9a6402dcc9d6147d08500a33527256"},
        "combined": {"count": 10, "sha256": "5e034395337ccfb4e112d0ce0c27f5f98a55151a3b2ea1b6a626ebaf31eafd0f"},
    },
    "arm64": {
        "shared": {"count": 520, "sha256": "977d6fb9340f868b9de49f29b23abacbd29a0146b44de3d44d3e13b6cbb072c9"},
        "original": {"count": 10, "sha256": "882471bfeba53510047dab91475b011dfbd718ec3c5357014fc1848f449e7f23"},
        "combined": {"count": 10, "sha256": "601991bd0a58b56410595ca91ae799b9e64f2d841e5f2a088c8fc56edba73438"},
    },
}


def verify_archive_inventory(inventory, selected, variant, pins):
    if variant not in ("original", "combined"):
        raise RuntimeError("Unexpected archive comparison variant")
    if selected & HEADER_OBJECTS:
        raise RuntimeError("A header-dependent archive object was selected")
    shared, changed = [], []
    for row in inventory:
        (changed if row[0] in HEADER_OBJECTS else shared).append(row)
    if Counter(row[0] for row in changed) != Counter(HEADER_OBJECTS):
        raise RuntimeError("Missing or repeated header-dependent archive object")
    for group, rows in (("shared", shared), (variant, changed)):
        if {"count": len(rows), "sha256": canonical_sha256(rows)} != pins[group]:
            raise RuntimeError(f"Unexpected {group} runtime archive inventory")
    return {"variant": variant, "shared": pins["shared"], "headerObjects": pins[variant]}


def verify_archive_payloads(paths, libs, expected, *, objects=None):
    pending = dict(paths)
    selected = set(paths.values())
    rows = []
    inventory = []
    for archive in libs:
        if archive.name not in {"libmingw32.lib", "c++.lib", "c++abi.lib", "compiler_rt.lib", "unwind.lib", "zigc.lib"}:
            continue
        for path, data in coff_members(archive.read_bytes(), full_paths=True):
            key = archive.stem + ":" + Path(path).name
            row = [key, len(data), hashlib.sha256(data).hexdigest()]
            inventory.append(row)
            if key not in selected:
                continue
            if pending.pop(path, None) != key:
                raise RuntimeError("Unexpected or repeated archive member path")
            if objects is not None:
                objects[path] = data
            rows.append(row)
    rows.sort()
    if pending or {"count": len(rows), "sha256": canonical_sha256(rows)} != expected:
        raise RuntimeError("Runtime archive objects differ from the reviewed payloads")
    return rows, sorted(inventory)


def selected_paths(selected, libs):
    paths = {}
    found = set()
    for archive in libs:
        stem = Path(archive).stem
        if not any(key.startswith(stem + ":") for key in selected):
            continue
        names = subprocess.check_output([sys.executable, "-m", "ziglang", "ar", "t", str(Path(archive).resolve())],
                                        text=True).splitlines()
        for path in names:
            member = stem + ":" + Path(path).name
            if member not in selected:
                continue
            if path in paths:
                raise RuntimeError("Ambiguous runtime object path in archive")
            paths[path] = member
            found.add(member)
    if found != selected:
        raise RuntimeError("Missing runtime object in archive directory")
    return paths


def runtime_data_locator(binary):
    optional = struct.unpack_from("<I", binary, 60)[0] + 24
    count = struct.unpack_from("<H", binary, optional - 18)[0]
    sections = [struct.unpack_from("<8sIIII12xI", binary, optional + 240 + i*40)
                for i in range(count)]
    targets = {".data": ".data", ".bss": ".data", ".rdata": ".rdata", ".CRT": ".rdata",
               ".ctors.65435": ".rdata", ".xdata": ".rdata", ".pdata": ".pdata", ".tls": ".tls"}

    def locate(rva, size, source):
        matches = [s for s in sections if s[2] < rva + size and rva < s[2] + s[1]]
        if len(matches) != 1:
            raise RuntimeError("Ambiguous or missing runtime data interval")
        name, length, start, raw_size, raw, flags = matches[0]
        kind = source.split("$", 1)[0]
        if (targets.get(kind) != name.rstrip(b"\0").decode("ascii") or flags & 0x20000000
                or rva < start or rva + size > start + length or raw + raw_size > len(binary)):
            raise RuntimeError("Invalid PE output section for runtime data")
        if kind == ".bss":
            if rva < start + raw_size:
                raise RuntimeError("Runtime BSS overlaps file data")
            return None
        if rva + size > start + raw_size:
            raise RuntimeError("Runtime data outside file-backed interval")
        return raw + rva - start

    return locate


def runtime_input_sections(binary, paths, rows, table, objects, *, data=False, contributors=None):
    owners = {path: "crt2.obj" if Path(path).name == "crt2.obj" else None for path in objects}
    if owners.keys() & paths.keys():
        raise RuntimeError("Ambiguous direct and archived runtime object")
    owners.update(paths)
    used = {} if contributors is None else contributors

    locate = runtime_data_locator(binary) if data else interval_locator(binary)
    sections = []
    starts = []
    end = 0
    for line in table.splitlines():
        if ":(." not in line:
            continue
        match = re.fullmatch(r"([0-9a-fA-F]{8}) ([0-9a-fA-F]{8}) +[0-9]+ +(\S+):\((\.[^)]*)\)", line)
        if not match or match[3] not in owners:
            raise RuntimeError("Malformed or unknown object input section")
        start, size = int(match[1], 16), int(match[2], 16)
        if not size:
            continue
        if start < end:
            raise RuntimeError("Overlapping or unordered object input sections")
        end = start + size
        member = owners[match[3]]
        if member is None:
            continue
        if used.setdefault(member, match[3]) != match[3]:
            raise RuntimeError("Multiple object paths contributed sections for one runtime member")
        is_data = not match[4].startswith(".text")
        if is_data != data:
            continue
        offset = locate(start, size, match[4]) if data else locate(start, size, code=True)
        starts.append(start)
        sections.append({
            "member": member, "section": match[4], "rva": start, "bytes": size, "offset": offset,
            "sha256": None if offset is None else hashlib.sha256(binary[offset:offset + size]).hexdigest(),
            "labels": [],
        })

    if not sections:
        raise RuntimeError("Missing runtime input sections")
    for member, label, _, section, _, rva, offset in rows:
        is_data = section != ".text"
        if is_data != data:
            continue
        index = bisect_right(starts, rva) - 1
        if index < 0:
            raise RuntimeError("Runtime label precedes all input sections")
        item = sections[index]
        delta = rva - item["rva"]
        position = None if item["offset"] is None else item["offset"] + delta
        if delta >= item["bytes"] or item["member"] != member or position != offset:
            raise RuntimeError("Runtime label differs from its object input section")
        item["labels"].append([rva, label])
    for item in sections:
        item["labels"].sort()
    return sections


COFF_CODE = {
    "x64": "d03a37360278589fd06e9789711748f455ac01cf7aff9416f444edf410b616f3",
    "arm64": "6bd9881c4f39c2ff6cca7d6f0b464315284705e6f99b3a9af79bfff4d5fa1d0b",
}


COFF_DATA = {
    "x64": "a689ac383f6d91a9bb96d947171dceffededc28076de695ad9f89f0b24fcf294",
    "arm64": "0d1c280bb1a586520077d958d2bdaca89f2b6936517d04ca4e1a5a2bfc8926fa",
}


def coff_code(binary, arch, sections, contributors, objects):
    kinds = {"x64": {4, 11}, "arm64": {3, 4, 6, 7, 9, 10}}[arch]
    return compare_coff(binary, arch, sections, contributors, objects, dict.fromkeys(kinds, 4), initialized=False)


def coff_data(binary, arch, sections, contributors, objects):
    widths = {"x64": {1: 8, 3: 4, 4: 4}, "arm64": {2: 4, 14: 8}}[arch]
    mapped = [row for row in sections if row["offset"] is not None and not row["section"].startswith(".pdata")]
    return compare_coff(binary, arch, mapped, contributors, objects, widths, initialized=True)


def compare_coff(binary, arch, sections, contributors, objects, widths, *, initialized):
    arm64_code = arch == "arm64" and not initialized
    pending = {}
    records = []
    for row in sections:
        member = row["member"]
        if member == "crt2.obj":
            continue
        path = contributors[member]
        if path not in pending:
            pending[path] = coff_sections(objects[path], arch, initialized=initialized)
        key = row["section"], row["bytes"]
        if arm64_code and (row["rva"] % 4 or key[1] % 4):
            raise RuntimeError(f"Unaligned ARM64 code section in {member}")
        if key not in pending[path]:
            raise RuntimeError(f"Missing or reused COFF section in {member}")
        start = row["offset"]
        linked = binary[start:start + key[1]]
        if start < 0 or len(linked) != key[1] or hashlib.sha256(linked).hexdigest() != row["sha256"]:
            raise RuntimeError("Unexpected linked section")
        record = {
            "member": member, "section": key[0], "rva": row["rva"],
            "objectSha256": hashlib.sha256(objects[path]).hexdigest(), "linkedSha256": row["sha256"],
        }
        matches = pending[path][key]
        if len(matches) > 1:
            records.append({**record, "omitted": "ambiguous", "indices": [m[0] for m in matches]})
            continue
        index, raw, fixups = pending[path].pop(key)[0]
        record.update(index=index, inputSha256=hashlib.sha256(raw).hexdigest(), relocations=fixups)
        if initialized and member == "libmingw32:tlssup.obj" and key == (".rdata", 48):
            records.append({**record, "omitted": "TLS directory and callback pointer"})
            continue
        cursor = excluded = 0
        for offset, kind in fixups:
            width = widths.get(kind)
            if not width or not cursor <= offset <= len(raw) - width:
                raise RuntimeError("Unknown, overlapping or out-of-bounds COFF relocation")
            if linked[cursor:offset] != raw[cursor:offset]:
                raise RuntimeError(f"COFF section differs before relocation in {member}")
            if arm64_code and (offset % 4 or not arm64_relocation_matches(raw, linked, offset, kind)):
                raise RuntimeError(f"ARM64 code relocation changed an opcode or register in {member}")
            cursor = offset + width
            excluded += width
        if linked[cursor:] != raw[cursor:]:
            raise RuntimeError(f"COFF section differs in {member}")
        records.append({**record, "compared": len(raw) - excluded})
    return records


ABSOLUTE_POINTERS = {
    "x64": "99181c1251350519ac4eb8ea018f2ceba7e8e478247055de13ba689eed6a57e8",
    "arm64": "d0460a3cca4ec59218ccfb210a9f334c7fe8828894c303b82257870c9ee78971",
}


def primary_symbols(obj):
    start, count = struct.unpack_from("<II", obj, 8)
    strings = start + 18 * count
    symbols = {}
    i = 0
    while i < count:
        name, value, section, _, storage, aux = struct.unpack_from("<8sIhHBB", obj, start + 18 * i)
        if not name[:4].strip(b"\0"):
            offset = int.from_bytes(name[4:], "little")
            end = obj.find(b"\0", strings + offset)
            if offset < 4 or end <= strings + offset:
                raise RuntimeError("Invalid COFF pointer symbol name")
            name = obj[strings + offset:end]
        symbols[i] = (name.rstrip(b"\0").decode("ascii"), value, section, storage)
        i += 1 + aux
    if i != count:
        raise RuntimeError("Invalid COFF auxiliary symbol count")
    return symbols


def absolute_pointers(binary, arch, sections, compared, contributors, objects, link_map):
    base = 0x140000000
    tag = {"x64": 1, "arm64": 14}[arch]
    labels = {}
    for line in link_map.splitlines():
        match = re.fullmatch(r"\s*[\da-fA-F]{4}:[\da-fA-F]{8}\s+(\S+)\s+([\da-fA-F]{16})\s+(\S+)\s*", line)
        if match:
            labels.setdefault(match[1], []).append((match[3], int(match[2], 16) - base))
    mapped = {(row["member"], row["rva"]): row for row in sections}
    indices = {(row["member"], row["rva"]): row.get("index") for row in compared}
    cache = {}
    pointers = []
    for item in compared:
        if not any(kind == tag for _, kind in item.get("relocations", [])):
            continue
        member = item["member"]
        obj = objects[contributors[member]]
        if member not in cache:
            cache[member] = primary_symbols(obj)
        row = mapped[member, item["rva"]]
        raw, reloc = struct.unpack_from("<II", obj, 20 + 40 * (item["index"] - 1) + 20)
        entries = [struct.unpack_from("<IIH", obj, reloc + 10 * i) for i in range(len(item["relocations"]))]
        if sorted([off, kind] for off, _, kind in entries) != item["relocations"]:
            raise RuntimeError("COFF pointer relocation table changed")
        for off, index, kind in entries:
            if kind != tag:
                continue
            if index not in cache[member] or off + 8 > row["bytes"]:
                raise RuntimeError("Invalid COFF pointer relocation")
            name, value, section, storage = cache[member][index]
            addend, = struct.unpack_from("<Q", obj, raw + off)
            if name == ".rdata" and storage == 3:
                candidates = [s for s in sections if s["member"] == member and s["section"] == name]
                if (len(candidates) != 1 or section <= 0 or value or addend >= candidates[0]["bytes"]
                        or indices.get((member, candidates[0]["rva"])) != section):
                    raise RuntimeError("Invalid COFF pointer section reference")
                owner, target = member, candidates[0]["rva"]
            else:
                if storage not in (2, 3) or len(labels.get(name, [])) != 1:
                    raise RuntimeError("Missing or ambiguous COFF pointer target")
                owner, target = labels[name][0]
                if storage == 3 and (section <= 0 or owner != member):
                    raise RuntimeError("Unexpected static COFF pointer owner")
            actual, = struct.unpack_from("<Q", binary, row["offset"] + off)
            if actual != base + target + addend:
                raise RuntimeError("Linked absolute pointer differs from COFF reference")
            pointers.append([member, row["rva"] + off, name, owner, target, addend])
    return sorted(pointers)


RESOLVED_DATA = {
    "x64": "40af8f30e3122eb971824c1c6feac02e20e286bfbe5a4a5efb9ef83e3ba23b72",
    "arm64": "937dd244882ca57c853eeb058a0726ce3302c1e8c3621244a6b6deb2ad514173",
}


def relocated_bytes(arch, row, candidate, obj, symbols, targets, slots, handler):
    member = row["member"]
    index, raw, fixups = candidate
    out = bytearray(raw)
    reloc, = struct.unpack_from("<I", obj, 20 + 40 * (index - 1) + 24)
    entries = sorted(struct.unpack_from("<IIH", obj, reloc + 10 * j) for j in range(len(fixups)))
    cursor = 0
    for (off, ref, kind), pair in zip(entries, fixups):
        absolute = kind == (1 if arch == "x64" else 14)
        width = 8 if absolute else 4
        if [off, kind] != pair or not cursor <= off <= len(raw) - width or ref not in symbols:
            raise RuntimeError("Invalid initialized data relocation")
        cursor = off + width
        name, value, number, storage = symbols[ref]
        if absolute:
            pointer = slots.get((member, row["rva"] + off))
            if not pointer or pointer[2] != name or pointer[5] != int.from_bytes(raw[off:cursor], "little"):
                return None
            struct.pack_into("<Q", out, off, 0x140000000 + pointer[4] + pointer[5])
        elif arch == "x64" and kind == 4:
            target = targets.get((member, number))
            if not target or target["section"] != name or storage != 3 or value:
                return None
            addend, = struct.unpack_from("<i", raw, off)
            struct.pack_into("<i", out, off, target["rva"] + addend - row["rva"] - cursor)
        elif kind == (3 if arch == "x64" else 2):
            if (name != "__gxx_personality_seh0" or storage != 2 or any(raw[off:cursor])
                    or not row["section"].startswith(".xdata")):
                raise RuntimeError("Unexpected exception handler reference")
            struct.pack_into("<I", out, off, handler)
        else:
            raise RuntimeError("Unexpected initialized data relocation")
    if (member, row["section"], len(raw)) == ("libmingw32:tlssup.obj", ".rdata", 48):
        if raw[38] or out[38]:
            raise RuntimeError("Unexpected TLS characteristics")
        out[38] = 0x40
    return out


def resolve_data(binary, arch, data, compared, sections, code, pointers, contributors, objects):
    handlers = [rva for row in sections if row["member"] == "c++abi:cxa_personality.obj"
                for rva, name in row["labels"] if name == "__gxx_personality_seh0"]
    slots = {(p[0], p[1]): p for p in pointers}
    targets = {(r["member"], r["index"]): r for r in code}
    if len(handlers) != 1 or len(slots) != len(pointers) or len(targets) != len(code):
        raise RuntimeError("Invalid initialized data targets")
    mapped = {(r["member"], r["rva"]): r for r in data}
    cache, seen, resolved = {}, set(), []
    for item in compared:
        member = item["member"]
        row = mapped[member, item["rva"]]
        obj = objects[contributors[member]]
        if member not in cache:
            cache[member] = primary_symbols(obj), coff_sections(obj, arch, initialized=True)
        symbols, inputs = cache[member]
        linked = binary[row["offset"]:row["offset"] + row["bytes"]]
        matches = [c[0] for c in inputs[row["section"], row["bytes"]]
                   if relocated_bytes(arch, row, c, obj, symbols, targets, slots, handlers[0]) == linked]
        if len(matches) != 1 or (member, matches[0]) in seen:
            raise RuntimeError(f"Missing, ambiguous or reused initialized data in {member}")
        seen.add((member, matches[0]))
        resolved.append([member, row["rva"], matches[0]])
    return resolved


CRT_CODE_FIXUPS = {
    "x64": "81458c1d672739f3e49fe485d2ad6b62640dcb1021a7f88c396037683cb7d600",
    "arm64": "dd1db06ef5bf2a7548594b85165eba131c2053afce3df2f90f4c84e08f6ac5b8",
}


def crt_code_evidence(binary, arch, sections, body, expected_object, link_map):
    if hashlib.sha256(body).hexdigest() != expected_object:
        raise RuntimeError("Audited startup object changed during replay")
    text, = [row for row in sections if row["member"] == "crt2.obj" and row["section"] == ".text"]
    records = crt_code_fixups(binary, arch, text["rva"], text["bytes"], body, link_map)
    sha256 = canonical_sha256(records)
    if sha256 != CRT_CODE_FIXUPS[arch]:
        raise RuntimeError("Review the Windows Z3 startup code relocation inventory")
    return {"count": len(records), "sha256": sha256, "entries": records}


CRT_POINTER_FIXUPS = {
    "x64": "e1dc7862d3b092d2388d86a0edea31a330ec9712bb04b2bbdc1f60188b8d9c0b",
    "arm64": "1f292a21b3eeedf0f0282d1c2e5989de51a8cec2cd526d59b3411fdfb5644ade",
}
CRT_INITIALIZERS = {".CRT$XIAA": "pre_c_init", ".CRT$XCAA": "pre_cpp_init"}


def crt_pointer_evidence(binary, arch, code, data, body, link_map):
    text, = [row for row in code if row["member"] == "crt2.obj" and row["section"] == ".text"]
    (text_index, _, _), = coff_sections(body, arch, initialized=False)[".text", text["bytes"]]
    sections = coff_sections(body, arch, initialized=True)
    kind = {"x64": 1, "arm64": 14}[arch]
    slots = []
    labels = set()
    for row in data:
        name = row["section"]
        if row["member"] != "crt2.obj" or not name.startswith((".rdata$.refptr.", ".CRT$")):
            continue
        (index, raw, fields), = sections[name, row["bytes"]]
        if raw != bytes(8) or fields != [[0, kind]]:
            raise RuntimeError("Unexpected startup pointer relocation or addend")
        offset = struct.unpack_from("<I", body, 20 + (index - 1) * 40 + 24)[0]
        symbol = struct.unpack_from("<I", body, offset + 4)[0]
        target, value, section, symbol_kind, storage, auxiliary = coff_symbol(body, symbol)
        reference = name.startswith(".rdata$.refptr.")
        if reference:
            if name != ".rdata$.refptr." + target or (value, section, symbol_kind, storage, auxiliary) != (0, 0, 0, 2, 0):
                raise RuntimeError("Unexpected startup reference symbol")
            labels.add(".refptr." + target)
        elif (target != CRT_INITIALIZERS.get(name) or section != text_index or
              storage != 3 or auxiliary or value >= text["bytes"]):
            raise RuntimeError("Unexpected startup initializer symbol")
        if target != "__ImageBase":
            labels.add(target)
        slots.append((name, row["rva"], target, None if reference else text["rva"] + value))

    marker = re.compile(r"^\s*\S+\s+(?:" + "|".join(map(re.escape, sorted(labels))) + r")(?:\s|$)")
    mapped = {}
    for owner, label, _, _, _, rva, _ in map_rows(binary, arch, link_map, marker, None):
        if label in mapped:
            raise RuntimeError("Duplicate startup pointer map label")
        mapped[label] = (owner, rva)
    pe = struct.unpack_from("<I", binary, 60)[0]
    base = struct.unpack_from("<Q", binary, pe + 48)[0]
    image = [line.split() for line in link_map.splitlines() if line.split()[1:2] == ["__ImageBase"]]
    if image != [["0000:00000000", "__ImageBase", f"{base:016x}", "<linker-defined>"]]:
        raise RuntimeError("Unexpected startup image base label")
    mapped["__ImageBase"] = ("<linker-defined>", 0)

    locate = interval_locator(binary)
    records = []
    for name, slot, target, initializer in slots:
        owner, target_rva = mapped[target]
        if initializer is None and mapped[".refptr." + target] != ("crt2.obj", slot):
            raise RuntimeError("Unexpected startup reference slot address")
        if initializer is not None and (owner, target_rva) != ("crt2.obj", initializer):
            raise RuntimeError("Unexpected startup initializer address")
        if struct.unpack_from("<Q", binary, locate(slot, 8))[0] != base + target_rva:
            raise RuntimeError("Incorrect startup pointer destination")
        records.append([name, slot, target, owner, target_rva])
    sha256 = canonical_sha256(records)
    if sha256 != CRT_POINTER_FIXUPS[arch]:
        raise RuntimeError("Review the Windows Z3 startup pointer inventory")
    return {"count": len(records), "sha256": sha256, "entries": records}


def crt_exit(binary, arch, sections, link_map):
    inputs = [s for s in sections if s["member"] == "crt2.obj" and s["section"] == ".text"]
    if len(inputs) != 1:
        raise RuntimeError("Expected one direct CRT text input")
    text = inputs[0]
    locate = interval_locator(binary)
    if locate(text["rva"], text["bytes"], True) != text["offset"]:
        raise RuntimeError("Inconsistent direct CRT text offset")
    dll = "api-ms-win-crt-runtime-l1-1-0"
    targets = map_rows(binary, arch, link_map, re.compile(r"\s_crt_atexit\s"), {f"{dll}:{dll}.dll"})
    if len(targets) != 1:
        raise RuntimeError("Ambiguous CRT exit target")
    target = targets[0][5]
    if locate(target, 1, True) != targets[0][6]:
        raise RuntimeError("Invalid CRT exit target")

    def label(name, size):
        addresses = [rva for rva, symbol in text["labels"] if symbol == name]
        if len(addresses) != 1 or not text["rva"] <= addresses[0] <= text["rva"] + text["bytes"] - size:
            raise RuntimeError(f"Missing, ambiguous or displaced CRT symbol: {name}")
        return addresses[0]

    if arch == "arm64":
        start = label("atexit", 4)
        handler = label("__mingw_invalidParameterHandler", 4)
        delta = target - start
        if start % 4 or delta % 4 or not -(1 << 27) <= delta < (1 << 27) or handler != start + 4:
            raise RuntimeError("Unexpected ARM64 CRT branch layout")
        expected = struct.pack("<II", 0x14000000 | ((delta // 4) & 0x03ffffff), 0xd65f03c0)
    else:
        start = label("atexit", 10)
        handler = label("__mingw_invalidParameterHandler", 6)
        delta = target - (start + 10)
        if not -(1 << 31) <= delta < (1 << 31) or handler != start + 16:
            raise RuntimeError("Unexpected x64 CRT branch layout")
        frame = bytes.fromhex("554889e55d")
        expected = frame + b"\xe9" + struct.pack("<i", delta) + bytes.fromhex("660f1f440000") + frame + b"\xc3"
    if start + len(expected) != text["rva"] + text["bytes"] or text["rva"] <= target < start + len(expected):
        raise RuntimeError("Unexpected CRT tail or internal exit target")
    offset = locate(start, len(expected), True)
    if binary[offset:offset+len(expected)] != expected:
        raise RuntimeError("CRT exit branch or invalid parameter handler differs")
    return {"atexitRva": start, "handlerRva": handler, "targetRva": target,
            "bytes": len(expected), "sha256": hashlib.sha256(expected).hexdigest()}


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


STD_INPUT_SHA256 = "0d0421a9ab28d13b36c754203bc5f1f6a9fd99387bef46bd32692d07ef967db3"


def verify_std_inputs(root, inputs):
    inventory = {}
    directory = (root / "std").resolve()
    if not directory.is_relative_to(root.resolve()):
        raise RuntimeError("Invalid standard library directory")
    for name, sizes in inputs.items():
        path = (root / name).resolve()
        if (not path.is_relative_to(directory) or not path.is_file() or sizes != {path.stat().st_size}):
            raise RuntimeError(f"Unexpected standard library input: {name}")
        inventory[name] = [path.stat().st_size, digest(path)]
    if canonical_sha256(inventory) != STD_INPUT_SHA256:
        raise RuntimeError("Zig standard library cache inventory differs from reviewed inputs")


WIDL_HEADERS_SHA256 = "497064dcafd3ae38913448d2072366d0a1e5e34e9aca929af9dd6d9ce842bca0"
WIDL_DEPENDENCIES_SHA256 = "ea13902f3d4bc46d65e34254680698931f2405f010c967941a9efbd758e32eec"


def runtime_records(root, manifests, sources, *, check_sizes=False):
    headers = {}
    dependencies = {}
    records = {}
    with tarfile.open(manifests, "r:gz") as archive:
        for entry in archive:
            if not entry.isfile():
                continue
            units, generated, files = [], [], []
            with archive.extractfile(entry) as stream:
                for line in stream:
                    fields = line.decode("utf-8", errors="replace").strip().split(maxsplit=5)
                    if len(fields) != 6:
                        continue
                    prefix, name = fields[4:]
                    if name.lower().endswith((".c", ".cpp", ".cc", ".cxx", ".s", ".m", ".mm")):
                        units.append((prefix, name))
                    if prefix != "1":
                        continue
                    files.append((name, fields[0]))
                    if not re.fullmatch(r"libc/include/any-windows-any/[\w.\-]+\.h", name):
                        continue
                    if name not in headers:
                        path = root / name
                        if not path.is_file() or not path.resolve().is_relative_to(root.resolve()):
                            raise RuntimeError(f"Invalid Windows header: {name}")
                        data = path.read_bytes()
                        headers[name] = (str(len(data)), hashlib.sha256(data).hexdigest()
                                         if b"Autogenerated by WIDL" in data[:130] else None)
                    size, checksum = headers[name]
                    if checksum is not None:
                        if fields[0] != size:
                            raise RuntimeError(f"WIDL header size differs: {name}")
                        generated.append(name)
            if len(units) != 1:
                continue
            prefix, source = units[0]
            if prefix == "1" and source in sources:
                if check_sizes and (source, str((root / source).stat().st_size)) not in files:
                    raise RuntimeError(f"Control source size differs: {source}")
                inputs = sorted(generated)
                record = sorted(pair for pair in files if pair[0] != source)
                if records.setdefault(source, record) != record:
                    raise RuntimeError(f"Inconsistent runtime inputs for {source}")
                if dependencies.setdefault(source, inputs) != inputs:
                    raise RuntimeError(f"Inconsistent WIDL inputs for {source}")
    if set(dependencies) != sources:
        raise RuntimeError("Missing single-source runtime records")
    inventory = {k: h for k, (_, h) in headers.items() if h is not None}
    used = {k: v for k, v in dependencies.items() if v}
    return records, inventory, used


def verify_widl_inputs(root, manifests, sources, *, include_used=False):
    records, inventory, used = runtime_records(root, manifests, sources)
    if canonical_sha256(inventory) != WIDL_HEADERS_SHA256:
        raise RuntimeError("WIDL header inventory differs from the reviewed Zig inputs")
    if canonical_sha256(used) != WIDL_DEPENDENCIES_SHA256:
        raise RuntimeError("Runtime WIDL dependencies differ from the reviewed source mapping")
    return (records, used) if include_used else records


RUNTIME_DEPENDENCIES = {
    "x64": "8f4a1121aae82ba31bde57831e5e5dc917dbbf0e7f6bae6db0f22bf05e5f8209",
    "arm64": "afb160613d19e4ca1113c8bdaa7934e74e8e60c6c6782df92321bd6c33ffca24",
}
RUNTIME_EXTRA_SHA256 = "f206e7a3fc45193f131d39983e33126aeb59df672fda7ab005d626379450c3f2"


def verify_runtime_inputs(root, arch, records, headers):
    mapping = {unit: [name for name, _ in pairs] for unit, pairs in records.items()}
    if canonical_sha256(mapping) != RUNTIME_DEPENDENCIES[arch]:
        raise RuntimeError("Runtime dependencies differ from the reviewed per-source mapping")
    extra = {}
    for pairs in records.values():
        for name, size in pairs:
            if name in headers:
                expected = headers[name]["bytes"]
            else:
                if name not in extra:
                    path = root / name
                    if not path.is_file() or not path.resolve().is_relative_to(root.resolve()):
                        raise RuntimeError(f"Invalid runtime dependency: {name}")
                    extra[name] = [path.stat().st_size, digest(path)]
                expected = extra[name][0]
            if size != str(expected):
                raise RuntimeError(f"Runtime dependency size differs: {name}")
    if canonical_sha256(extra) != RUNTIME_EXTRA_SHA256:
        raise RuntimeError("Runtime-only inputs differ from the reviewed Zig files")
    return extra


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
    std_inputs = {}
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
                    if name.startswith("std/"):
                        std_inputs.setdefault(name, set()).add(size)
                    if name in required:
                        observed.setdefault(name, set()).add(size)
                    if name == "compiler_rt.zig" or name.startswith("compiler_rt/"):
                        compiler_paths.setdefault(name, set()).add(size)
    verify_std_inputs(root, std_inputs)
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


COMPILER_RT_MAP_SHA256 = {
    "x64": "e1dbe45d07c89f42ab66110ef39529f15667108fc70d03b3e27d43a9329b477c",
    "arm64": "8ea0e115ca6533211f4be783bbef4109a25cec6ba2bb3236c8ef634abd43d142",
}


X64_COMPILER_OBJECT_SHA256 = "6d772ddeacdc88bbf20f63395b69d9ed68643cb2b839a88d9673aa26e350793f"


def x64_half_sites(binary, data, text, obj):
    if hashlib.sha256(obj).hexdigest() != X64_COMPILER_OBJECT_SHA256:
        raise RuntimeError("Unexpected x64 compiler runtime object")
    member = "compiler_rt:compiler_rt_zcu.obj"
    if any(s["member"] == member and s["section"] == ".text$round" for s in text):
        raise RuntimeError("Unexpected mapped compiler runtime round section")

    def unique(rows, section, size):
        matches = [s for s in rows if s["member"] == member and s["section"] == section and s["bytes"] == size]
        if len(matches) != 1 or matches[0]["offset"] is None:
            raise RuntimeError("Unexpected x64 compiler runtime contribution: " + section)
        return matches[0]

    pool = unique(data, ".rdata", 5840)
    table = unique([s for s in data if s["labels"] == [[s["rva"], "__unnamed_5"]]], ".rdata", 16)
    exp = unique(text, ".text$exp", 378)
    if pool["labels"] or [exp["rva"], "exp"] not in exp["labels"]:
        raise RuntimeError("Unexpected x64 half labels")
    pair = struct.pack("<dd", 0.5, -0.5)
    raw = obj[0x103bf:0x103bf + 5840]
    if (raw[0x1110:0x1120] != pair or obj[0x348ce:0x348de] != pair
            or binary[pool["offset"]:pool["offset"] + 5840] != raw
            or binary[table["offset"]:table["offset"] + 16] != pair):
        raise RuntimeError("Mapped half data differs from the compiler runtime object")
    code = binary[exp["offset"] + 0x6c:exp["offset"] + 0x73]
    if (len(code) != 7 or code[:3] != b"\x48\x8d\x0d"
            or exp["rva"] + 0x73 + int.from_bytes(code[3:], "little", signed=True) != table["rva"]):
        raise RuntimeError("Unexpected x64 exp reference to half")
    return {"objectSha256": X64_COMPILER_OBJECT_SHA256, "poolOffset": pool["offset"] + 0x1110,
            "expOffset": table["offset"], "expReferenceOffset": exp["offset"] + 0x6c}


def match_compiler_data(binary, sections, root, verified):
    inputs = [item for item in sections if item["member"] == "compiler_rt:compiler_rt_zcu.obj"
              and item["section"] == ".rdata" and item["labels"]]
    tables = [("rem_pio2_large", "init_jk", "i32", 4), ("rem_pio2_large", "ipio2", "i32", 690),
              ("rem_pio2_large", "PIo2", "f64", 8), ("exp", "half", "f64", 2), ("exp2", "exp2dt", "f64", 512)]
    if len(inputs) != len(tables):
        raise RuntimeError("Unexpected compiler runtime data inputs")
    records = []
    for item, (module, name, kind, count) in zip(inputs, tables):
        source = f"compiler_rt/{module}.zig"
        raw = (root / source).read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        if verified.get(source, {}).get("sha256") != sha:
            raise RuntimeError("Unverified compiler runtime data source: " + source)
        text = re.sub(r"//[^\n]*", "", raw.decode())
        decl = f"const {name} = [_]{kind}" + "{"
        if text.count(decl) != 1:
            raise RuntimeError("Expected one compiler runtime table: " + name)
        values = text.split(decl)[1].split("};", 1)[0].strip().rstrip(",").split(",")
        if kind == "i32":
            data = struct.pack(f"<{count}i", *(int(v, 0) for v in values))
        else:
            data = struct.pack(f"<{count}d", *(float.fromhex(v) if "0x" in v else float(v) for v in values))
        labels = item["labels"]
        offset = item["offset"]
        if (len(labels) != 1 or labels[0][0] != item["rva"] or not re.fullmatch(r"__unnamed_\d+", labels[0][1])
                or offset is None or item["bytes"] != len(data) or binary[offset:offset + len(data)] != data):
            raise RuntimeError("Compiler runtime data differs from source: " + name)
        records.append({"source": source, "sourceSha256": sha, "array": name, "label": labels[0][1],
                        "rva": item["rva"], "offset": offset, "bytes": len(data),
                        "sha256": hashlib.sha256(data).hexdigest()})
    return records


def mingw_data_reader(binary, sections, root, verified, mapped):
    records = []

    def contribution(file, section):
        source = "libc/mingw/" + file
        member = Path(file).stem + ".obj"
        path = root / source
        if not path.resolve().is_relative_to(root.resolve()):
            raise RuntimeError("MinGW source outside Zig library")
        raw = path.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        if (mapped.get("libmingw32.lib/" + member) != source or
                verified.get(source, {}).get("sha256") != sha):
            raise RuntimeError("Unverified MinGW data source: " + source)
        matches = [item for item in sections if item["member"] == "libmingw32:" + member
                   and item["section"] == section]
        if len(matches) != 1 or matches[0]["offset"] is None or matches[0]["offset"] < 0:
            raise RuntimeError("Missing or ambiguous MinGW data: " + member)
        item = matches[0]

        def compare(label, data, *, entire=False):
            if entire and len(data) != item["bytes"]:
                raise RuntimeError("Unexpected MinGW contribution size: " + member)
            if label is None:
                delta = 0
            else:
                addresses = [rva for rva, name in item["labels"] if name == label]
                if len(addresses) != 1:
                    raise RuntimeError("Missing or ambiguous MinGW data label: " + label)
                delta = addresses[0] - item["rva"]
            offset = item["offset"] + delta
            if (delta < 0 or delta + len(data) > item["bytes"] or
                    binary[offset:offset + len(data)] != data):
                raise RuntimeError("MinGW data differs from source: " + source)
            records.append({"source": source, "sourceSha256": sha, "label": label,
                            "rva": item["rva"] + delta, "offset": offset, "bytes": len(data),
                            "sha256": hashlib.sha256(data).hexdigest()})

        return raw.decode(), compare

    return records, contribution


def stdio_options(binary, arch, sections, data, root, verified, mapped):
    records, contribution = mingw_data_reader(binary, data, root, verified, mapped)
    text_offset = interval_locator(binary)
    data_offset = runtime_data_locator(binary)
    for kind, value in (("printf", 0x24), ("scanf", 0x02)):
        symbol = f"__local_stdio_{kind}_options"
        name = "ucrt_" + symbol
        _, compare = contribution(f"stdio/{name}.c", ".data")
        compare("options", struct.pack("<Q", value), entire=True)
        record = records[-1]
        target = record["rva"]
        if data_offset(target, 8, ".data") != record["offset"] or target % 8:
            raise RuntimeError("Invalid MinGW stdio options storage")
        matches = [s for s in sections if s["member"] == f"libmingw32:{name}.obj" and s["section"] == ".text"]
        if len(matches) != 1:
            raise RuntimeError("Missing or ambiguous MinGW stdio accessor")
        item = matches[0]
        start = item["rva"]
        if arch == "arm64":
            pages = (target >> 12) - (start >> 12)
            if start % 4 or not -(1 << 20) <= pages < (1 << 20):
                raise RuntimeError("Invalid ARM64 stdio page reference")
            adrp = 0x90000000 | ((pages & 3) << 29) | (((pages >> 2) & 0x7ffff) << 5)
            body = struct.pack("<III", adrp, 0x91000000 | ((target & 0xfff) << 10), 0xd65f03c0)
        elif arch == "x64":
            delta = target - (start + 11)
            if not -(1 << 31) <= delta < (1 << 31):
                raise RuntimeError("Invalid x64 stdio displacement")
            body = bytes.fromhex("554889e5488d05") + struct.pack("<i", delta) + bytes.fromhex("5dc3")
        else:
            raise RuntimeError("Unknown stdio accessor architecture")
        offset = text_offset(start, len(body), True)
        if (item["labels"] != [[start, symbol]] or item["bytes"] != len(body) or item["offset"] != offset or
                binary[offset:offset + len(body)] != body):
            raise RuntimeError("MinGW stdio accessor differs from expected reference")
        record.update(accessorRva=start, accessorBytes=len(body), accessorSha256=hashlib.sha256(body).hexdigest())
    return records


def match_gdtoa_tables(binary, sections, root, verified, mapped, arch):
    records, contribution = mingw_data_reader(binary, sections, root, verified, mapped)
    text, compare = contribution("gdtoa/strtodg.c", ".rdata")
    tables = re.findall(r"static const int\s+fivesbits\[\]\s*=\s*\{([\d,\s]+)\};", text)
    if len(tables) != 1 or len(tables[0].split(",")) != 23:
        raise RuntimeError("Unexpected gdtoa power table")
    compare("fivesbits", struct.pack("<23i", *map(int, tables[0].split(","))))
    if arch == "x64":
        text, compare = contribution("gdtoa/g__fmt.c", ".rdata")
        digits = re.findall(r'static char Hexdig\[16\] = "([0-9a-f]{16})";', text)
        if len(digits) != 1:
            raise RuntimeError("Unexpected gdtoa digit table")
        compare("__add_nanbits_D2A.Hexdig", digits[0].encode("ascii"))
    elif (arch != "arm64" or "libmingw32.lib/g__fmt.obj" in mapped or
          any(item["member"] == "libmingw32:g__fmt.obj" for item in sections)):
        raise RuntimeError("Unexpected gdtoa formatting member")
    return records


MATH_HEADER_SHA256 = "f17a7f284474143715b314e5ed4be8563f221825def61a48d3926a403cdc0479"


def math_messages(merr):
    literals = re.findall(r'"([^"\n]+)"', merr)
    if len(literals) != 8:
        raise RuntimeError("Unexpected math error strings")
    return [s.replace("\\n", "\n").encode("ascii") + b"\0" for s in literals]


def match_math_errors(binary, sections, root, verified, mapped):
    header = root / "libc/include/any-windows-any/math.h"
    if not header.resolve().is_relative_to(root.resolve()):
        raise RuntimeError("Math header outside Zig library")
    raw = header.read_bytes()
    if hashlib.sha256(raw).hexdigest() != MATH_HEADER_SHA256:
        raise RuntimeError("Unexpected math header")

    records, contribution = mingw_data_reader(binary, sections, root, verified, mapped)
    merr, compare = contribution("crt/merr.c", ".rdata")
    messages = math_messages(merr)
    cases = re.findall(r'case\s+(_\w+):\s*type\s*=\s*"([^"]+)";', merr)
    if len({name for name, _ in cases}) != 6 or len(cases) != 6:
        raise RuntimeError("Unexpected math error cases")
    definitions = raw.decode("ascii")
    offsets = {}
    for i, (name, text) in enumerate(cases):
        numbers = re.findall(rf"^#define[ \t]+{name}[ \t]+(\d+)\b", definitions, re.M)
        if len(numbers) != 1 or messages[i] != text.encode("ascii") + b"\0":
            raise RuntimeError("Unmatched math error case: " + name)
        offsets[int(numbers[0])] = sum(map(len, messages[:i]))
    if sorted(offsets) != list(range(1, 7)):
        raise RuntimeError("Unexpected math error numbers")
    targets = [offsets[n] for n in range(1, 7)]
    strings = b"".join(messages)
    aligned = strings + bytes(-len(strings) % 4)
    table = struct.pack("<6i", *(target - len(aligned) for target in targets))
    compare(None, aligned + table, entire=True)
    row, = records
    return {**row, "headerSha256": MATH_HEADER_SHA256, "tableOffset": row["offset"] + len(aligned),
            "messageOffsets": targets}


def match_mingw_data(binary, sections, root, verified, mapped):
    records, contribution = mingw_data_reader(binary, sections, root, verified, mapped)
    hd, compare = contribution("gdtoa/hd_init.c", ".data")
    table, = re.findall(r"#else\s+unsigned char hexdig\[256\] = \{([\d,\s]+)\};\s*#endif", hd)
    values = bytes(map(int, table.split(",")))
    if len(values) != 256:
        raise RuntimeError("Incomplete gdtoa hex table")
    compare("__hexdig_D2A", values)

    merr, compare = contribution("crt/merr.c", ".rdata")
    compare(None, b"".join(math_messages(merr)))

    misc, compare = contribution("gdtoa/misc.c", ".rdata")
    integers, = re.findall(r"static int p05\[3\]\s*=\s*\{([\d,\s]+)\};", misc)
    compare("__pow5mult_D2A.p05", struct.pack("<3i", *map(int, integers.split(","))))
    for name, count in (("bigtens", 5), ("tinytens", 5), ("tens", 23)):
        numbers, = re.findall(r"const double\s+" + name + r"\[\]\s*=\s*\{([\de,\s-]+)\};", misc)
        compare("__" + name + "_D2A", struct.pack(f"<{count}d", *map(float, numbers.split(","))))
    return records


def compiler_rt_sources(rows, ranges, root, verified):
    exports = {name: name.lstrip("_") for name in (
        "__divti3", "__udivti3", "__umodti3", "ceil", "cos", "floor", "exp", "exp2", "fma",
        "log", "log2", "sin", "sqrt", "tan", "memcpy", "memset", "memmove", "memcmp")}
    exports.update(ceilf="ceil", __chkstk="stack_probe", ___chkstk_ms="stack_probe")
    helpers = {
        "compiler_rt.udivmod.udivmod": "compiler_rt/udivmod.zig",
        "compiler_rt.rem_pio2.rem_pio2": "compiler_rt/rem_pio2.zig",
        "compiler_rt.rem_pio2_large.rem_pio2_large": "compiler_rt/rem_pio2_large.zig",
        "compiler_rt.fma.add_and_denorm": "compiler_rt/fma.zig",
        "math.ldexp.ldexp": "std/math/ldexp.zig",
    }
    bounds = {r[0]: {"endRva": r[1], "sha256": r[3]} for r in ranges}
    groups = {}
    for member, symbol, _, section, _, rva, offset in rows:
        if member == "compiler_rt:compiler_rt_zcu.obj" and section == ".text":
            if offset is None:
                raise RuntimeError("Compiler runtime text has no file offset")
            groups.setdefault((rva, offset), []).append(symbol)
    if not groups:
        raise RuntimeError("Missing compiler runtime text")
    records = []
    for (rva, offset), names in sorted(groups.items()):
        labels = sorted(names)
        name = labels[-1]
        helper = re.sub(r"__anon_[0-9]+$", "", name)
        if name in exports and labels == [f".weak.{name}.default.___chkstk", name]:
            source = f"compiler_rt/{exports[name]}.zig"
            marker = f'.name = "{name}"'
        elif helper in helpers and labels == [name]:
            source = helpers[helper]
            marker = f"fn {helper.split('.')[-1]}("
        else:
            raise RuntimeError(f"Unexpected compiler runtime labels at {rva:#x}: {labels}")
        path = root / source
        if source not in verified or digest(path) != verified[source]["sha256"] or marker not in path.read_text():
            raise RuntimeError(f"Unverified compiler runtime source for {name}: {source}")
        records.append({"rva": rva, "offset": offset, "labels": labels, "source": source,
                        "sourceSha256": verified[source]["sha256"], "unwind": bounds.get(rva)})
    return records


def assembly_text(arch, obj):
    if len(obj) < 60:
        raise RuntimeError("Truncated assembly COFF")
    machine, sections = struct.unpack_from("<HH", obj)
    size, offset = struct.unpack_from("<II", obj, 36)
    if (machine != {"x64": 0x8664, "arm64": 0xaa64}[arch] or not sections or
            obj[16:18] != b"\0\0" or obj[20:28] != b".text\0\0\0" or obj[52:54] != b"\0\0" or
            not size or offset < 20 + 40 * sections or offset + size > len(obj)):
        raise RuntimeError("Unexpected assembly COFF text or relocations")
    return obj[offset:offset + size]


def assemble_context(arch, root, work):
    source = root / "libunwind/src/UnwindRegistersSave.S"
    if digest(source.with_name("assembly.h")) != "c3d765a0642dd4bc59e2f92ab16be2e9192432fcb834b8b313a69eb9165e699a":
        raise RuntimeError("Unexpected libunwind assembly.h")
    if digest(source) != "cbdd7fa392d29c5a4987db8c84fa4f9f4e69d2d3c38224bba1d1a71649b086ad":
        raise RuntimeError("Unexpected libunwind context source")
    cpu = {"arm64": "aarch64", "x64": "x86_64"}[arch]
    obj = work / "context.obj"
    subprocess.run([sys.executable, "-m", "ziglang", "cc", "-target", cpu + "-windows-gnu",
                    "-c", "-x", "assembler-with-cpp", str(source), "-o", str(obj)], check=True)
    return assembly_text(arch, obj.read_bytes())


def match_context(rows, binary, body):
    names = ["__unw_getcontext", "unw_getcontext"]
    aliases = [row for row in rows if row[1] in names]
    if sorted(row[1] for row in aliases) != names:
        raise RuntimeError("Unexpected libunwind context aliases")
    rva, offset = aliases[0][5:]
    if any(row[0] != "unwind:UnwindRegistersSave.obj" or row[3] != ".text" or
           row[5:] != [rva, offset] for row in aliases):
        raise RuntimeError("Inconsistent libunwind context location")
    if (not body or interval_locator(binary)(rva, len(body), True) != offset or
            binary.find(body) != offset or binary.find(body, offset + 1) >= 0):
        raise RuntimeError("Missing, displaced or ambiguous libunwind context code")
    return {"rva": rva, "offset": offset, "bytes": len(body), "sha256": hashlib.sha256(body).hexdigest()}


def assemble_probe(arch, root, work):
    source = (root / "compiler_rt/stack_probe.zig").read_bytes()
    if hashlib.sha256(source).hexdigest() != "968cff3a1f91e64c8e1fbc1d95298418569d8a462d593f04ed1df42ceffbe112":
        raise RuntimeError("Unexpected stack probe source")
    cpu = {"arm64": "aarch64", "x64": "x86_64"}[arch]
    routine = source.decode().split("fn win_probe_stack_only() void {")[1]
    block = routine.split("." + cpu + " => {")[1].split("asm volatile (")[1].split(");")[0]
    lines = [line.strip() for line in block.splitlines() if line.strip()]
    if not lines or not all(line.startswith("\\\\") for line in lines):
        raise RuntimeError("Unexpected Zig stack probe assembly")
    assembly, obj = work / "probe.s", work / "probe.obj"
    assembly.write_text("".join(line[2:].replace("%%", "%") + "\n" for line in lines))
    subprocess.run([sys.executable, "-m", "ziglang", "cc", "-target", cpu + "-windows-gnu",
                    "-c", "-x", "assembler", str(assembly), "-o", str(obj)], check=True)
    return assembly_text(arch, obj.read_bytes())


def match_probe(arch, symbols, binary, body):
    entries = [row for row in symbols if row["unwind"] is None]
    expected = (["__chkstk"] if arch == "arm64" else []) + ["___chkstk_ms"]
    if [row["labels"][-1] for row in entries] != expected:
        raise RuntimeError("Unexpected unbounded compiler runtime labels")
    probe = entries[-1]
    offset = probe["offset"]
    if offset < 0 or not body or binary.find(body) != offset or binary.find(body, offset + 1) >= 0:
        raise RuntimeError("Stack probe body missing, displaced or ambiguous")
    result = {"rva": probe["rva"], "offset": offset, "bytes": len(body),
              "sha256": hashlib.sha256(body).hexdigest()}
    if arch == "arm64":
        stub = entries[0]
        if (stub["rva"] + 4 != probe["rva"] or stub["offset"] + 4 != offset or
                binary[stub["offset"]:offset] != bytes.fromhex("01000014")):
            raise RuntimeError("Unexpected ARM64 stack probe branch")
        result["branchRva"] = stub["rva"]
    return result


def capture(command, cwd, output):
    with output.open("wb") as stream:
        subprocess.run(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, check=True)


def verify_link_map(arch, binary, members, link_map, crt_sha256, expected, *, ranges_path=None):
    if (len(members) != expected["selectedMemberCount"] or
            canonical_sha256(members) != expected["selectedMembersSha256"]):
        raise RuntimeError("Selected member records differ from the audited baseline")
    startup = direct_crt_map(binary, arch, link_map, crt_sha256)
    if startup != expected["directCrt"]:
        raise RuntimeError("Direct CRT object or startup map differs from reviewed PE evidence")
    locations = archive_map(binary, arch, members, link_map)
    if locations != expected["archiveMap"]:
        raise RuntimeError("Implementation symbol locations differ from reviewed PE evidence")
    _, rows = archive_rows(binary, arch, members, link_map)
    rows.extend(map_rows(binary, arch, link_map, re.compile(r"\bcrt2\.obj\b", re.I), {"crt2.obj"}))
    summary, ranges = runtime_ranges(binary, arch, rows)
    if ranges_path is not None:
        write_json(ranges_path, ranges)
    if summary != expected["runtimeRanges"]:
        raise RuntimeError("Runtime unwind ranges differ from reviewed PE evidence")
    return startup, locations, summary, ranges


def runtime_section_summary(sections, ranges):
    starts = [start for start, *_ in ranges]
    libraries = {}
    addresses = {}
    for item in sections:
        name = item["member"].split(":", 1)[0]
        group = libraries.setdefault(name, {"bytes": 0, "count": 0, "labels": 0})
        group["count"] += 1
        group["bytes"] += item["bytes"]
        group["labels"] += len(item["labels"])
        addresses.setdefault(name, set()).update(rva for rva, _ in item["labels"])
    for name, rvas in addresses.items():
        outside = 0
        for rva in rvas:
            index = bisect_right(starts, rva) - 1
            if index < 0 or rva >= ranges[index][1]:
                outside += 1
        libraries[name].update(textStarts=len(rvas), outsideRanges=outside)
    return {"count": len(sections), "bytes": sum(item["bytes"] for item in sections),
            "sha256": canonical_sha256(sections), "byLibrary": libraries}


def verify_runtime_sections(sections, ranges, expected, *, sections_path=None):
    if sections_path is not None:
        write_json(sections_path, sections)
    summary = runtime_section_summary(sections, ranges)
    if summary != expected:
        raise RuntimeError("Runtime input sections differ from reviewed PE evidence")
    return summary


def verify_runtime_matches(observed, expected):
    if canonical_sha256(observed) != canonical_sha256(expected):
        raise RuntimeError("Runtime source matches differ from the reviewed candidate evidence")
    return observed


def verify_runtime_data(sections, expected):
    summary = {"count": len(sections), "sha256": canonical_sha256(sections),
               "fileBytes": sum(item["bytes"] for item in sections if item["offset"] is not None),
               "zeroFillBytes": sum(item["bytes"] for item in sections if item["offset"] is None),
               "labels": sum(len(item["labels"]) for item in sections)}
    if summary != expected:
        raise RuntimeError("Runtime data sections differ from reviewed PE evidence")
    return summary


RYU_HEADER_SHA256 = "b68007164e979c0cca68b19f52057065b412395d819c9900810e1729f1991726"


def decimal_source(root, source, expected):
    path = root / source
    if not path.resolve().is_relative_to(root.resolve()):
        raise RuntimeError("Decimal table source outside Zig library")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise RuntimeError("Unexpected decimal table source: " + source)
    return raw


def ryu_table(binary, sections, header, member, name, bits, count, label):
    pattern = rf"(?:inline|static) constexpr uint{bits}_t {name}\[[^\n]+? = \{{([\d\s,u{{}}]+)\}};"
    bodies = re.findall(pattern, header)
    if len(bodies) != 1:
        raise RuntimeError("Missing or ambiguous Ryu table: " + name)
    numbers = re.findall(r"\d+", bodies[0])
    if len(numbers) != count:
        raise RuntimeError("Unexpected Ryu table size: " + name)
    data = b"".join(int(n).to_bytes(bits // 8, "little") for n in numbers)
    return labeled_table(binary, sections, member, name, label, data)


def labeled_table(binary, sections, member, name, label, data):
    matches = [row for row in sections if row["member"] == f"c++:{member}.obj"
               and row["section"] == ".rdata$" + label]
    if len(matches) != 1:
        raise RuntimeError("Missing or ambiguous decimal section: " + name)
    row = matches[0]
    offset = row["offset"]
    if (row["labels"] != [[row["rva"], label]] or row["bytes"] != len(data) or
            offset is None or offset < 0 or binary[offset:offset + len(data)] != data or
            row["sha256"] != hashlib.sha256(data).hexdigest()):
        raise RuntimeError("Decimal section differs from source: " + name)
    return {"name": name, **{key: row[key] for key in ("rva", "offset", "bytes", "sha256")}}


def match_ryu_data(binary, sections, root):
    source = "libcxx/src/include/ryu/d2fixed_full_table.h"
    header = decimal_source(root, source, RYU_HEADER_SHA256).decode("ascii")
    tables = []
    for name, bits, count in (("__POW10_OFFSET", 16, 64), ("__POW10_SPLIT", 64, 1224 * 3),
                              ("__POW10_OFFSET_2", 16, 69), ("__MIN_BLOCK_2", 8, 69),
                              ("__POW10_SPLIT_2", 64, 3133 * 3)):
        tables.append(ryu_table(binary, sections, header, "d2fixed", name, bits, count,
                                f"_ZNSt3__1{len(name)}{name}E"))
    return {"source": source, "sourceSha256": RYU_HEADER_SHA256, "tables": tables}


DETAILED_LABEL = "_ZN24__llvm_libc_common_utils8internalL22DETAILED_POWERS_OF_TENE"
NEXT_LABEL = "_ZN24__llvm_libc_common_utils8internalL13POWERS_OF_TWOE"


def detailed_powers():
    result = bytearray()
    for exponent in range(-348, 348):
        numerator = 10 ** max(exponent, 0)
        denominator = 10 ** max(-exponent, 0)
        shift = 128 - numerator.bit_length() + (denominator - 1).bit_length()
        value = (numerator << max(shift, 0)) // (denominator << max(-shift, 0))
        result.extend(value.to_bytes(16, "little"))
    return bytes(result)


def match_detailed_powers(binary, sections, raw):
    pairs = re.findall(rb"\{(0x[0-9A-F]+), (0x[0-9A-F]+)\}, // 1e(-?\d+)", raw)
    data = detailed_powers()
    if ([int(exp) for _, _, exp in pairs] != list(range(-348, 348)) or
            b"".join(struct.pack("<QQ", int(lo, 16), int(hi, 16)) for lo, hi, _ in pairs) != data):
        raise RuntimeError("Detailed powers differ from normalized 128-bit mantissas")
    matches = [row for row in sections if row["member"] == "c++:charconv.obj" and row["section"] == ".rdata"]
    if len(matches) != 1:
        raise RuntimeError("Missing or ambiguous charconv data")
    row = matches[0]
    start = row["offset"]
    labels = row["labels"]
    if (start is None or start < 0 or len(labels) < 2 or labels[0][1] != DETAILED_LABEL or
            labels[1] != [labels[0][0] + len(data), NEXT_LABEL] or
            hashlib.sha256(binary[start:start + row["bytes"]]).hexdigest() != row["sha256"]):
        raise RuntimeError("Unexpected charconv data section")
    rva = labels[0][0]
    offset = start + rva - row["rva"]
    if (offset < start or offset + len(data) > start + row["bytes"] or
            binary[offset:offset + len(data)] != data):
        raise RuntimeError("Detailed powers differ from charconv bytes")
    return {"name": "DETAILED_POWERS_OF_TEN", "rva": rva, "offset": offset,
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


CHARCONV_HEADERS = {
    "libcxx/src/include/to_chars_floating_point.h": "16b3b4882654a6f0ef6a450bd158eb32720b8586f1cbcaafa06e84765bbda601",
    "libcxx/libc/src/__support/str_to_float.h": "058070c59e29fcd69bbd6b658c5f69f9ef38ac6812b79efa786912b7059c4f36",
    "libcxx/libc/src/__support/high_precision_decimal.h": "ebf69be6c3fa7366d58b8679db7c4d152f9d45da35d20041b79ba309708ba48f",
}


def precision_tables(header):
    digits, = re.findall(rb"_Charconv_digits\[\] = \{([^}]+)\};", header)
    alphabet = b"".join(re.findall(rb"'([0-9a-z])'", digits))
    if alphabet != b"0123456789abcdefghijklmnopqrstuvwxyz":
        raise RuntimeError("Unexpected charconv digits")
    yield "_ZNSt3__16__itoa16_Charconv_digitsE", alphabet
    for kind, bits, special, ordinary in (("f", 32, 63, 44), ("d", 64, 195, 314)):
        for name, count in (("_Special_X_table", special), ("_Ordinary_X_table", ordinary)):
            pattern = rf"constexpr uint{bits}_t {name}\[{count}\] = \{{([^}}]+)\}};"
            body, = re.findall(pattern.encode(), header)
            words = re.findall(rb"0x[0-9A-F]+", body)
            if len(words) != count:
                raise RuntimeError("Unexpected precision table length")
            label = f"_ZNSt3__125_General_precision_tablesI{kind}E{len(name)}{name}E"
            yield label, b"".join(int(word, 16).to_bytes(bits // 8, "little") for word in words)


def shift_digits(str_to_float, decimal):
    powers = bytes((10 ** i).bit_length() - 1 for i in range(19))
    body, = re.findall(rb"POWERS_OF_TWO\[19\] = \{([^}]+)\};", str_to_float)
    if bytes(map(int, re.findall(rb"\d+", body))) != powers:
        raise RuntimeError("Unexpected powers of two")
    entries = re.findall(rb'\{(\d+), "(\d*)"\}', decimal.split(b"LEFT_SHIFT_DIGIT_TABLE[] = {")[1].split(b"};")[0])
    expected = [(b"0", b"")] + [(str(len(str(2 ** i))).encode(), str(5 ** i).encode()) for i in range(1, 61)]
    if entries != expected:
        raise RuntimeError("Unexpected high precision decimal digits")
    return powers + b"".join(digits + b"\0" for _, digits in entries)


def match_charconv(binary, sections, root):
    header, floats, decimal = [decimal_source(root, path, pin) for path, pin in CHARCONV_HEADERS.items()]
    tables = [labeled_table(binary, sections, "charconv", label, label, data)
              for label, data in precision_tables(header)]
    matches = [r for r in sections if r["member"] == "c++:charconv.obj" and r["section"] == ".rdata"]
    if len(matches) != 1:
        raise RuntimeError("Missing or ambiguous charconv data")
    row = matches[0]
    labels = row["labels"]
    if len(labels) != 2 or labels[0][1] != DETAILED_LABEL or labels[1] != [labels[0][0] + 11136, NEXT_LABEL]:
        raise RuntimeError("Unexpected charconv shift table labels")
    rva = labels[1][0]
    start = row["offset"]
    delta = rva - row["rva"]
    data = shift_digits(floats, decimal)
    if (start is None or start < 0 or delta < 11136 or delta + len(data) > row["bytes"] or
            start + row["bytes"] > len(binary) or
            hashlib.sha256(binary[start:start + row["bytes"]]).hexdigest() != row["sha256"] or
            binary[start + delta:start + delta + len(data)] != data):
        raise RuntimeError("Unexpected charconv shift data")
    tables.append({"name": "POWERS_OF_TWO and adjacent strings", "offset": start + delta, "rva": rva,
                   "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()})
    return {"sources": CHARCONV_HEADERS, "tables": tables}


def match_decimal_tables(binary, sections, root, sources):
    header = "libcxx/src/include/ryu/d2s_full_table.h"
    detailed = "libcxx/libc/src/__support/detailed_powers_of_ten.h"
    double, single = "libcxx/src/ryu/d2s.cpp", "libcxx/src/ryu/f2s.cpp"
    pins = {
        header: "50206d8a5d1d9f05f0041a79f450490e88251961dd8c0df93106cbf67f4fae96",
        detailed: "56a424bbf240418011f27658f52503874e89b7853231e76435c5084227da1b75",
        double: sources[double]["sha256"],
        single: sources[single]["sha256"],
    }
    inputs = {source: decimal_source(root, source, pin) for source, pin in pins.items()}
    results = []

    def table(source, member, name, bits, count, prefix=None):
        label = f"{prefix}{len(name)}{name}" if prefix else f"_ZNSt3__1{len(name)}{name}E"
        row = ryu_table(binary, sections, inputs[source].decode(), member, name, bits, count, label)
        results.append({"source": source, "sourceSha256": pins[source], **row})

    table(header, "d2s", "__DOUBLE_POW5_INV_SPLIT", 64, 292 * 2)
    table(header, "d2s", "__DOUBLE_POW5_SPLIT", 64, 326 * 2)
    results.append({"source": detailed, "sourceSha256": pins[detailed],
                    **match_detailed_powers(binary, sections, inputs[detailed])})
    function = "_ZZNSt3__110__to_charsB8ne200100EPcS0_NS_21__floating_decimal_"
    double_prefix = function + "64ENS_12chars_formatEdE"
    single_prefix = function + "32ENS_12chars_formatEjjE"
    table(double, "d2s", "_Adjustment", 8, 309, double_prefix)
    table(double, "d2s", "_Max_shifted_mantissa", 64, 23, double_prefix)
    table(single, "f2s", "_Adjustment", 8, 39, single_prefix)
    table(single, "f2s", "_Max_shifted_mantissa", 32, 11, single_prefix)
    table(single, "f2s", "__FLOAT_POW5_INV_SPLIT", 64, 31)
    table(single, "f2s", "__FLOAT_POW5_SPLIT", 64, 47)
    return results


GRAPH_PINS = {
    "x64": "ce0deceea6bb495c493e312391581ab95a00821669d29b117ce8e19e05d060bf",
    "arm64": "ff900a34ae53eebfb91f80d69602607724a3033c040a52359a7c3660eaf1f3e6",
}


CONTROL_UNITS = {
    "src/util/CMakeFiles/util.dir/debug.cpp.obj": "src/util/debug.cpp",
    "src/util/CMakeFiles/util.dir/memory_manager.cpp.obj": "src/util/memory_manager.cpp",
    "src/muz/base/CMakeFiles/muz.dir/dl_util.cpp.obj": "src/muz/base/dl_util.cpp",
}
REMOVED_HEADERS_SHA256 = "70272eec5804f39892fb1bc8a72cbda507a8cea52e5130f6dd5f95b860fdd13d"


def dependency_roots(root, source, build):
    return {f"{root}/": "zig/", f"{source}/": "source/", f"{build}/": "generated/"}


def dependency_path(path, roots):
    for prefix, kind in roots.items():
        if path.startswith(prefix):
            return kind + path[len(prefix):]
    raise RuntimeError("Unexpected Ninja dependency path")


def ninja_dependencies(deps, roots):
    seen = set()
    with deps.open(encoding="utf-8") as stream:
        for line in stream:
            if line == "\n":
                continue
            match = re.fullmatch(r"([^: ]+): #deps ([0-9]+), deps mtime [0-9]+ \(VALID\)\n", line)
            if not match or match[1] in seen:
                raise RuntimeError("Unexpected Ninja dependency target")
            seen.add(match[1])
            inputs = []
            for _ in range(int(match[2])):
                entry = stream.readline().removesuffix("\n")
                if not entry.startswith("    "):
                    raise RuntimeError("Unexpected Ninja dependency path")
                inputs.append(dependency_path(entry[4:], roots))
            yield match[1], sorted(inputs)


def direct_dependencies(deps, roots, direct, arch):
    graph, controls = {}, {}
    for name, inputs in ninja_dependencies(deps, roots):
        graph[name] = canonical_sha256(inputs)
        if name in CONTROL_UNITS:
            controls[name] = inputs
    linked = [row["path"] for row in direct if Path(row["path"]).name != "crt2.obj"]
    if sorted(linked) != sorted(graph):
        raise RuntimeError("Ninja targets differ from linked objects")
    if canonical_sha256(graph) != GRAPH_PINS[arch] or controls.keys() != CONTROL_UNITS.keys():
        raise RuntimeError("Unexpected direct Z3 dependency graph")
    return controls


def check_control(baseline, depfile, roots, expected, actual):
    if actual != expected:
        raise RuntimeError("Reduced-header object differs from linked object")
    fields = shlex.split(depfile.replace("\\\n", " "))
    if not fields or fields[0] != "control:":
        raise RuntimeError("Unexpected control dependency target")
    current = [dependency_path(path, roots) for path in fields[1:]]
    dropped = sorted(set(baseline) - set(current))
    if (sorted(current + dropped) != baseline or any(not path.startswith("zig/") for path in dropped)
            or canonical_sha256([path[4:] for path in dropped]) != REMOVED_HEADERS_SHA256):
        raise RuntimeError("Unexpected reduced-header dependency delta")
    return [path[4:] for path in dropped]


def verify_direct_control(builder, root, work, out, arch):
    source = work / f"z3-z3-{builder.VERSION}"
    build = work / arch / "build"
    roots = dependency_roots(root, source, build)
    direct = json.loads((out / "observed-link.json").read_bytes())["directObjects"]
    controls = direct_dependencies(out / "ninja-deps.txt", roots, direct, arch)
    hashes = {row["path"]: row["sha256"] for row in direct}
    flags = ["-D_DISABLE_CONSTEXPR_MUTEX_CONSTRUCTOR", "-D_EXTERNAL_RELEASE", "-D_MP_INTERNAL", "-D_WINDOWS",
             f"-I{build}/src", f"-I{source}/src", "-O3", "-DNDEBUG", "-g0", f"-ffile-prefix-map={source}=/z3-source",
             f"-ffile-prefix-map={build}=/z3-build", "-std=gnu++20", "-fvisibility=hidden", "-fvisibility-inlines-hidden"]
    if arch == "x64":
        flags.extend(["-mfpmath=sse", "-msse", "-msse2"])
    control = work / arch / "header-control"
    control.mkdir()
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(control / "global"), ZIG_LOCAL_CACHE_DIR=str(control / "local"))
    results = {}
    for target, unit in CONTROL_UNITS.items():
        obj = control / Path(target).name
        dep = obj.with_suffix(".d")
        subprocess.run([str(work / arch / "cxx"), *flags, "-DWIN32_LEAN_AND_MEAN=1",
                        "-MD", "-MT", "control", "-MF", str(dep), "-o", str(obj), "-c", str(source / unit)],
                       cwd=build, env=env, check=True)
        removed = check_control(controls[target], dep.read_text(), roots, hashes[target], digest(obj))
        results[target] = {"sha256": hashes[target], "removed": removed}
    write_json(out / "direct-header-control.json", {"arch": arch, "objects": results, "graph": GRAPH_PINS[arch]})


def verify_source_objects(direct, expected):
    objects = [row for row in direct if Path(row["path"]).name != "crt2.obj"]
    observed = {"count": len(objects), "sha256": canonical_sha256(objects)}
    if observed != expected:
        raise RuntimeError("Direct Z3 source objects differ from the reviewed build")
    return observed


def replay_link(builder, arch, work, out, original, header_count, pins, commit, *, root, variant):
    build = work / arch / "build"
    cmake, _ = builder.build_tools()
    wrapper = work / arch / "cxx"
    wrapper_data = wrapper.read_text()
    if not wrapper_data.endswith(' "$@"\n'):
        raise RuntimeError("Unexpected pinned C++ wrapper")
    wrapper.write_text(wrapper_data[:-6] + ' -v "$@"\n')
    (build / "z3.exe").unlink()
    capture([cmake, "--build", str(build), "--target", "shell", "--parallel", "4", "--verbose"],
            build, out / "driver.log")
    builder.verify(build / "z3.exe", arch)
    if digest(build / "z3.exe") != digest(original):
        raise RuntimeError("Verbose driver relink differs from the original")
    replay, objects, libs = link_arguments((out / "driver.log").read_text(), arch, out / "link.map")
    capture([sys.executable, "-m", "ziglang", "lld-link", *replay], build, out / "link.trace")
    builder.verify(build / "audit-relink.exe", arch)
    if digest(build / "audit-relink.exe") != digest(original) or not (out / "link.map").stat().st_size:
        raise RuntimeError("Audited relink differs or lacks map")
    members = archive_members((out / "link.trace").read_text())
    direct = [{"path": p, "sha256": digest(build / p)} for p in objects]
    source_objects = verify_source_objects(direct, pins["architectures"][arch]["sourceObjects"])
    crt, = [item for item in direct if Path(item["path"]).name == "crt2.obj"]
    binary = original.read_bytes()
    link_map = (out / "link.map").read_text()
    startup, locations, summary, ranges = verify_link_map(
        arch, binary, members, link_map, crt["sha256"],
        pins["architectures"][arch], ranges_path=out / "runtime-ranges.json")
    selected, rows = archive_rows(binary, arch, members, link_map)
    rows.extend(map_rows(binary, arch, link_map, re.compile(r"\bcrt2\.obj\b", re.I), {"crt2.obj"}))
    archives = [build / lib for lib in libs]
    paths = selected_paths(selected, archives)
    selected_objects = {}
    payloads, inventory = verify_archive_payloads(paths, archives, ARCHIVE_PAYLOADS[arch], objects=selected_objects)
    comparison = verify_archive_inventory(inventory, selected, variant, ARCHIVE_INVENTORY[arch])
    write_json(out / "runtime-archive-objects.json", payloads)
    write_json(out / "runtime-archive-inventory.json", inventory)
    table = (out / "link.lldmap").read_text()
    contributors = {}
    sections = runtime_input_sections(binary, paths, rows, table, objects, contributors=contributors)
    inputs = verify_runtime_sections(sections, ranges, pins["architectures"][arch]["runtimeInputSections"],
                                     sections_path=out / "runtime-input-sections.json")
    code = coff_code(binary, arch, sections, contributors, selected_objects)
    write_json(out / "runtime-coff-code.json", code)
    if canonical_sha256(code) != COFF_CODE[arch]:
        raise RuntimeError("Review the runtime COFF comparison")
    data = runtime_input_sections(binary, paths, rows, table, objects, data=True)
    write_json(out / "runtime-data-sections.json", data)
    compared = coff_data(binary, arch, data, contributors, selected_objects)
    write_json(out / "runtime-coff-data.json", compared)
    if canonical_sha256(compared) != COFF_DATA[arch]:
        raise RuntimeError("Review the runtime COFF data comparison")
    pointers = absolute_pointers(binary, arch, data, compared, contributors, selected_objects, link_map)
    write_json(out / "runtime-absolute-pointers.json", pointers)
    if canonical_sha256(pointers) != ABSOLUTE_POINTERS[arch]:
        raise RuntimeError("Review the runtime absolute pointer comparison")
    resolved = resolve_data(binary, arch, data, compared, sections, code, pointers, contributors, selected_objects)
    if canonical_sha256(resolved) != RESOLVED_DATA[arch]:
        raise RuntimeError("Review the resolved runtime data inputs")
    target = pins["architectures"][arch]
    mapped = target["mappedArchiveSources"]
    references = {
        "stdioOptions": stdio_options(binary, arch, sections, data, root, pins["sources"], mapped),
        "crtExit": crt_exit(binary, arch, sections, link_map),
    }
    if arch == "x64":
        archive, = [build / lib for lib in libs if Path(lib).name == "compiler_rt.lib"]
        ar = [sys.executable, "-m", "ziglang", "ar"]
        names = subprocess.check_output([*ar, "t", str(archive.resolve())], text=True).splitlines()
        if len(names) != 1 or paths.get(names[0]) != "compiler_rt:compiler_rt_zcu.obj":
            raise RuntimeError("Unexpected compiler runtime archive contents")
        obj = subprocess.check_output([*ar, "p", str(archive.resolve())])
        references["x64HalfSites"] = x64_half_sites(binary, data, sections, obj)
    additional_data = {
        "libcxxRyuData": match_ryu_data(binary, data, root),
        "libcxxDecimalTables": match_decimal_tables(binary, data, root, pins["sources"]),
        "mathErrors": match_math_errors(binary, data, root, pins["sources"], mapped),
        "gdtoaTables": match_gdtoa_tables(binary, data, root, pins["sources"], mapped, arch),
    }
    write_json(out / "charconv-tables.json", match_charconv(binary, data, root))
    crt_body = (build / crt["path"]).read_bytes()
    write_json(out / "observed-link.json", {
        **verify_runtime_matches(references, target["runtimeReferences"]),
        "crtCodeRelocations": crt_code_evidence(binary, arch, sections, crt_body, crt["sha256"], link_map),
        "crtPointerRelocations": crt_pointer_evidence(binary, arch, sections, data, crt_body, link_map),
        "runtimeDataSections": verify_runtime_data(data, target["runtimeDataSections"]),
        **verify_runtime_matches(additional_data, target["runtimeDataMatches"]),
        "lldMapSha256": digest(out / "link.lldmap"),
        "runtimeInputSections": inputs,
        "resolvedArchiveData": resolved,
        "runtimeRanges": summary,
        "archiveMap": locations,
        "sourceCommit": commit,
        "arch": arch, "zigVersion": "0.15.2", "binarySha256": digest(original),
        "mapSha256": digest(out / "link.map"), "traceSha256": digest(out / "link.trace"),
        "directObjects": direct, "sourceObjects": source_objects, "directCrt": startup,
        "archivePayloads": ARCHIVE_PAYLOADS[arch], "archiveInventory": comparison,
        "archiveInputs": [{"path": p, "sha256": digest(build / p)} for p in libs],
        "selectedMembers": members, "headerCount": header_count,
        "scope": "observed inputs and archive selection; not complete attribution or permission to publish"})
    return members, data


CONTROL_RECORDS = {
    "x64": "43e51eca5776f0e40f00f32ea42bee0f14ca13cb72565f1f638d22f9f7a85cda",
    "arm64": "e3ef88506d02c7a32ef0607a93737945313a910aa715e9c455b8631d4cbcb79a",
}
CONTROL_BEFORE = "606335d8e4276778f3a280bbefd33ac5cfdc70e6c2a299bad2f1062bfefd424e"
CONTROL_AFTER = "d6f86673be79ae3010589c0ae2ba6c42b261bdfc403404ae27ed1ae9343105aa"


def control_source(name, data):
    if name == "libunwind/src/Unwind-seh.cpp":
        line = b"#include <ntstatus.h>\n"
        if data.count(line) != 1:
            raise RuntimeError("Unexpected NTSTATUS include site")
        end = data.index(line) + len(line)
        resume = data[:end].count(b"\n") + 1
        data = data[:end] + f"#include <ntdef.h>\n#line {resume}\n".encode() + data[end:]
    return b"#ifndef WIN32_LEAN_AND_MEAN\n#define WIN32_LEAN_AND_MEAN 1\n#endif\n#line 1\n" + data


def check_runtime_delta(arch, original, reduced, used):
    if original.keys() != reduced.keys() or canonical_sha256(reduced) != CONTROL_RECORDS[arch]:
        raise RuntimeError("Unexpected control runtime inputs")
    changes = {}
    for source, entries in original.items():
        if entries == reduced[source]:
            continue
        before = {name for name, _ in entries}
        after = {name for name, _ in reduced[source]}
        removed = before - after
        if source not in used or not set(used[source]) <= removed:
            raise RuntimeError(f"Unexpected WIDL dependency change for {source}")
        changes[source] = {"removed": sorted(removed), "added": sorted(after - before)}
    if changes.keys() != used.keys():
        raise RuntimeError("Incomplete runtime header control")
    return changes


def check_control_objects(arch, expected, rows, crt, startup):
    if ({"count": len(expected), "sha256": canonical_sha256(expected)} != ARCHIVE_PAYLOADS[arch]
            or sorted(rows) != expected or startup != [crt, crt]):
        raise RuntimeError("Runtime header control changed selected objects")


def verify_runtime_control(builder, root, work, out, arch, records, used):
    scratch = work / f"runtime-control-{arch}"
    scratch.mkdir()
    lib = scratch / "lib"
    shutil.copytree(root, lib)
    before = {name: digest(lib / name) for name in used}
    if canonical_sha256(before) != CONTROL_BEFORE:
        raise RuntimeError("Unexpected runtime sources for header control")
    for name in used:
        path = lib / name
        path.write_bytes(control_source(name, path.read_bytes()))
    after = {name: digest(lib / name) for name in used}
    if canonical_sha256(after) != CONTROL_AFTER:
        raise RuntimeError("Unexpected modified runtime sources")
    (scratch / "probe.cpp").write_text("#include <iostream>\nint main() { std::cout << 42; }\n")
    env = dict(os.environ, ZIG_LIB_DIR=str(lib), ZIG_GLOBAL_CACHE_DIR=str(scratch / "global"),
               ZIG_LOCAL_CACHE_DIR=str(scratch / "local"))
    target = builder.TARGETS[arch][0] + "-windows-gnu"
    manifests = out / "runtime-control-manifests.tar.gz"
    try:
        subprocess.run([sys.executable, "-m", "ziglang", "c++", "-target", target, "-O3", "-DNDEBUG",
                        "-g0", "-static", "-s", "-Wl,--stack,8388608", "probe.cpp", "-o", "probe.exe"],
                       check=True, cwd=scratch, env=env)
    finally:
        write_cache_manifests(manifests, env)
    reduced, _, remaining = runtime_records(lib, manifests, set(records), check_sizes=True)
    if remaining:
        raise RuntimeError("Generated headers remain in control runtime records")
    changes = check_runtime_delta(arch, records, reduced, used)
    expected = json.loads((out / "runtime-archive-objects.json").read_bytes())
    selected = {name for name, _, _ in expected}
    rows = []
    for stem in sorted({name.split(":")[0] for name in selected}):
        archive, = scratch.rglob(stem + ".lib")
        for member, payload in coff_members(archive.read_bytes()):
            name = stem + ":" + member
            if name in selected:
                rows.append([name, len(payload), hashlib.sha256(payload).hexdigest()])
    direct = json.loads((out / "observed-link.json").read_bytes())["directObjects"]
    crt, = [row["sha256"] for row in direct if row["path"].endswith("/crt2.obj")]
    startup = [digest(path) for path in scratch.rglob("crt2.obj")]
    check_control_objects(arch, expected, rows, crt, startup)
    write_json(out / "runtime-header-control.json", {
        "architecture": arch, "original": before, "modified": after, "changes": changes,
        "dependenciesSha256": canonical_sha256(reduced), "archiveObjects": sorted(rows),
        "startup": startup, "scope": "static runtime probe only; no redistribution decision"})


def write_cache_manifests(destination, env):
    with tarfile.open(destination, "w:gz") as archive:
        for var in ("ZIG_GLOBAL_CACHE_DIR", "ZIG_LOCAL_CACHE_DIR"):
            cache = Path(env[var]).resolve()
            for path in sorted(cache.glob("**/h/*.txt")):
                if path.is_file() and not path.is_symlink():
                    archive.add(path, arcname=f"{var}/{path.relative_to(cache)}")


@contextmanager
def capture_replay_manifests(out):
    try:
        yield
    finally:
        write_cache_manifests(out / "zig-cache-manifests.tar.gz", os.environ)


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
    _, ninja = builder.build_tools()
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
    headers, notices = header_inventory(out / "ninja-deps.txt", root)
    write_json(out / "headers.json", headers)
    write_json(out / "header-notice-observations.json", notices)
    pins = json.loads(Path(__file__).with_name("z3-link-audit-pins.json").read_text())
    with capture_replay_manifests(out):
        members, data = replay_link(builder, args.arch, work, out, original, len(headers),
                                    pins, os.environ.get("GITHUB_SHA"), root=root, variant="original")
    verify_header_notices(args.arch, headers, notices, pins)
    index = json.loads((Path(__file__).resolve().parents[1] /
                        "docs/audit/windows-z3-observed-header-comments.json").read_text())
    verify_reviewed_comment_index(args.arch, notices, pins, index)
    mapped = pins["architectures"][args.arch]["mappedArchiveSources"]
    manifests = out / "zig-cache-manifests.tar.gz"
    records, used = verify_widl_inputs(root, manifests, set(mapped.values()) | {"libc/mingw/crt/crtexe.c"}, include_used=True)
    verified = verify_observed_inputs(args.arch, members, headers, root, manifests, pins)
    extra = verify_runtime_inputs(root, args.arch, records, headers)
    write_json(out / "runtime-only-inputs.json", extra)
    binary = original.read_bytes()
    _, rows = archive_rows(binary, args.arch, members, (out / "link.map").read_text())
    ranges = json.loads((out / "runtime-ranges.json").read_bytes())
    symbols = compiler_rt_sources(rows, ranges, root, verified)
    if canonical_sha256(symbols) != COMPILER_RT_MAP_SHA256[args.arch]:
        raise RuntimeError("Compiler runtime symbol and source evidence changed")
    matches = {
        "compilerRuntimeData": match_compiler_data(binary, data, root, verified),
        "mingwData": match_mingw_data(binary, data, root, verified, pins["architectures"][args.arch]["mappedArchiveSources"]),
        "contextSave": match_context(rows, binary, assemble_context(args.arch, root, work)),
        "stackProbe": match_probe(args.arch, symbols, binary, assemble_probe(args.arch, root, work)),
    }
    write_json(out / "verified-reviewed-sources.json", {
        **verify_runtime_matches(matches, pins["architectures"][args.arch]["runtimeMatches"]),
        "compilerRuntimeSymbols": symbols,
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
    verify_direct_control(builder, root, work, out, args.arch)
    verify_runtime_control(builder, root, work, out, args.arch, records, used)
    print(f"{args.arch}: verified {len(verified)} reviewed source files")
    print(f"{args.arch}: exact binary and audited replay verified; {len(members)} selected member records, {len(headers)} observed headers")


if __name__ == "__main__":
    main()
