"""Measure mapped Zig archive code without guessing distances between symbols."""
import hashlib
import json
from pathlib import Path
import re
import struct

import pe_runtime


def single_member(data, filename):
    if data[:8] != b"!<arch>\n":
        raise ValueError("Expected a regular Zig COFF archive")
    pos = 8
    for expected in (b"/", b"/", b"//", b"/0"):
        header = data[pos:pos + 60]
        if (len(header) != 60 or header[:16].rstrip() != expected or header[-2:] != b"`\n"
                or not header[48:58].strip().isdigit()):
            raise ValueError("Unexpected Zig archive layout")
        size = int(header[48:58])
        pos += 60
        part = data[pos:pos + size]
        pos += size + size % 2
        if len(part) != size or pos > len(data):
            raise ValueError("Truncated archive member")
        if expected == b"//":
            path, nul, padding = part.partition(b"\0")
            if not nul or padding not in (b"", b"\n") or path.split(b"/")[-1] != filename.encode():
                raise ValueError("Unexpected runtime object name")
    if pos != len(data):
        raise ValueError("Expected exactly one archive object")
    return part


def text_symbols(data, arch):
    machine, sections, _, start, count, optional, _ = struct.unpack_from("<HHIIIHH", data)
    strings = start + count * 18
    if (machine != {"x64": 0x8664, "arm64": 0xaa64}[arch] or optional or not sections
            or start < 20 + sections * 40 or strings + 4 > len(data)
            or strings + struct.unpack_from("<I", data, strings)[0] != len(data)):
        raise ValueError("Unexpected runtime COFF layout")
    result = {}
    definitions = {}
    selected = {}
    index = 0
    while index < count:
        raw, value, section, kind, storage, auxiliaries = struct.unpack_from("<8sIhHBB", data, start + index * 18)
        index += 1 + auxiliaries
        if index > count or section > sections:
            raise ValueError("Invalid COFF symbol")
        if section > 0 and storage == 3 and not kind and raw.rstrip(b"\0") == b".text":
            if value or auxiliaries != 1 or section in definitions:
                raise ValueError("Invalid or duplicate .text section definition")
            definitions[section] = struct.unpack_from("<IH", data, start + (index - 1) * 18)
        if section < 1 or value or kind != 0x20 or storage not in (2, 3):
            continue
        if raw[:4] == bytes(4):
            offset = int.from_bytes(raw[4:], "little")
            if offset < 4 or strings + offset >= len(data):
                raise ValueError("Invalid COFF string offset")
            raw = data[strings + offset:data.index(b"\0", strings + offset)]
        label = raw.rstrip(b"\0").decode("ascii")
        name, _, _, size, pointer, _, _, relocations, _, flags = struct.unpack_from(
            "<8sIIIIIIHHI", data, 20 + (section - 1) * 40)
        if (name.rstrip(b"\0") != b".text" or relocations or flags & 0x01000000 or not size
                or flags & 0x20000020 != 0x20000020):
            continue
        if pointer < 20 + sections * 40 or pointer + size > start or label in result:
            raise ValueError("Invalid or duplicate runtime section")
        selected[section] = (size, relocations)
        result[label] = data[pointer:pointer + size]
    if any(definitions.get(section) != header for section, header in selected.items()):
        raise ValueError("Missing or inconsistent .text section definition")
    return result


def compare(rows, symbols, binary):
    locate = pe_runtime.interval_locator(binary)
    hits = {}
    for _, label, _, section, _, rva, offset in rows:
        if section != ".text" or label not in symbols:
            continue
        code = symbols[label]
        if offset != locate(rva, len(code), code=True) or binary[offset:offset + len(code)] != code:
            raise ValueError("Mapped Zig section differs from the executable")
        key = (rva, len(code), hashlib.sha256(code).hexdigest())
        hits.setdefault(key, []).append(label)
    records = [[*key, sorted(labels)] for key, labels in sorted(hits.items())]
    if not records or any(a[0] + a[1] > b[0] for a, b in zip(records, records[1:])):
        raise ValueError("Missing or overlapping Zig runtime sections")
    return records


def observe(args, binary, arch, link_map):
    result = {}
    for stem in ("zigc", "compiler_rt"):
        paths = [Path(arg) for arg in args if Path(arg).name == stem + ".lib"]
        if len(paths) != 1 or not paths[0].is_absolute():
            raise ValueError("Expected one runtime archive path")
        filename = stem + "_zcu.obj"
        member = stem + ":" + filename
        obj = single_member(paths[0].read_bytes(), filename)
        rows = pe_runtime.map_rows(binary, arch, link_map, re.compile(re.escape(member)), {member})
        records = compare(rows, text_symbols(obj, arch), binary)
        encoded = json.dumps(records, separators=(",", ":")).encode()
        result[member] = {"sections": len(records), "bytes": sum(row[1] for row in records),
                          "sha256": hashlib.sha256(encoded).hexdigest()}
    return result
