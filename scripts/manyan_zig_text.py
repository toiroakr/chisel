"""Measure mapped Zig archive code without guessing distances between symbols."""
import hashlib
import json
from pathlib import Path
import re
import struct

import pe_runtime


def archive_members(data, *, full_paths=False):
    if data[:8] != b"!<arch>\n":
        raise ValueError("Expected a regular Zig COFF archive")
    pos = 8
    names = {}
    for expected in (b"/", b"/", b"//"):
        header, part, pos = entry(data, pos)
        if header != expected:
            raise ValueError("Unexpected Zig archive layout")
    table = part.removesuffix(b"\n")
    offset = 0
    while offset < len(table):
        end = table.index(b"\0", offset)
        name = table[offset:end] if full_paths else table[offset:end].split(b"/")[-1]
        if not name.endswith(b".obj"):
            raise ValueError("Invalid object path in Zig archive")
        names[b"/" + str(offset).encode()] = name.decode("ascii")
        offset = end + 1
    seen = set()
    while pos < len(data):
        header, body, pos = entry(data, pos)
        if header not in names:
            raise ValueError("Invalid archive name offset")
        seen.add(header)
        yield names[header], body
    if seen != names.keys():
        raise ValueError("Unused archive name")


def entry(data, pos):
    header = data[pos:pos + 60]
    if (len(header) != 60 or header[-2:] != b"`\n"
            or not header[48:58].strip().isdigit()):
        raise ValueError("Unexpected Zig archive layout")
    size = int(header[48:58])
    pos += 60
    part = data[pos:pos + size]
    pos += size + size % 2
    if len(part) != size or pos > len(data):
        raise ValueError("Truncated archive member")
    if size % 2 and data[pos - 1:pos] != b"\n":
        raise ValueError("Unexpected archive padding")
    return header[:16].rstrip(), part, pos


def single_member(data, filename):
    members = list(archive_members(data))
    if len(members) != 1 or members[0][0] != filename:
        raise ValueError("Expected exactly one matching archive object")
    return members[0][1]


def text_symbols(data, arch, *, subsections=False, with_relocations=False):
    machine, sections, _, start, count, optional, _ = struct.unpack_from("<HHIIIHH", data)
    strings = start + count * 18
    if (machine != {"x64": 0x8664, "arm64": 0xaa64}[arch] or optional or not sections
            or start < 20 + sections * 40 or strings + 4 > len(data)
            or strings + struct.unpack_from("<I", data, strings)[0] != len(data)):
        raise ValueError("Unexpected runtime COFF layout")

    def string_at(offset):
        if offset < 4 or strings + offset >= len(data):
            raise ValueError("Invalid COFF string offset")
        return data[strings + offset:data.index(b"\0", strings + offset)]

    def symbol_name(raw):
        if raw[:4] == bytes(4):
            return string_at(int.from_bytes(raw[4:], "little"))
        return raw.rstrip(b"\0")

    def section_name(name):
        name = name.rstrip(b"\0")
        if subsections and name.startswith(b"/"):
            if not name[1:].isdigit():
                raise ValueError("Invalid COFF section offset")
            name = string_at(int(name[1:]))
        return name

    def is_text(name):
        return name == b".text" or (subsections and name.startswith(b".text$"))

    result = {}
    definitions = {}
    selected = {}
    index = 0
    while index < count:
        raw, value, section, kind, storage, auxiliaries = struct.unpack_from("<8sIhHBB", data, start + index * 18)
        index += 1 + auxiliaries
        if index > count or section > sections:
            raise ValueError("Invalid COFF symbol")
        if section > 0 and storage == 3 and not kind and is_text(symbol_name(raw)):
            header = struct.unpack_from("<8s", data, 20 + (section - 1) * 40)[0]
            if (value or auxiliaries != 1 or section in definitions
                    or symbol_name(raw) != section_name(header)):
                raise ValueError("Invalid or duplicate .text section definition")
            definitions[section] = (symbol_name(raw), *struct.unpack_from("<IH", data, start + (index - 1) * 18))
        if section < 1 or value or kind != 0x20 or storage not in (2, 3):
            continue
        label = symbol_name(raw).decode("ascii")
        name, _, _, size, pointer, rel, _, relocations, _, flags = struct.unpack_from(
            "<8sIIIIIIHHI", data, 20 + (section - 1) * 40)
        name = section_name(name)
        if (not is_text(name) or (relocations and not with_relocations) or flags & 0x01000000 or not size
                or flags & 0x20000020 != 0x20000020):
            continue
        if pointer < 20 + sections * 40 or pointer + size > start or label in result:
            raise ValueError("Invalid or duplicate runtime section")
        selected[section] = (name, size, relocations)
        code = data[pointer:pointer + size]
        if with_relocations:
            fields = relocation_fields(data, arch, rel, relocations, pointer + size, start, size)
            result[label] = section, name.decode("ascii"), code, fields
        else:
            result[label] = code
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


def archive(args, stem):
    paths = [Path(arg) for arg in args if Path(arg).name == stem + ".lib"]
    if len(paths) != 1 or not paths[0].is_absolute():
        raise ValueError("Expected one runtime archive path")
    return paths[0].read_bytes()


def relocation_fields(data, arch, pointer, count, start, symbols, size):
    if count and (pointer < start or pointer + 10 * count > symbols):
        raise ValueError("Invalid runtime relocation table")
    result = []
    for index in range(count):
        offset, target, kind = struct.unpack_from("<IIH", data, pointer + 10 * index)
        if target >= struct.unpack_from("<I", data, 12)[0] or kind not in {"x64": {4}, "arm64": {3, 4, 6, 7}}[arch]:
            raise ValueError("Unknown runtime relocation")
        result.append((offset, kind))
    end = 0
    for offset, _ in sorted(result):
        if offset < end or offset + 4 > size:
            raise ValueError("Invalid or overlapping runtime relocation")
        end = offset + 4
    return sorted(result)


def code_rows(binary, table, paths, symbols):
    locate = pe_runtime.interval_locator(binary)
    contributions = []
    labels = {}
    end = 0
    for line in table.decode().splitlines():
        label = re.fullmatch(r"([0-9a-fA-F]{8}) 00000000 +0 +(\S+)", line)
        if label:
            labels.setdefault(int(label[1], 16), set()).add(label[2])
        if ":(.text" not in line:
            continue
        match = re.fullmatch(r"([0-9a-fA-F]{8}) ([0-9a-fA-F]{8}) +[0-9]+ +(.+):\((\.text(?:\$[^)]*)?)\)", line)
        if not match or ":(" in match[3]:
            raise ValueError("Malformed runtime code contribution")
        rva, size = int(match[1], 16), int(match[2], 16)
        if not size:
            continue
        name = Path(match[3]).name
        if paths.get(name) != match[3] or rva < end:
            raise ValueError("Unexpected runtime code input or overlap")
        end = rva + size
        if name not in ("manyan.obj", "manyan-std.obj", "crt2.obj"):
            contributions.append((name, match[4], rva, size))
    rows = []
    used = set()
    for name, section, rva, size in contributions:
        matches = {}
        for label in labels.get(rva, set()) & symbols[name].keys():
            index, key, code, fields = symbols[name][label]
            if key == section and len(code) == size:
                matches[index] = code, fields
        if len(matches) != 1:
            raise ValueError("Missing or ambiguous runtime function")
        (index, (code, fields)), = matches.items()
        if (name, index) in used:
            raise ValueError("Repeated runtime code section")
        used.add((name, index))
        offset = locate(rva, size, code=True)
        linked = binary[offset:offset + size]
        cursor = 0
        for pos, _ in fields:
            if linked[cursor:pos] != code[cursor:pos]:
                raise ValueError("Runtime code mismatch before relocation")
            cursor = pos + 4
        if len(linked) != size or linked[cursor:] != code[cursor:]:
            raise ValueError("Runtime code mismatch")
        rows.append([name, index, section, rva, size, fields, hashlib.sha256(code).hexdigest(),
                     hashlib.sha256(linked).hexdigest()])
    if not rows:
        raise ValueError("Missing archive code contributions")
    return rows


def data_inputs(args, selected, gdtoa, *, objects=None):
    direct = [arg for arg in args if arg.lower().endswith(".obj") and not arg.startswith("-")]
    if sorted(Path(arg).name for arg in direct) != ["crt2.obj", "manyan-std.obj", "manyan.obj"]:
        raise ValueError("Missing direct Manyan data input")
    paths = {Path(arg).name: arg for arg in direct}
    for stem in ("libmingw32", "zigc", "compiler_rt"):
        for path, body in archive_members(archive(args, stem), full_paths=True):
            name = Path(path).name
            if f"{stem}.lib({name})" not in selected:
                continue
            if name == "misc.obj" and hashlib.sha256(body).hexdigest() != gdtoa["objectSha256"]:
                continue
            if name in paths:
                raise ValueError("Ambiguous Manyan data input")
            paths[name] = path
            if objects is not None:
                objects[name] = body
    return paths


ARCHIVE_CODE = {
    "x64": "4856fd17319b121c08629a099bd49837bbddd5b126ccbcbc63aa63dfe2609434",
    "arm64": "d60278c46249ae8cee91df2772558652f1e60044ed7e588cb7c653ed5b95c6fc",
}


def verify_archive_code(binary, arch, table, paths, objects):
    symbols = {
        name: text_symbols(body, arch, subsections=True, with_relocations=True)
        for name, body in objects.items()
    }
    rows = code_rows(binary, table, paths, symbols)
    if pe_runtime.canonical_sha256(rows) != ARCHIVE_CODE[arch]:
        raise ValueError("Review the Windows Manyan archive code comparison")


def initialized_rows(binary, table, paths=None):
    locate = pe_runtime.interval_locator(binary)
    seen = {}
    rows = []
    end = 0
    for line in table.decode().splitlines():
        if not any(tag in line for tag in (":(.rdata", ":(.data", ":(.CRT", ":(.tls")):
            continue
        match = re.fullmatch(r"([0-9a-fA-F]{8}) ([0-9a-fA-F]{8}) +[0-9]+ +(.+):\((\.(?:rdata|data|CRT|tls)(?:\$[^)]*)?)\)", line)
        if not match or ":(" in match[3]:
            raise ValueError("Malformed Manyan input section")
        rva, size = int(match[1], 16), int(match[2], 16)
        if not size:
            continue
        name = Path(match[3]).name
        if seen.setdefault(name, match[3]) != match[3]:
            raise ValueError("Conflicting paths for a Manyan data input")
        if paths is not None and paths.get(name) != match[3]:
            raise ValueError("Unexpected object contributing initialized data")
        if rva < end:
            raise ValueError("Overlapping Manyan data contributions")
        end = rva + size
        offset = locate(rva, size)
        rows.append([name, match[4], rva, size, offset, hashlib.sha256(binary[offset:offset + size]).hexdigest()])
    if not rows:
        raise ValueError("Missing initialized data contributions")
    return rows


ARCHIVE_DATA = {
    "x64": "ab4712b69b3f672cd7ea25ae5a07fbe46cce75770b043dcbf19b9623351c03da",
    "arm64": "f625ad4a6ba99f446b026545c0355f600bcc5b7cb502febf8d519363a227a4e8",
}


def data_match(name, section, linked, raw, fixups, arch):
    wide, narrow = {"x64": (1, 4), "arm64": (14, 17)}[arch]
    widths = {wide: 8, narrow: 4}
    expected = bytearray(raw)
    end = excluded = 0
    for offset, kind in fixups:
        width = widths.get(kind)
        if not width or not end <= offset <= len(raw) - width:
            raise ValueError("Invalid Manyan archive data relocation")
        end = offset + width
        expected[offset:end] = linked[offset:end]
        excluded += width
    if name == "tlssup.obj" and section == ".rdata$_tls_used":
        if len(raw) != 40 or raw[38] != 0 or fixups != [[i, wide] for i in range(0, 32, 8)]:
            raise ValueError("Unexpected Manyan TLS directory")
        expected[38] = 0x40
        excluded += 1
    return len(raw) - excluded if expected == linked else None


def archive_fingerprint(name, body):
    if name in ("compiler_rt_zcu.obj", "zigc_zcu.obj"):
        symbols, = struct.unpack_from("<I", body, 8)
        return {"beforeSymbolsSha256": hashlib.sha256(body[:symbols]).hexdigest()}
    return {"objectSha256": hashlib.sha256(body).hexdigest()}


def archive_data_rows(binary, arch, rows, objects):
    sections = {}
    fingerprints = {}
    pending = {}
    for name, section, rva, size, offset, digest in rows:
        if name in ("crt2.obj", "manyan.obj", "manyan-std.obj"):
            continue
        linked = binary[offset:offset + size]
        if offset < 0 or len(linked) != size or hashlib.sha256(linked).hexdigest() != digest or rva in pending:
            raise ValueError("Invalid Manyan data contribution")
        if name not in sections:
            sections[name] = pe_runtime.coff_sections(objects[name], arch, initialized=True)
            fingerprints[name] = archive_fingerprint(name, objects[name])
        pending[rva] = {}
        for index, raw, fixups in sections[name].get((section, size), []):
            compared = data_match(name, section, linked, raw, fixups, arch)
            if compared is not None:
                pending[rva][name, index] = {
                    "name": name, "section": section, "rva": rva, "index": index, "compared": compared,
                    "inputSha256": hashlib.sha256(raw).hexdigest(), "linkedSha256": digest,
                    **fingerprints[name], "relocations": fixups,
                }

    resolved = {}
    while pending:
        single = next((rva for rva, matches in pending.items() if len(matches) == 1), None)
        if single is None:
            raise ValueError("Missing, reused or ambiguous Manyan data section")
        key, record = pending.pop(single).popitem()
        resolved[single] = record
        for matches in pending.values():
            matches.pop(key, None)
    return [resolved[rva] for rva in sorted(resolved)]


def verify_archive_data(binary, arch, rows, objects):
    records = archive_data_rows(binary, arch, rows, objects)
    if pe_runtime.canonical_sha256(records) != ARCHIVE_DATA[arch]:
        raise ValueError("Review the Windows Manyan archive data comparison")


def summarize_data(rows):
    totals = {}
    for _, section, _, size, _, _ in rows:
        group = section.split("$", 1)[0]
        totals[group] = totals.get(group, 0) + size
    return {"inputs": len({row[0] for row in rows}), "sections": len(rows), "bytesBySection": totals,
            "sha256": pe_runtime.canonical_sha256(rows)}


def initialized_data(binary, table, paths=None):
    return summarize_data(initialized_rows(binary, table, paths))


def observe(args, binary, arch, link_map):
    result = {}
    for stem in ("zigc", "compiler_rt"):
        filename = stem + "_zcu.obj"
        member = stem + ":" + filename
        obj = single_member(archive(args, stem), filename)
        rows = pe_runtime.map_rows(binary, arch, link_map, re.compile(re.escape(member)), {member})
        records = compare(rows, text_symbols(obj, arch), binary)
        encoded = json.dumps(records, separators=(",", ":")).encode()
        result[member] = {"sections": len(records), "bytes": sum(row[1] for row in records),
                          "sha256": hashlib.sha256(encoded).hexdigest()}
    return result


def mingw_rows(binary, arch, link_map, members):
    selected = {key.removesuffix(")").replace(".lib(", ":") for key in members
                if key.startswith("libmingw32.lib(")}
    rows = pe_runtime.map_rows(binary, arch, link_map, re.compile(r"(?:^|\s)libmingw32:", re.I), selected)
    return selected, rows


def observe_mingw(args, binary, arch, link_map, members, gdtoa):
    selected, rows = mingw_rows(binary, arch, link_map, members)
    objects = {key: [] for key in selected}
    for name, body in archive_members(archive(args, "libmingw32")):
        key = "libmingw32:" + name
        if key in objects:
            objects[key].append(body)
    if members.get("libmingw32.lib(misc.obj)") != "__Balloc_D2A":
        raise ValueError("Expected gdtoa archive trigger")
    obj = gdtoa_member(objects.pop("libmingw32:misc.obj"), gdtoa)
    verify_gdtoa(binary, rows, gdtoa, obj)
    records = []
    for key, bodies in sorted(objects.items()):
        if len(bodies) != 1:
            raise ValueError("Unexpected MinGW archive member multiplicity: " + key)
        symbols = text_symbols(bodies[0], arch, subsections=True)
        matched = [r for r in rows if r[0] == key and r[1] in symbols and r[3] == ".text"]
        if matched:
            records.extend([key, *r] for r in compare(matched, symbols, binary))
    verify_mingw(binary, rows, records)
    return records


def verify_mingw(binary, rows, records):
    locate = pe_runtime.interval_locator(binary)
    end = 0
    for key, rva, size, digest, labels in sorted(records, key=lambda r: r[1]):
        start = locate(rva, size, code=True)
        actual = [r[1] for r in rows if r[0] == key and r[3] == ".text" and r[5:] == [rva, start]]
        if (size <= 0 or rva < end or key == "libmingw32:misc.obj" or not labels
                or sorted(actual) != labels
                or hashlib.sha256(binary[start:start + size]).hexdigest() != digest):
            raise ValueError("MinGW text differs from mapped executable ranges")
        end = rva + size


def gdtoa_member(objects, reviewed):
    indexed = {hashlib.sha256(obj).hexdigest(): obj for obj in objects}
    if (len(objects) != 2 or len(indexed) != 2
            or indexed.keys() != {reviewed["objectSha256"], reviewed["winpthreadsObjectSha256"]}):
        raise ValueError("Unrecognized MinGW misc.obj pair")
    return indexed[reviewed["objectSha256"]]


def verify_gdtoa(binary, rows, reviewed, obj=None):
    if not reviewed["ranges"]:
        raise ValueError("Missing MinGW gdtoa ranges")
    locate = pe_runtime.interval_locator(binary)
    end = 0
    for section, label, source, size, rva, digest in sorted(reviewed["ranges"], key=lambda row: row[4]):
        start = locate(rva, size, code=section == ".text")
        data = binary[start:start + size]
        hits = [r for r in rows if r[:2] == ["libmingw32:misc.obj", label]]
        if (section not in (".text", ".rdata") or size <= 0 or source < 0 or rva < end
                or len(hits) != 1 or hits[0][3] != section or hits[0][5:] != [rva, start]
                or hashlib.sha256(data).hexdigest() != digest
                or (obj is not None and obj[source:source + size] != data)):
            raise ValueError("MinGW gdtoa range differs from mapped executable")
        end = rva + size
