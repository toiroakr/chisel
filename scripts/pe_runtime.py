import hashlib
import json
import re
import struct


ARM64_CODE_RELOCATIONS = {
    3: (0x7c000000, 0x14000000, 0x03ffffff),
    4: (0x9f000000, 0x90000000, 0x60ffffe0),
    6: (0x5fc00000, 0x11000000, 0x003ffc00),
    7: (0x3b000000, 0x39000000, 0x003ffc00),
    9: (0x5fc00000, 0x11000000, 0x003ffc00),
    10: (0x5fc00000, 0x11400000, 0x003ffc00),
}


def arm64_relocation_matches(raw, linked, offset, kind):
    opcode_mask, opcode, immediate_mask = ARM64_CODE_RELOCATIONS[kind]
    expected = struct.unpack_from("<I", raw, offset)[0]
    actual = struct.unpack_from("<I", linked, offset)[0]
    return expected & opcode_mask == opcode and not ((expected ^ actual) & ~immediate_mask)


def coff_sections(data, arch, *, initialized):
    if len(data) < 20:
        raise RuntimeError("Missing COFF header")
    machine, count, _, symbols, entries, optional, _ = struct.unpack_from("<HHIIIHH", data)
    end = 20 + 40 * count
    strings = symbols + 18 * entries
    if (machine != {"x64": 0x8664, "arm64": 0xaa64}[arch] or optional or symbols < end
            or strings + 4 > len(data) or strings + struct.unpack_from("<I", data, strings)[0] != len(data)):
        raise RuntimeError("Unexpected COFF object layout")
    result = {}
    for i in range(count):
        name, _, _, size, raw, rel, _, n, _, flags = struct.unpack_from("<8s6I2HI", data, 20 + 40 * i)
        name = name.rstrip(b"\0")
        if name.startswith(b"/"):
            if not name[1:].isdigit() or int(name[1:]) < 4:
                raise RuntimeError("Invalid COFF string offset")
            start = strings + int(name[1:])
            stop = data.find(b"\0", start)
            if stop <= start:
                raise RuntimeError("Invalid COFF section name")
            name = data[start:stop]
        if not size:
            continue
        if initialized:
            if name.startswith((b".rdata", b".xdata")):
                expected = 0x40000040
            elif name.startswith((b".data", b".CRT", b".tls", b".ctors")):
                expected = 0xc0000040
            else:
                continue
        elif name.startswith(b".text"):
            expected = 0x60000020
        else:
            continue
        key = (name.decode("ascii"), size)
        if (flags & 0xe10000e0 != expected or raw < end or raw + size > symbols
                or (n and (rel < raw + size or rel + 10 * n > symbols))):
            raise RuntimeError("Invalid COFF section")
        if not initialized and key in result:
            raise RuntimeError("Ambiguous COFF text section")
        fixups = []
        for j in range(n):
            offset, index, kind = struct.unpack_from("<IIH", data, rel + 10 * j)
            if index >= entries:
                raise RuntimeError("Invalid COFF symbol index")
            fixups.append([offset, kind])
        result.setdefault(key, []).append((i + 1, data[raw:raw + size], sorted(fixups)))
    return result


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
        if not match or (selected is not None and match[5] not in selected):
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


def interval_locator(binary):
    optional = struct.unpack_from("<I", binary, 60)[0] + 24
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

    return locate


def unwind_ends(binary, arch):
    optional = struct.unpack_from("<I", binary, 60)[0] + 24
    if struct.unpack_from("<I", binary, optional + 108)[0] < 4:
        raise RuntimeError("Missing PE exception directory")
    locate = interval_locator(binary)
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


def canonical_sha256(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
