import hashlib
import json
import re
import struct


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
