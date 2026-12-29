"""Check Windows executables for GUID, property-key and format-ID byte patterns.

Require relocation-free constant objects and reject a complete nonzero
value or format identifier in the pinned executable.
This test cannot rule out transformed values or determine license terms.
"""
import hashlib
import struct


TARGETS = {"x64": ("x86_64", 0x8664), "arm64": ("aarch64", 0xAA64)}


def coff_constants(data, machine, *, manyan_debug=None):
    actual_machine, count, _, symptr, nsym, opt_size, _ = struct.unpack_from("<HHIIIHH", data)
    if actual_machine != machine or opt_size != 0 or not count:
        raise RuntimeError("Unexpected GUID object format")
    strings = symptr + nsym * 18
    if symptr < 20 + count * 40 or strings + 4 > len(data):
        raise RuntimeError("Missing or truncated COFF symbol table")
    # A zero-sized raw section is not inherently empty: inspect its section
    # definition auxiliary record (logical size) and reject common storage.
    section_lengths = {}
    index = 0
    while index < nsym:
        offset = symptr + index * 18
        value, section, kind, storage, aux = struct.unpack_from("<IhHBB", data, offset + 8)
        if index + aux >= nsym:
            raise RuntimeError("Truncated COFF auxiliary symbol")
        if storage == 2 and section == 0 and value:
            raise RuntimeError("Unexpected COFF common storage")
        if storage == 3 and kind == 0 and value == 0 and 1 <= section <= count and aux == 1:
            if section in section_lengths:
                raise RuntimeError("Duplicate COFF section definition")
            section_lengths[section] = struct.unpack_from("<I", data, offset + 18)[0]
        index += aux + 1
    if len(section_lengths) != count:
        raise RuntimeError("Missing COFF section definitions")
    result = set()
    seen_debug = False
    for index in range(count):
        offset = 20 + index * 40
        name = data[offset:offset + 8].rstrip(b"\0")
        if name.startswith(b"/"):
            start = strings + int(name[1:])
            name = data[start:data.index(b"\0", start)]
        size, ptr, _, _, relocations, _, flags = struct.unpack_from("<IIIIHHI", data, offset + 16)
        virtual_size = struct.unpack_from("<I", data, offset + 8)[0]
        logical_size = section_lengths[index + 1]
        if flags & 0x80:
            # LLVM emits an empty .bss in these objects; only that verified
            # zero-length section is harmless. Reject all actual BSS data.
            if size or virtual_size or logical_size or relocations or name != b".bss":
                raise RuntimeError(f"Unexpected uninitialized GUID section: {name!r}")
            continue
        if not size:
            if logical_size or virtual_size or relocations:
                raise RuntimeError(f"Unexpected nonempty GUID section: {name!r}")
            continue
        if logical_size != size or virtual_size not in (0, size):
            raise RuntimeError(f"Inconsistent GUID section size: {name!r}")
        if not ptr or ptr + size > len(data):
            raise RuntimeError(f"Unbacked nonempty GUID section: {name!r}")
        if manyan_debug is not None:
            if name == b".debug$S":
                if (seen_debug or relocations or flags != 0x42300040 or size != 72
                        or hashlib.sha256(data[ptr:ptr + size]).hexdigest() != manyan_debug):
                    raise RuntimeError("Unexpected Manyan CodeView section")
                seen_debug = True
                continue
            if flags != 0x40301040:
                raise RuntimeError("Unexpected Manyan constant flags")
        if not name.startswith(b".rdata$") or size not in (16, 20) or relocations or not flags & 0x40 or flags & 0x20:
            raise RuntimeError(f"GUID object unexpectedly contains other code/data: {name!r}")
        constant = data[ptr:ptr + size]
        if any(constant):
            result.add(constant)
    if manyan_debug is not None and not seen_debug:
        raise RuntimeError("Missing Manyan CodeView section")
    if not result:
        raise RuntimeError("No GUID/property-key constants found")
    return result


FORMAT_IDS_SHA256 = "ddd21a7ba4f0ad0e8164ebfbff266bd9289b00febc5c25afd1f2e8ffca31239a"


def verify_excluded(binary, constants):
    # Examine every byte offset, not just aligned data; all-zero GUIDs are not
    # distinctive and are excluded from the set produced by coff_constants.
    by_size = {size: {value for value in constants if len(value) == size} for size in (16, 20)}
    fmtids = {key[:16] for key in by_size[20] if any(key[:16])}
    by_size[16].update(fmtids)
    for size, values in by_size.items():
        for offset in range(len(binary) - size + 1):
            if binary[offset:offset + size] in values:
                raise RuntimeError(f"GUID/property-key bytes found at offset {offset}")
    return fmtids


def verify_reviewed_exclusions(binary, constants):
    fmtids = verify_excluded(binary, constants)
    if hashlib.sha256(b"".join(sorted(fmtids))).hexdigest() != FORMAT_IDS_SHA256:
        raise RuntimeError("Unexpected property format IDs")
    return len(fmtids)
