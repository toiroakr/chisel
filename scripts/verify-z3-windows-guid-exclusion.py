"""Check that cached Wine-derived GUID translation units contribute no data/code.

The exact 0.15.2 audit cache included LGPL-tagged Windows interface headers
only in the MinGW GUID compilation units listed here. Recompile those units
for each target and inspect their complete COFF sections. They must contain
only relocation-free GUID/property-key constants, and none of the nonzero
constants may occur in the pinned executable. This is an exclusion check,
not a general license determination or proof about unrelated cache inputs.
"""
import argparse
import hashlib
import pathlib
import struct
import subprocess
import sys
import tempfile


GUID_SOURCES = ("amstrmid.c", "uuid.c", "strmiids.c", "dxguid.c", "wia-uuid.c", "wmcodecdspuuid.c")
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


def verify_excluded(binary, constants):
    # Examine every byte offset, not just aligned data; all-zero GUIDs are not
    # distinctive and are excluded from the set produced by coff_constants.
    by_size = {size: {value for value in constants if len(value) == size} for size in (16, 20)}
    for size, values in by_size.items():
        for offset in range(len(binary) - size + 1):
            if binary[offset:offset + size] in values:
                raise RuntimeError(f"GUID/property-key bytes found at offset {offset}")


def main():
    import ziglang

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=pathlib.Path, required=True)
    args = parser.parse_args()
    if subprocess.check_output([sys.executable, "-m", "ziglang", "version"], text=True).strip() != "0.15.2":
        raise RuntimeError("Expected Zig 0.15.2")
    sources = pathlib.Path(ziglang.__file__).parent / "lib/libc/mingw/libsrc"
    with tempfile.TemporaryDirectory() as tmp:
        for arch, (target, machine) in TARGETS.items():
            constants = set()
            for source in GUID_SOURCES:
                obj = pathlib.Path(tmp) / f"{arch}-{source}.obj"
                subprocess.run([sys.executable, "-m", "ziglang", "cc", "-target", f"{target}-windows-gnu",
                                "-O2", "-g0", "-c", str(sources / source), "-o", str(obj)], check=True)
                constants.update(coff_constants(obj.read_bytes(), machine))
            if len(constants) != 6015:
                raise RuntimeError(f"Unexpected audited GUID/property-key set in {arch}: {len(constants)}")
            binary = (args.out_dir / f"z3-5.5.0-windows-{arch}.exe").read_bytes()
            verify_excluded(binary, constants)
            print(f"{arch}: none of {len(constants)} nonzero GUID/property-key values from the six audited units occurs in the candidate")


if __name__ == "__main__":
    main()
