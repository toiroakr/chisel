"""Check Windows candidates for GUID, property-key and format-ID byte patterns.

Recompile the reviewed MinGW sources for both targets. Require
relocation-free constant objects and reject a complete nonzero value
or format identifier in the pinned executable.
This test cannot rule out transformed values or determine license terms.
"""
import argparse
import hashlib
import json
import pathlib
import struct
import subprocess
import sys
import tempfile


Z3_GUID_SOURCES = {
    "amstrmid.c": "d0196be5595996be75af22bff98ec7064fcd93cd2291cc8320caa68eb1cc3de9",
    "uuid.c": "139e96c615e802fa10e3f044bc12c986cd56c9c85b67fe89220737f42c7ad7e8",
    "strmiids.c": "9395077d5627f466841414af3567617e9c4f6297dea08a87d5e8b7c8d0777519",
    "dxguid.c": "30aba28d7a950221506375fb08d7d23afae314390dd201070288797d4d00e481",
    "wia-uuid.c": "e7f097c6a69153410c622e3c4176dfa88b8377c0e814e56579b7e015aefc2b7c",
    "wmcodecdspuuid.c": "cb730b92932ca04ec905f40fb88e448dc6d619e85db302e57bed2f0a490a13d0",
    "dmoguids.c": "fccf40f86e9b8b47b9c98a4697a12fbd52b66272affbdac95406a4bbeeffd30d",
    "dxva-uuid.c": "f811515c4b9fbd89dcc3b41a61f6b19a1a3ce1f0fb328e6bdb0cab93e2232372",
    "ksuser.c": "46bb34b6a1606864fbd5873eb1471d1a4641de897a143006aa84f29a80c77e45",
    "msxml2.c": "64028645fb6a19ab7f4fb821142a1167c11f246cdc00eb533ac47c1e632fa2be",
    "msxml6.c": "b11257d9910ba0a5becad2531099cc8e50996241085697468397ceefdd8e3391",
    "wbemuuid.c": "33a16be0513f32ba5fb4a5ab710f5fa34e97fc8b3e70ff7a340003e76391d5da",
}
Z3_LIBSRC_EXTRA = frozenset("""
activeds-uuid.c ativscp-uuid.c atsmedia-uuid.c bits.c bth-uuid.c cguid-uuid.c comcat-uuid.c
ctxtcall-uuid.c devguid.c docobj-uuid.c exdisp-uuid.c extras-uuid.c fwp-uuid.c hlguids-uuid.c
hlink-uuid.c locationapi.c mfuuid.c mlang-uuid.c msctf-uuid.c mshtmhst-uuid.c mshtml-uuid.c
msxml-uuid.c netcfg-uuid.c netcon-uuid.c ntddkbd-uuid.c ntddmou-uuid.c ntddpar-uuid.c
ntddscsi-uuid.c ntddser-uuid.c ntddstor-uuid.c ntddvdeo-uuid.c oaidl-uuid.c objidl-uuid.c
objsafe-uuid.c ocidl-uuid.c oleacc-uuid.c olectlid-uuid.c oleidl-uuid.c portabledeviceguids.c
power-uuid.c powrprof-uuid.c sapi.c sensorsapi.c shell32.c taskschd.c uianimation-uuid.c
usbcamdi-uuid.c usbiodef-uuid.c vds-uuid.c virtdisk-uuid.c vss-uuid.c windowscodecs.c
""".split())
Z3_LIBSRC_SHA256 = "4b6aba8d3b789bd2a03780dc4ece58bab97de08ba9b1262a19e5645ac4e1ad67"
Z3_FORMAT_IDS_SHA256 = "ebdb39589e1ed1d121fae7e0a05975add9fd04c2204145432c8302ee53fcee3a"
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
    return check_format_ids(binary, constants, FORMAT_IDS_SHA256)


def verify_z3_exclusions(binary, constants):
    return check_format_ids(binary, constants, Z3_FORMAT_IDS_SHA256)


def check_format_ids(binary, constants, expected):
    fmtids = verify_excluded(binary, constants)
    if hashlib.sha256(b"".join(sorted(fmtids))).hexdigest() != expected:
        raise RuntimeError("Unexpected property format IDs")
    return len(fmtids)


def constant_digest(values):
    encoded = b"".join(bytes([len(value)]) + value for value in sorted(values))
    return hashlib.sha256(encoded).hexdigest()


def libsrc_digest(units):
    pins = {name: constant_digest(values) for name, values in units.items()}
    return hashlib.sha256(json.dumps(pins, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def extra_constants(units):
    if libsrc_digest(units) != Z3_LIBSRC_SHA256:
        raise RuntimeError("Unexpected Z3 libsrc constant inventory")
    return set().union(*units.values())


def z3_constants(units):
    if units.keys() != Z3_GUID_SOURCES.keys():
        raise RuntimeError("Unexpected Z3 GUID sources")
    for source, values in units.items():
        if constant_digest(values) != Z3_GUID_SOURCES[source]:
            raise RuntimeError(f"Z3 GUID constants changed for {source}")
    constants = set().union(*units.values())
    if len(constants) != 6548:
        raise RuntimeError(f"Unexpected audited GUID/property-key set: {len(constants)}")
    return constants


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
            units = {}
            for source in (*Z3_GUID_SOURCES, *sorted(Z3_LIBSRC_EXTRA)):
                obj = pathlib.Path(tmp) / f"{arch}-{source}.obj"
                subprocess.run([sys.executable, "-m", "ziglang", "cc", "-target", f"{target}-windows-gnu",
                                "-O2", "-g0", "-c", str(sources / source), "-o", str(obj)], check=True)
                units[source] = coff_constants(obj.read_bytes(), machine)
            extra = extra_constants({name: units.pop(name) for name in Z3_LIBSRC_EXTRA})
            constants = z3_constants(units)
            binary = (args.out_dir / f"z3-5.5.0-windows-{arch}.exe").read_bytes()
            verify_reviewed_exclusions(binary, constants)
            constants.update(extra)
            count = verify_z3_exclusions(binary, constants)
            print(f"{arch}: checked {len(constants)} GUID/property-key values and {count} format IDs")


if __name__ == "__main__":
    main()
