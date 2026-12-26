import hashlib
import io
import json
import sys
from collections import defaultdict


def literal(data, offset, width):
    if width not in (1, 4) or offset < 0 or offset % width:
        raise ValueError("Invalid string offset or width")
    for start in range(offset, len(data) - width + 1, width):
        if data[start:start + width] == bytes(width):
            return data[offset:start + width]
    raise ValueError("Unterminated relocation literal")


def check_slot(index, size, used):
    if index < 0 or index + 8 > size or index % 8 or index in used:
        raise ValueError("Invalid or repeated absolute relocation")


def check_storage(segment, start, size, zero):
    base = segment["p_vaddr"]
    split = base + segment["p_filesz"]
    lower, upper = (split, base + segment["p_memsz"]) if zero else (base, split)
    if size <= 0 or not lower <= start <= upper - size:
        raise ValueError("Object outside its segment storage")


def unique(symbols, symbol):
    matches = [item for item in symbols[symbol.name]
               if symbol["st_size"] in (0, item["st_size"])
               and symbol["st_info"]["type"] in ("STT_NOTYPE", item["st_info"]["type"])]
    if len(matches) != 1:
        raise ValueError(f"Missing or ambiguous output symbol: {symbol.name}")
    return matches[0]


def reference(obj, symbols, outputs, rodata, target, addend, address):
    if target.name:
        if unique(outputs, target)["st_value"] + addend != address:
            raise ValueError("Different named pointer")
        return "symbol"
    if target["st_info"]["type"] != "STT_SECTION" or target["st_value"]:
        raise ValueError("Invalid section reference")
    index = target["st_shndx"]
    section = obj.get_section(index)
    if section.name.startswith(".rodata"):
        chunk = section.data()
        if section.name != ".rodata":
            chunk = literal(chunk, addend, section["sh_entsize"])
        elif addend:
            raise ValueError("Unexpected read-only block offset")
        start = address - rodata["sh_addr"]
        if start < 0 or not chunk or rodata.data()[start:start + len(chunk)] != chunk:
            raise ValueError("Different pointed-to bytes")
        return "literal"
    source, = [s for s in symbols if s["st_shndx"] == index and s["st_size"] and s["st_value"] == addend]
    if unique(outputs, source)["st_value"] != address:
        raise ValueError("Different section-relative pointer")
    return "section"


def compare_bytes(arch, obj, symbols, outputs, rodata, symbol, source, final):
    start = symbol["st_value"]
    original = bytearray(source.data()[start:start + len(final)])
    slots = {}
    for section in obj.iter_sections():
        if section["sh_type"] not in ("SHT_REL", "SHT_RELA") or section["sh_info"] != symbol["st_shndx"]:
            continue
        if section["sh_type"] != "SHT_RELA":
            raise ValueError("Implicit relocation addend")
        table = obj.get_section(section["sh_link"])
        for relocation in section.iter_relocations():
            pos = relocation["r_offset"] - start
            if pos <= -8 or pos >= len(final):
                continue
            check_slot(pos, len(final), slots)
            if relocation["r_info_type"] != {"amd64": 1, "arm64": 257}[arch]:
                raise ValueError("Expected an absolute 64-bit relocation")
            slot = final[pos:pos + 8]
            target = table.get_symbol(relocation["r_info_sym"])
            slots[pos] = reference(obj, symbols, outputs, rodata, target,
                                   relocation["r_addend"], int.from_bytes(slot, "little"))
            original[pos:pos + 8] = slot
    if original != final:
        raise ValueError("Unexpected non-relocated data")
    return sorted(slots.items())


def inspect_member(arch, obj, exe, outputs):
    symbols = list(obj.get_section_by_name(".symtab").iter_symbols())
    rows = []
    for symbol in symbols:
        size = symbol["st_size"]
        if not size or not isinstance(symbol["st_shndx"], int):
            continue
        if symbol["st_info"]["type"] not in ("STT_OBJECT", "STT_TLS"):
            raise ValueError("Unexpected data member symbol")
        source = obj.get_section(symbol["st_shndx"])
        result = unique(outputs, symbol)
        dest = exe.get_section(result["st_shndx"])
        tls = symbol["st_info"]["type"] == "STT_TLS"
        zero = source["sh_type"] == "SHT_NOBITS"
        if any(bool(s["sh_flags"] & 0x400) != tls or not s["sh_flags"] & 2 for s in (source, dest)):
            raise ValueError("Unexpected data section flags")
        if source["sh_type"] != dest["sh_type"] or not zero and source["sh_type"] != "SHT_PROGBITS":
            raise ValueError("Unexpected data section type")
        kind = "PT_TLS" if tls else "PT_LOAD"
        segment, = [s for s in exe.iter_segments() if s["p_type"] == kind and s.section_in_segment(dest)]
        address = result["st_value"] + (segment["p_vaddr"] if tls else 0)
        offset = address - dest["sh_addr"]
        check_storage(segment, address, size, zero)
        if not (0 <= offset <= dest["sh_size"] - size and 0 <= symbol["st_value"] <= source["sh_size"] - size):
            raise ValueError("Data symbol outside its section")
        row = dict(symbol=symbol.name, address=address, size=size, tls=tls, zero=zero)
        if not zero:
            data = dest.data()[offset:offset + size]
            row["slots"] = compare_bytes(arch, obj, symbols, outputs, exe.get_section_by_name(".rodata"),
                                         symbol, source, data)
            row["sha256"] = hashlib.sha256(data).hexdigest()
        rows.append(row)
    if not rows:
        raise ValueError("Empty data member")
    return rows


def inventory(arch, work, report, ar_members):
    from elftools.elf.elffile import ELFFile

    exe = ELFFile(io.BytesIO((work / "manyan").read_bytes()))
    outputs = defaultdict(list)
    for symbol in exe.get_section_by_name(".symtab").iter_symbols():
        if symbol.name and symbol["st_size"]:
            outputs[symbol.name].append(symbol)
    covered = {(row["archive"], row["member"]) for row in report["linkedText"] + report["matchingObjects"]}
    rows = {}
    for archive, selected in report["selectedMembers"].items():
        remaining = {name for name in selected if (archive, name) not in covered}
        if not remaining:
            continue
        for name, data in ar_members((work / archive).read_bytes()):
            if name not in remaining:
                continue
            if hashlib.sha256(data).hexdigest() != selected[name]:
                raise ValueError("Static data member changed")
            rows[archive + "/" + name] = inspect_member(arch, ELFFile(io.BytesIO(data)), exe, outputs)
            remaining.remove(name)
        if remaining:
            raise ValueError("Missing static data members")
    if len(rows) != 22:
        raise ValueError("Unexpected static data member count")
    return rows


DIGESTS = {
    "amd64": "19f689b09e7d153c2f71131430acf7a8c6327be4b6ccf4892f3cf565eb8ab780",
    "arm64": "8fc03374130fcf328d4e347799d946ec95452f38445e0bc6527ed5deab67b569",
}


def verify(arch, work, report, ar_members):
    rows = inventory(arch, work, report, ar_members)
    data = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    digest = hashlib.sha256(data).hexdigest()
    if digest != DIGESTS[arch]:
        raise ValueError("Unexpected static data inventory")
    print(f"Verified {len(rows)} static data members on {arch}: {digest}", file=sys.stderr)
