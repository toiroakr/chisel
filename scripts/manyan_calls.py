from collections import defaultdict
from hashlib import sha256
import io
import json
import struct

from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection


EXPECTED = {
    "EM_X86_64": "498ea3bd8023078a22b1345447f9d33f6410a2776903d7b6838b721413d384c5",
    "EM_AARCH64": "606fd9f8d4865ec1d97e13b905268cb76bce3f840775bc8664e7fdf70b760533",
}


def relocate(machine, original, address, changes):
    if not changes:
        return None
    code = bytearray(original)
    end = 0
    for offset, kind, addend, target in sorted(changes):
        delta = target + addend - address - offset
        if offset < end or offset + 4 > len(code):
            return None
        if machine == "EM_X86_64":
            if (kind != 4 or addend != -4 or not -(1 << 31) <= delta < (1 << 31)
                    or offset <= end or code[offset - 1] not in (0xe8, 0xe9)
                    or code[offset:offset + 4] != bytes(4)):
                return None
            struct.pack_into("<i", code, offset, delta)
        elif machine == "EM_AARCH64":
            opcode = {282: 0x14000000, 283: 0x94000000}.get(kind)
            if (addend or address % 4 or offset % 4 or delta % 4 or not -(1 << 27) <= delta < (1 << 27)
                    or struct.unpack_from("<I", code, offset)[0] != opcode):
                return None
            struct.pack_into("<I", code, offset, opcode | ((delta // 4) & 0x3ffffff))
        else:
            return None
        end = offset + 4
    return bytes(code)


def code_section(elf, symbol):
    index = symbol["st_shndx"]
    if not isinstance(index, int):
        return False
    section = elf.get_section(index)
    start = symbol["st_value"] - section["sh_addr"]
    return (section["sh_type"] == "SHT_PROGBITS" and section["sh_flags"] & 6 == 6
            and 0 <= start < section["sh_size"] and start + symbol["st_size"] <= section["sh_size"])


def branches(obj, symbol, targets):
    table = obj.get_section_by_name(".symtab")
    branch_types = {"EM_X86_64": (4,), "EM_AARCH64": (282, 283)}[obj["e_machine"]]
    changes = []
    bindings = ("STB_GLOBAL", "STB_WEAK")
    for section in obj.iter_sections():
        if not isinstance(section, RelocationSection) or section["sh_info"] != symbol["st_shndx"]:
            continue
        if not section.is_RELA() or obj.get_section(section["sh_link"]).name != ".symtab":
            return
        for rel in section.iter_relocations():
            offset = rel["r_offset"] - symbol["st_value"]
            width = 4 if rel["r_info_type"] in branch_types else 8
            if offset + width <= 0 or offset >= symbol["st_size"]:
                continue
            if offset < 0:
                return
            ref = table.get_symbol(rel["r_info_sym"])
            found = targets.get(ref.name, [])
            if (not ref.name or ref["st_info"]["bind"] not in bindings or len(found) != 1
                    or found[0] is None):
                return
            changes.append((offset, rel["r_info_type"], rel["r_addend"], found[0], ref.name))
    return changes


def branch_summary(records):
    canonical = json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    return {
        "recordsSha256": sha256(canonical).hexdigest(),
        "symbolMatches": len(records),
        "functionStarts": len({row["address"] for row in records}),
        "branchSites": len({row["address"] + offset for row in records for offset, *_ in row["relocs"]}),
    }


def observations(executable, objects, members, linked, markers):
    elf = ELFFile(io.BytesIO(executable))
    machine = elf["e_machine"]
    if machine not in EXPECTED or elf["e_type"] != "ET_EXEC":
        raise ValueError("Unsupported Linux runtime image")
    targets = defaultdict(list)
    functions = defaultdict(list)
    for sym in elf.get_section_by_name(".symtab").iter_symbols():
        if not isinstance(sym["st_shndx"], int):
            continue
        function = sym["st_info"]["type"] == "STT_FUNC" and code_section(elf, sym)
        external = sym["st_info"]["bind"] in ("STB_GLOBAL", "STB_WEAK")
        targets[sym.name].append(sym["st_value"] if function and external else None)
        if function:
            functions["STT_FUNC", sym.name, sym["st_size"]].append(sym)

    results = []
    for key, data in objects.items():
        _, name, size = key
        if len(members[key]) != 1 or len(linked[key]) != 1 or len(functions[key]) != 1:
            continue
        (library, member, source, original, _), = members[key]
        (context, actual), = linked[key]
        matching = {source, member} & markers
        if not matching or (context is not None and context not in matching):
            continue
        obj = ELFFile(io.BytesIO(data))
        if obj["e_type"] != "ET_REL" or obj["e_machine"] != machine:
            raise ValueError("Unexpected runtime object")
        symbol, = [s for s in obj.get_section_by_name(".symtab").get_symbol_by_name(name)
                   if s["st_info"]["type"] == "STT_FUNC" and s["st_size"] == size and code_section(obj, s)]
        target, = functions[key]
        address = target["st_value"]
        section = elf.get_section(target["st_shndx"])
        offset = section["sh_offset"] + address - section["sh_addr"]
        changes = branches(obj, symbol, targets)
        if not changes:
            continue
        rebuilt = relocate(machine, original, address, [r[:4] for r in changes])
        if rebuilt != actual:
            continue
        results.append(dict(lib=library, member=member, source=source, name=name, context=context,
                            address=address, offset=offset, size=size, sha256=sha256(actual).hexdigest(),
                            original=sha256(original).hexdigest(), relocs=[[p, k, n, t] for p, k, _, t, n in changes]))
    results.sort(key=lambda row: (row["address"], row["name"]))
    summary = branch_summary(results)
    digest = summary["recordsSha256"]
    if digest != EXPECTED[machine]:
        raise ValueError(f"Unexpected Linux branch observations: {len(results)} records, {digest}")
    return {"executableSha256": sha256(executable).hexdigest(), "recordsSha256": digest, "records": results}, summary
