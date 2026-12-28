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


TLS_EXPECTED = {
    "EM_X86_64": "61bd9d8c9df16c01fb76ffea7f5712d64d7e12474be3a7ed25dd640781ff142c",
    "EM_AARCH64": "1d528e66050eec97fce6ea2550ac5cd529a4803b50f043b5521fbdc568ed23ee",
}
TLS_TYPES = {"EM_X86_64": (22,), "EM_AARCH64": (541, 542)}


def thread_offsets(elf):
    segments = [p for p in elf.iter_segments() if p["p_type"] == "PT_TLS"]
    if len(segments) != 1:
        raise ValueError("Expected one TLS segment")
    segment, = segments
    base, length = segment["p_vaddr"], segment["p_memsz"]
    if (length, segment["p_align"], base % 8) != (120, 8, 0) or segment["p_filesz"] > length:
        raise ValueError("Unexpected TLS layout")
    bias = -length if elf["e_machine"] == "EM_X86_64" else 16
    offsets = defaultdict(list)
    for sym in elf.get_section_by_name(".symtab").iter_symbols():
        if not isinstance(sym["st_shndx"], int):
            continue
        offset = None
        if sym["st_info"]["type"] == "STT_TLS" and sym["st_info"]["bind"] == "STB_GLOBAL":
            section = elf.get_section(sym["st_shndx"])
            start = section["sh_addr"] - base
            value = sym["st_value"]
            if (section["sh_flags"] & 0x402 != 0x402 or section["sh_type"] not in ("SHT_PROGBITS", "SHT_NOBITS")
                    or not 0 <= start <= value < value + sym["st_size"] <= start + section["sh_size"] <= length):
                raise ValueError("Unexpected TLS definition")
            offset = value + bias
        offsets[sym.name].append(offset)
    return offsets


def relax_tls(machine, original, address, changes):
    if not any(r[1] in TLS_TYPES[machine] for r in changes):
        return None
    code = bytearray(original)
    calls = []
    end = 0
    pending = iter(sorted(changes))
    for offset, kind, addend, target, name in pending:
        if offset < end or offset + 4 > len(code):
            return None
        if machine == "EM_X86_64" and kind == 22:
            if (offset - 3 < end or addend != -4 or not -(1 << 31) <= target < 0
                    or code[offset:offset + 4] != bytes(4)):
                return None
            rex, opcode, modrm = code[offset - 3:offset]
            if rex not in (0x48, 0x4c) or opcode != 0x8b or modrm & 0xc7 != 5:
                return None
            struct.pack_into("<BBBi", code, offset - 3, 0x48 | ((rex & 4) >> 2), 0xc7,
                             0xc0 | (modrm >> 3), target)
        elif machine == "EM_AARCH64" and kind == 541:
            if (address % 4 or offset % 4 or addend or not 0 <= target < 1 << 32
                    or offset + 8 > len(code)
                    or next(pending, None) != (offset + 4, 542, 0, target, name)):
                return None
            page, load = struct.unpack_from("<II", code, offset)
            reg = page & 31
            if reg == 31 or page != 0x90000000 | reg or load != 0xf9400000 | reg << 5 | reg:
                return None
            struct.pack_into("<II", code, offset, 0xd2a00000 | target >> 16 << 5 | reg,
                             0xf2800000 | (target & 0xffff) << 5 | reg)
            offset += 4
        else:
            if machine == "EM_X86_64" and offset <= end:
                return None
            calls.append((offset, kind, addend, target))
        end = offset + 4
    return relocate(machine, code, address, calls) if calls else bytes(code)


def system_targets(image):
    from manyan_unwind import indirections

    table = image.get_section_by_name(".symtab")
    stubs, _ = indirections(image, table, image["e_machine"] == "EM_AARCH64")
    targets = {}
    for sym in table.iter_symbols():
        if not isinstance(sym["st_shndx"], int):
            continue
        kind = "STT_LOOS" if sym.name in stubs else "STT_FUNC"
        valid = (sym["st_info"]["type"] == kind and sym["st_info"]["bind"] in ("STB_GLOBAL", "STB_WEAK")
                 and code_section(image, sym))
        targets[sym.name] = stubs.get(sym.name, sym["st_value"]) if valid and sym.name not in targets else None
    return targets, thread_offsets(image)


def system_relocations(obj, index, targets, tls, layout):
    machine = obj["e_machine"]
    for section in obj.iter_sections():
        if not isinstance(section, RelocationSection) or section["sh_info"] != index:
            continue
        table = obj.get_section(section["sh_link"])
        if not section.is_RELA() or table.name != ".symtab":
            raise ValueError("Unexpected Linux system relocation table")
        for rel in section.iter_relocations():
            kind = rel["r_info_type"]
            ref = table.get_symbol(rel["r_info_sym"])
            target = None
            if kind in TLS_TYPES[machine]:
                values = tls.get(ref.name, [])
                if (len(values) != 1 or values[0] is None or ref["st_info"]["type"] != "STT_TLS"
                        or ref["st_info"]["bind"] != "STB_GLOBAL"):
                    raise ValueError("Ambiguous Linux system TLS symbol")
                target = values[0]
            elif kind in ((4,) if machine == "EM_X86_64" else (282, 283)):
                target = targets.get(ref.name)
                if not ref.name or target is None or ref["st_info"]["bind"] not in ("STB_GLOBAL", "STB_WEAK"):
                    raise ValueError("Ambiguous Linux system branch target")
            elif isinstance(ref["st_shndx"], int):
                source = obj.get_section(ref["st_shndx"])
                if source["sh_flags"] & 4:
                    location = layout.get(source.name)
                    if (not location or location[1] != source["sh_size"] or ref["st_value"]
                            or ref["st_info"]["type"] != "STT_SECTION"):
                        raise ValueError("Unknown Linux system code reference")
                    target = location[0]
                    displacement = rel["r_addend"] + (4 if machine == "EM_X86_64" else 0)
                    if not 0 <= displacement < location[1]:
                        raise ValueError("Linux system reference outside code section")
            yield rel["r_offset"], kind, rel["r_addend"], target, ref.name


def check_system_code(machine, original, linked, address, relocations):
    from manyan_unwind import arm_word

    x64 = machine == "EM_X86_64"
    if len(original) != len(linked) or (not x64 and (len(original) % 4 or address % 4)):
        raise ValueError("Invalid Linux system section layout")
    expected = bytearray(original)
    changes = []
    end = 0
    for offset, kind, addend, target, name in sorted(relocations, key=lambda r: r[0]):
        prefix = {4: 1, 22: 3}.get(kind, 0) if x64 else 0
        if x64 and kind == 2 and target is not None:
            prefix = 1 if offset and original[offset - 1] == 0xe9 else 2
        if offset - prefix < end or offset + 4 > len(original) or (not x64 and offset % 4):
            raise ValueError("Invalid Linux system relocation extent")
        end = offset + 4
        if x64 and kind == 2 and target is not None:
            delta = target + addend - address - offset
            if (original[offset - prefix:offset] not in (b"\xe9", b"\x0f\x84")
                    or original[offset:end] != bytes(4) or addend != -4 or not -(1 << 31) <= delta < 1 << 31):
                raise ValueError("Unexpected Linux system cold branch")
            struct.pack_into("<i", expected, offset, delta)
            continue
        if not x64 and kind in (275, 277) and target is not None:
            word = struct.unpack_from("<I", original, offset)[0]
            struct.pack_into("<I", expected, offset, arm_word(word, kind, address + offset, target + addend))
            continue
        if target is not None:
            changes.append((offset, kind, addend, target, name))
            continue
        if x64:
            mask = {2: 0xffffffff}.get(kind)
        else:
            mask = {275: 0x60ffffe0, 311: 0x60ffffe0, 277: 0x3ffc00, 286: 0x3ffc00, 312: 0x3ffc00}.get(kind)
        if mask is None or struct.unpack_from("<I", original, offset)[0] & mask:
            raise ValueError("Unexpected Linux system address field")
        value = struct.unpack_from("<I", linked, offset)[0] & mask
        struct.pack_into("<I", expected, offset, struct.unpack_from("<I", original, offset)[0] | value)
    if any(r[1] in TLS_TYPES[machine] for r in changes):
        expected = relax_tls(machine, expected, address, changes)
    elif changes:
        expected = relocate(machine, expected, address, [r[:4] for r in changes])
    if expected != linked:
        raise ValueError("Linux system code differs from linked text")


def branches(obj, symbol, targets, tls=None):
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
            if rel["r_info_type"] in TLS_TYPES[obj["e_machine"]]:
                if tls is None or ref["st_info"]["type"] != "STT_TLS" or ref["st_info"]["bind"] != "STB_GLOBAL":
                    return
                found = tls.get(ref.name, [])
            else:
                found = targets.get(ref.name, [])
            if (not ref.name or ref["st_info"]["bind"] not in bindings or len(found) != 1
                    or found[0] is None):
                return
            changes.append((offset, rel["r_info_type"], rel["r_addend"], found[0], ref.name))
    return changes


def branch_summary(records, *, sites="branchSites"):
    canonical = json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    return {
        "recordsSha256": sha256(canonical).hexdigest(),
        "symbolMatches": len(records),
        "functionStarts": len({row["address"] for row in records}),
        sites: len({row["address"] + offset for row in records for offset, *_ in row["relocs"]}),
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

    tls = thread_offsets(elf)
    results = []
    relaxed = []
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
        changes = branches(obj, symbol, targets, tls)
        if not changes:
            continue
        has_tls = any(r[1] in TLS_TYPES[machine] for r in changes)
        rebuilt = (relax_tls(machine, original, address, changes) if has_tls else
                   relocate(machine, original, address, [r[:4] for r in changes]))
        if rebuilt != actual:
            continue
        output = relaxed if has_tls else results
        output.append(dict(lib=library, member=member, source=source, name=name, context=context,
                            address=address, offset=offset, size=size, sha256=sha256(actual).hexdigest(),
                            original=sha256(original).hexdigest(), relocs=[[p, k, n, t] for p, k, _, t, n in changes]))
    results.sort(key=lambda row: (row["address"], row["name"]))
    summary = branch_summary(results)
    digest = summary["recordsSha256"]
    if digest != EXPECTED[machine]:
        raise ValueError(f"Unexpected Linux branch observations: {len(results)} records, {digest}")
    relaxed.sort(key=lambda row: (row["address"], row["name"]))
    tls_summary = branch_summary(relaxed, sites="relocationSites")
    if tls_summary["recordsSha256"] != TLS_EXPECTED[machine]:
        raise ValueError("Unexpected Linux thread-local storage observations")
    return {"executableSha256": sha256(executable).hexdigest(), "recordsSha256": digest,
            "records": results, "tlsRecords": relaxed}, summary, tls_summary
