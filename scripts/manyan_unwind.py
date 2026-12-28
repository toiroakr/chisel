"""Reconstruct selected Ubuntu libgcc_eh.a sections in the pinned Linux Manyan images."""
import io
import struct

from elftools.elf.elffile import ELFFile

from manyan_startup import at, branch


X64 = {
    "unwind-dw2.o": {".text": 0x61f830, ".text.unlikely": 0x4056db, ".bss": 0x743880,
                     ".rodata": 0x66f7c0, ".rodata.cst8": 0x652c78},
    "unwind-dw2-fde-dip.o": {".text": 0x6233f0, ".text.unlikely": 0x40573d, ".text.exit": 0x405790,
                             ".bss": 0x7438c0, ".rodata": 0x66fb48, ".rodata.cst16": 0x653060},
    "unwind-c.o": {".text": 0x6266c0, ".text.unlikely": 0x405773, ".rodata": 0x66fb88},
}
ARM64 = {
    "unwind-dw2.o": {".text": 0x621cc0, ".bss": 0x75b480, ".rodata": 0x66c74c, ".rodata.cst16": 0x654120},
    "unwind-dw2-fde-dip.o": {".text": 0x6250f0, ".text.exit": 0x401630, ".bss": 0x75b4e8,
                             ".rodata": 0x66c868, ".rodata.cst8": 0x6540d8, ".rodata.cst16": 0x6542b0},
    "unwind-c.o": {".text": 0x628040},
}
X64_PLT = {"memcpy": 0x401050, "memmove": 0x401040, "strlen": 0x401260,
           "__strchrnul": 0x401110, "__mempcpy": 0x4011f0}
ARM64_PLT = {"memcpy": 0x400280, "memmove": 0x400270, "memset": 0x4002a0, "strlen": 0x4002b0}


def require(condition, label):
    if not condition:
        raise ValueError(f"Unexpected Linux Manyan unwind evidence: {label}")


def x64_fixup(data, offset, kind, pc, target):
    require(0 <= offset <= len(data) - 4 and data[offset:offset + 4] == bytes(4), "x64 field")
    if kind == 42:
        require(offset >= 3 and 0 < target < 1 << 31, "relaxed address")
        rex, op, modrm = data[offset - 3:offset]
        require(rex in (0x48, 0x4c) and op == 0x8b and modrm & 0xc7 == 5, "relaxed load")
        struct.pack_into("<BBBi", data, offset - 3, 0x48 | ((rex & 4) >> 2),
                         0xc7, 0xc0 | (modrm >> 3), target)
        return
    if kind == 4:
        require(offset > 0 and data[offset - 1] in (0xe8, 0xe9), "branch opcode")
    require(kind in (2, 4, 9) and -(1 << 31) <= target - pc < 1 << 31, "PC-relative field")
    struct.pack_into("<i", data, offset, target - pc)


def arm_word(word, kind, pc, target):
    require(pc % 4 == 0, "ARM64 alignment")
    if kind in (282, 283):
        require(word == (0x94000000 if kind == 283 else 0x14000000), "ARM64 branch")
        return branch(word, target - pc)
    if kind in (275, 311):
        pages = (target >> 12) - (pc >> 12)
        require(word & ~31 == 0x90000000 and -(1 << 20) <= pages < 1 << 20, "ADRP")
        return word | ((pages & 3) << 29) | (((pages >> 2) & 0x7ffff) << 5)
    scale, opcodes = {
        277: (1, (0x91000000,)), 278: (1, (0x39000000, 0x39400000)),
        286: (8, (0xfd400000,)), 299: (16, (0x3dc00000,)), 312: (8, (0xf9400000,)),
    }.get(kind, (1, ()))
    require(word & ~0x3ff in opcodes and target % scale == 0, "page offset")
    return word | ((target & 4095) // scale << 10)


def plt_slot(arm, address, stub):
    require(len(stub) == 16, "PLT entry")
    if not arm:
        require(stub[:6] == bytes.fromhex("f30f1efaff25"), "x64 PLT jump")
        return address + 10 + struct.unpack_from("<i", stub, 6)[0]
    page, load, add, jump = struct.unpack("<4I", stub)
    require(page & ~0x60ffffe0 == 0x90000010 and load & ~0x3ffc00 == 0xf9400211
            and add & ~0x3ffc00 == 0x91000210 and jump == 0xd61f0220, "ARM64 PLT jump")
    pages = ((page >> 5 & 0x7ffff) << 2) | (page >> 29 & 3)
    delta = (load >> 10 & 4095) * 8
    require(delta == (add >> 10 & 4095), "PLT slot")
    return (address & ~4095) + (((pages ^ 0x100000) - 0x100000) << 12) + delta


def definition(table, name):
    entry, = table.get_symbol_by_name(name) or ()
    require(isinstance(entry["st_shndx"], int), name)
    return entry["st_value"]


def indirections(image, symbols, arm):
    entries = ARM64_PLT if arm else X64_PLT
    for name, address in entries.items():
        slot = plt_slot(arm, address, at(image.get_section_by_name(".plt"), address, 16))
        rel, = [r for r in image.get_section_by_name(".rela.plt").iter_relocations() if r["r_offset"] == slot]
        require(rel["r_info_type"] == (1032 if arm else 37) and not rel["r_info_sym"]
                and rel["r_addend"] == definition(symbols, name), name)
    got = 0x6bfbf8 if arm else 0x6a7f10
    require(at(image.get_section_by_name(".got"), got, 8)
            == struct.pack("<Q", definition(symbols, "__pthread_key_create")), "GOT")
    return entries, got


def resolve(obj, layout, ref, kind, addend, symbols, entries, got):
    name = ref.name
    if kind in (9, 311, 312, 42):
        require(name == "__pthread_key_create" and addend == {9: -5, 42: -4}.get(kind, 0), "pthread key")
        return definition(symbols, name) if kind == 42 else got + addend
    if isinstance(ref["st_shndx"], int):
        section = obj.get_section(ref["st_shndx"]).name
        require(section in layout, section)
        return layout[section] + ref["st_value"] + addend
    require(ref["st_shndx"] == "SHN_UNDEF" and kind in (4, 282, 283)
            and addend == (-4 if kind == 4 else 0), name)
    if name in ("pthread_cond_wait", "pthread_cond_broadcast"):
        require(ref["st_info"]["bind"] == "STB_WEAK" and not symbols.get_symbol_by_name(name)
                and kind in (4, 283), name)
        return -4 if kind == 4 else None
    return (entries[name] if name in entries else definition(symbols, name)) + addend


def rebuild(obj, index, layout, symbols, arm, entries, got):
    section = obj.get_section(index)
    start = layout[section.name]
    data = bytearray(section.data())
    records = []
    for relocs in obj.iter_sections():
        if relocs["sh_info"] != index or relocs["sh_type"] not in ("SHT_REL", "SHT_RELA"):
            continue
        require(relocs["sh_type"] == "SHT_RELA" and obj.get_section(relocs["sh_link"]).name == ".symtab",
                "relocation table")
        records.extend(relocs.iter_relocations())
    end = 0
    table = obj.get_section_by_name(".symtab")
    for r in sorted(records, key=lambda rel: rel["r_offset"]):
        p, kind = r["r_offset"], r["r_info_type"]
        prefix = {4: 1, 42: 3}.get(kind, 0)
        require(end <= p - prefix and p + 4 <= len(data), "relocation bounds")
        end = p + 4
        ref = table.get_symbol(r["r_info_sym"])
        addr = resolve(obj, layout, ref, kind, r["r_addend"], symbols, entries, got)
        if arm:
            word, = struct.unpack_from("<I", data, p)
            if addr is None:
                require(word == 0x94000000, "unresolved weak call")
                word = 0xd503201f
            else:
                word = arm_word(word, kind, start + p, addr)
            struct.pack_into("<I", data, p, word)
        else:
            x64_fixup(data, p, kind, start + p, addr)
    return data, len(records)


def check_anchors(obj, index, symbols, base, kind):
    found = False
    for ref in obj.get_section_by_name(".symtab").iter_symbols():
        if ref["st_shndx"] != index or ref["st_info"]["type"] != kind or not ref["st_size"]:
            continue
        addresses = [sym["st_value"] for sym in symbols.get_symbol_by_name(ref.name) or ()
                     if sym["st_info"]["type"] == kind and sym["st_size"] == ref["st_size"]
                     and isinstance(sym["st_shndx"], int)]
        require(addresses.count(base + ref["st_value"]) == 1, ref.name)
        found |= len(addresses) == 1
    require(found, "missing unique section anchor")


def frame_entries(data):
    offset = 0
    while offset + 4 <= len(data):
        length, = struct.unpack_from("<I", data, offset)
        if not length:
            break
        end = offset + 4 + length
        require(length >= 4 and end <= len(data), "frame length")
        yield offset, data[offset:end]
        offset = end
    require(not any(data[offset:]), "frame terminator")


def linked_frames(image):
    section = image.get_section_by_name(".eh_frame")
    entries = dict(frame_entries(section.data()))
    frames = {}
    for offset, data in entries.items():
        back, = struct.unpack_from("<I", data, 4)
        if back == offset + 4:
            require(len(data) >= 16, "frame record")
            displacement, = struct.unpack_from("<i", data, 8)
            pc = section["sh_addr"] + offset + 8 + displacement
            require(pc not in frames, "duplicate frame address")
            frames[pc] = data[12:]
    return entries[0], frames


def check_frame_bytes(pc, original, linked):
    delta = {0x405785: -4, 0x625010: 4, 0x627630: -4, 0x6281e4: -4}.get(pc, 0)
    require(len(linked) - len(original) == delta
            and original + bytes(max(delta, 0)) == linked + bytes(max(-delta, 0)), "frame contents")


def check_frames(obj, layout, arm, cie, frames):
    entries = dict(frame_entries(obj.get_section_by_name(".eh_frame").data()))
    require(entries.pop(0) == cie, "common information entry")
    table = obj.get_section_by_name(".symtab")
    relocs = obj.get_section_by_name(".rela.eh_frame")
    require(relocs["sh_info"] == obj.get_section_index(".eh_frame")
            and relocs["sh_link"] == obj.get_section_index(".symtab"), "frame relocation table")
    for rel in relocs.iter_relocations():
        p = rel["r_offset"]
        ref = table.get_symbol(rel["r_info_sym"])
        require(rel["r_info_type"] == (261 if arm else 2) and ref["st_info"]["type"] == "STT_SECTION"
                and ref["st_value"] == 0 and p - 8 in entries, "frame relocation")
        target = obj.get_section(ref["st_shndx"])
        data = entries.pop(p - 8)
        require(len(data) >= 16 and data[4:12] == struct.pack("<II", p - 4, 0), "frame pointers")
        size, = struct.unpack_from("<I", data, 12)
        start = rel["r_addend"]
        require(target.name.startswith(".text") and target.name in layout
                and 0 <= start < start + size <= target["sh_size"], "frame range")
        pc = layout[target.name] + start
        require(pc in frames, "missing linked frame")
        check_frame_bytes(pc, data[12:], frames.pop(pc))
    require(not entries, "unrelocated frame")
    return relocs.num_relocations()


def check_finalizer(obj, image, layout, arm):
    output = image.get_section_by_name(".fini_array")
    slot = obj.get_section_by_name(".fini_array")
    require(output["sh_type"] == slot["sh_type"] == "SHT_FINI_ARRAY"
            and output["sh_size"] == 16 and slot.data() == bytes(8), "finalizer array")
    relocs = obj.get_section_by_name(".rela.fini_array")
    require(relocs["sh_info"] == obj.get_section_index(".fini_array")
            and relocs["sh_link"] == obj.get_section_index(".symtab"), "finalizer relocation table")
    rel, = relocs.iter_relocations()
    ref = obj.get_section_by_name(".symtab").get_symbol(rel["r_info_sym"])
    require(rel["r_offset"] == 0 and rel["r_info_type"] == (257 if arm else 1)
            and ref["st_info"]["type"] == "STT_SECTION" and ref["st_value"] == 0
            and ref["st_shndx"] == obj.get_section_index(".text.exit"), "finalizer relocation")
    address = layout[".text.exit"] + rel["r_addend"]
    require(address == definition(image.get_section_by_name(".symtab"), "release_registered_frames")
            and output.data()[8:] == struct.pack("<Q", address), "frame cleanup")


def verify_unwind(binary, members):
    image = ELFFile(io.BytesIO(binary))
    machine = image["e_machine"]
    require(machine in ("EM_AARCH64", "EM_X86_64") and image["e_type"] == "ET_EXEC", "image")
    arm = machine == "EM_AARCH64"
    layouts = ARM64 if arm else X64
    symbols = image.get_section_by_name(".symtab")
    entries, got = indirections(image, symbols, arm)
    seen = set()
    cie, frames = linked_frames(image)
    code_size = code_sites = table_sites = frame_sites = 0
    for member, payload in members:
        if member not in layouts:
            continue
        require(member not in seen, member)
        seen.add(member)
        obj = ELFFile(io.BytesIO(payload))
        require(obj["e_machine"] == machine and obj["e_type"] == "ET_REL", member)
        layout = layouts[member]
        sections = {s.name: i for i, s in enumerate(obj.iter_sections())
                    if s["sh_size"] and s.name.startswith((".text", ".rodata", ".bss"))}
        require(sections.keys() == layout.keys(), member)
        frame_sites += check_frames(obj, layout, arm, cie, frames)
        if member == "unwind-dw2-fde-dip.o":
            check_finalizer(obj, image, layout, arm)
        for name, index in sections.items():
            base = layout[name]
            data, sites = rebuild(obj, index, layout, symbols, arm, entries, got)
            if name.startswith(".text"):
                check_anchors(obj, index, symbols, base, "STT_FUNC")
                output = ".text"
                code_size += len(data)
                code_sites += sites
            elif name == ".bss":
                check_anchors(obj, index, symbols, base, "STT_OBJECT")
                output = ".bss"
                require(not sites and obj.get_section(index)["sh_type"] == "SHT_NOBITS", name)
            else:
                output = ".rodata"
                table_sites += sites
            target = image.get_section_by_name(output)
            require(target["sh_type"] == ("SHT_NOBITS" if output == ".bss" else "SHT_PROGBITS")
                    and at(target, base, len(data)) == data, member + name)
    require(seen == layouts.keys(), "archive members")
    require(frame_sites == (68 if arm else 96), "frame count")
    expected = (26956, 213, 0) if arm else (29876, 284, 251)
    require((code_size, code_sites, table_sites) == expected, "section totals")
