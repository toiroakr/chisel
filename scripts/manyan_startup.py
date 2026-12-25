import io
import struct

from elftools.elf.elffile import ELFFile


STARTUP = {"crt1.o", "crti.o", "crtn.o", "crtbeginT.o"}
GOT = {
    "_ITM_deregisterTMCloneTable": 0x6bfe40,
    "_ITM_registerTMCloneTable": 0x6bfd70,
    "__deregister_frame_info": 0x6bfd50,
    "__register_frame_info": 0x6bffa0,
}


def require(condition, label):
    if not condition:
        raise ValueError(f"Unexpected Linux Manyan startup evidence: {label}")


def symbols(elf):
    return {s.name: s["st_value"] for s in elf.get_section_by_name(".symtab").iter_symbols() if s.name}


def at(section, address, size):
    offset = address - section["sh_addr"]
    require(0 <= offset <= section["sh_size"] - size, section.name)
    return section.data()[offset:offset + size]


def branch(word, delta):
    require(word in (0x14000000, 0x94000000) and delta % 4 == 0 and -(1 << 27) <= delta < 1 << 27,
            "branch displacement")
    return word | ((delta // 4) & 0x3ffffff)


def arm_fixup(word, kind, target, pc):
    if kind in (275, 311):
        pages = ((target >> 12) - (pc >> 12)) & 0x1fffff
        return word | ((pages & 3) << 29) | ((pages >> 2) << 5)
    if kind in (277, 278, 312):
        scale = 8 if kind == 312 else 1
        require(target % scale == 0, "GOT alignment")
        return word | (((target & 4095) // scale) << 10)
    require(kind == 283, f"ARM64 relocation {kind}")
    return branch(word, target - pc)


def compare_gcc(elf, obj, values, arm):
    start = values["deregister_tm_clones"]
    text = bytearray(obj.get_section_by_name(".text").data())
    offsets = symbols(obj)
    for name in ("deregister_tm_clones", "register_tm_clones", "__do_global_dtors_aux", "frame_dummy"):
        require(values[name] == start + offsets[name], name)
    for name, table in (("frame_dummy", "init_array"), ("__do_global_dtors_aux", "fini_array")):
        position = values[f"__{name.lstrip('_')}_{table}_entry"]
        require(at(elf.get_section_by_name("." + table), position, 8) == struct.pack("<Q", values[name]), table)
    frame = 0x66c8c0 if arm else values["__EH_FRAME_BEGIN__"]
    if arm:
        delta, size = struct.unpack("<iI", at(elf.get_section_by_name(".eh_frame"), frame + 8, 8))
        require(frame + 8 + delta == start and size == 48, "first frame description")
    targets = dict(values, _ITM_registerTMCloneTable=0, _ITM_deregisterTMCloneTable=0)
    targets.update({".tm_clone_table": values["__TMC_END__"], ".bss": values["completed.1"], ".eh_frame": frame})
    relocs = obj.get_section_by_name(".rela.text")
    require(relocs.num_relocations() == (27 if arm else 17), "GCC relocation count")
    table = obj.get_section(relocs["sh_link"])
    for record in relocs.iter_relocations():
        offset, kind = record["r_offset"], record["r_info_type"]
        symbol = table.get_symbol(record["r_info_sym"])
        name = symbol.name or obj.get_section(symbol["st_shndx"]).name
        target = targets[name] + record["r_addend"]
        pc = start + offset
        word, = struct.unpack_from("<I", text, offset)
        if arm:
            if kind in (311, 312):
                slot = GOT[name]
                require(at(elf.get_section_by_name(".got"), slot, 8) == struct.pack("<Q", target), name)
                target = slot
            word = arm_fixup(word, kind, target, pc)
        else:
            require(kind in (2, 4, 10, 11) and word == 0, f"x64 relocation {kind}")
            word = target - pc if kind in (2, 4) else target
        struct.pack_into("<I", text, offset, word & 0xffffffff)
    section = elf.get_section_by_name(".text")
    require(text == at(section, start, len(text)) and section.data().count(text) == 1, "crtbeginT.o")


def compare_weak_call(elf, obj, start):
    slot = 0x6bffc8
    require(at(elf.get_section_by_name(".got"), slot, 8) == bytes(8), "__gmon_start__")
    text = bytearray(obj.get_section_by_name(".text").data())
    relocations = obj.get_section_by_name(".rela.text")
    table = obj.get_section(relocations["sh_link"])
    entries = [(r["r_offset"], r["r_info_type"], table.get_symbol(r["r_info_sym"]).name, r["r_addend"])
               for r in relocations.iter_relocations()]
    require(entries == [(0, 311, "__gmon_start__", 0), (4, 312, "__gmon_start__", 0),
                        (12, 282, "__gmon_start__", 0)], "weak relocations")
    for offset, kind in ((0, 311), (4, 312)):
        word, = struct.unpack_from("<I", text, offset)
        struct.pack_into("<I", text, offset, arm_fixup(word, kind, slot, start + offset))
    require(text[12:16] == bytes.fromhex("00000014"), "weak branch")
    text[12:16] = bytes.fromhex("1f2003d5")
    require(at(elf.get_section_by_name(".text"), start, len(text)) == text, "call_weak_fn")


def compare_glibc(elf, objects, values, arm):
    entry = objects["crt1.o"]
    start = values["_start"]
    require(start == elf["e_entry"], "_start")
    require(values["_dl_relocate_static_pie"] == start + symbols(entry)["_dl_relocate_static_pie"], "stub")
    constant = entry.get_section_by_name(".rodata.cst4").data()
    require(at(elf.get_section_by_name(".rodata"), values["_IO_stdin_used"], 4)
            == constant == struct.pack("<I", 0x20001), "_IO_stdin_used")
    text = bytearray(entry.get_section_by_name(".text").data())
    sections = {}
    for name in (".init", ".fini"):
        require(elf.get_section_by_name(name)["sh_addr"] == values["_" + name[1:]], name)
        sections[name] = bytearray(b"".join(objects[key].get_section_by_name(name).data()
                                            for key in ("crti.o", "crtn.o")))
    init = sections[".init"]
    if arm:
        compare_weak_call(elf, objects["crti.o"], values["call_weak_fn"])
        require(values["__wrap_main"] == start + 52 and start >> 12 == (start + 52) >> 12, "__wrap_main")
        require(text[28:36] == struct.pack("<II", 0x90000000, 0x91000000), "page address")
        struct.pack_into("<I", text, 32, 0x91000000 | (((start + 52) & 4095) << 10))
        for code, base, offset, symbol in ((text, start, 44, "__libc_start_main"), (text, start, 48, "abort"),
                                           (text, start, 56, "main"), (init, values["_init"], 12, "call_weak_fn")):
            word, = struct.unpack_from("<I", code, offset)
            struct.pack_into("<I", code, offset, branch(word, values[symbol] - base - offset))
    else:
        require(text[24:38].hex() == "488b3d00000000ff1500000000f4" and init[8:15].hex() == "488b0500000000",
                "x64 relaxation inputs")
        text[24:31] = bytes.fromhex("48c7c7") + struct.pack("<I", values["main"])
        text[31:37] = bytes.fromhex("67e8") + struct.pack("<i", values["__libc_start_main"] - start - 37)
        init[8:15] = bytes.fromhex("48c7c000000000")
    require(at(elf.get_section_by_name(".text"), start, len(text)) == text, "crt1.o")
    for name, data in sections.items():
        require(elf.get_section_by_name(name).data() == data, name)


def verify_startup(binary, inputs):
    require(inputs.keys() == STARTUP, "object inventory")
    elf = ELFFile(io.BytesIO(binary))
    machine = elf["e_machine"]
    require(machine in ("EM_X86_64", "EM_AARCH64"), "architecture")
    objects = {name: ELFFile(io.BytesIO(data)) for name, data in inputs.items()}
    for name, obj in objects.items():
        require(obj["e_type"] == "ET_REL" and obj["e_machine"] == machine, name)
    values = symbols(elf)
    compare_glibc(elf, objects, values, machine == "EM_AARCH64")
    compare_gcc(elf, objects["crtbeginT.o"], values, machine == "EM_AARCH64")
