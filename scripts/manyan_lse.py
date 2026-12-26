import io
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection

from manyan_startup import at
from manyan_unwind import arm_word


FLAG = "__aarch64_have_lse_atomics"
ORDERS = {1: "relax", 2: "acq", 3: "rel", 4: "acq_rel"}
HELPERS = {
    f"{op}_{width}_{order}.o": f"__aarch64_{op}{width}_{ORDERS[order]}"
    for op, width, orders in (
        ("cas", 4, (1, 2, 3, 4)), ("cas", 8, (2, 3, 4)),
        ("swp", 4, (1, 2, 3)), ("swp", 8, (2, 4)),
        ("ldadd", 4, (1, 2, 4)), ("ldadd", 8, (1, 4)),
        ("ldclr", 4, (2,)), ("ldset", 4, (1, 2)),
    )
    for order in orders
}


def require(ok, label):
    if not ok:
        raise ValueError(f"Unexpected ARM64 atomic evidence: {label}")


def verify_inventory(members, names):
    require(sorted(members) == sorted([*HELPERS, "lse-init.o"]), "libgcc members")
    require(sorted(names) == sorted(HELPERS.values()), "linked helpers")


def link_helper(code, relocs, address, flag):
    require(sorted(relocs) == [(4, 275, FLAG, 0), (8, 278, FLAG, 0)], "flag references")
    require(len(code) >= 12 and struct.unpack_from("<II", code, 4) == (0x90000010, 0x39400210),
            "ADRP and LDRB templates")
    linked = bytearray(code)
    for offset, kind, _, _ in relocs:
        word, = struct.unpack_from("<I", code, offset)
        struct.pack_into("<I", linked, offset, arm_word(word, kind, address + offset, flag))
    return bytes(linked)


def elf_file(data, kind):
    elf = ELFFile(io.BytesIO(data))
    require(elf["e_machine"] == "EM_AARCH64" and elf["e_type"] == kind and elf.elfclass == 64
            and elf.little_endian, kind)
    return elf


def location(table, name, section, kind, size):
    elf = table.elffile
    symbol, = table.get_symbol_by_name(name) or ()
    require(symbol["st_shndx"] == elf.get_section_index(section) and symbol["st_info"]["type"] == kind
            and symbol["st_size"] == size, name)
    return symbol["st_value"]


def relocations(elf, section):
    index = elf.get_section_index(section)
    table = elf.get_section_index(".symtab")
    rows = []
    for rel in elf.iter_sections():
        if not isinstance(rel, RelocationSection) or rel["sh_info"] != index:
            continue
        require(rel.is_RELA() and rel["sh_link"] == table, section)
        for r in rel.iter_relocations():
            target = elf.get_section(table).get_symbol(r["r_info_sym"])
            if target["st_info"]["type"] == "STT_SECTION":
                require(target["st_value"] == 0, "section offset")
                name = elf.get_section(target["st_shndx"]).name
            else:
                require(target["st_shndx"] == "SHN_UNDEF" and target["st_value"] == 0, target.name)
                name = target.name
            rows.append((r["r_offset"], r["r_info_type"], name, r["r_addend"]))
    return sorted(rows)


def helper_object(data, name):
    elf = elf_file(data, "ET_REL")
    code = elf.get_section_by_name(".text").data()
    require(location(elf.get_section_by_name(".symtab"), name, ".text", "STT_FUNC", len(code)) == 0, name)
    return code, relocations(elf, ".text")


def link_init(code, rows, address, flag, getauxval):
    require(rows == [(16, 283, "__getauxval", 0), (24, 275, ".bss", 0), (36, 278, ".bss", 0)],
            "startup references")
    linked = bytearray(code)
    for offset, kind, target, _ in rows:
        word, = struct.unpack_from("<I", code, offset)
        value = getauxval if target == "__getauxval" else flag
        struct.pack_into("<I", linked, offset, arm_word(word, kind, address + offset, value))
    return bytes(linked)


def verify_init(data, table, flag):
    image = table.elffile
    obj = elf_file(data, "ET_REL")
    symbols = obj.get_section_by_name(".symtab")
    name = "init_have_lse_atomics"
    code = obj.get_section_by_name(".text.startup").data()
    require(len(code) == 44 and location(symbols, name, ".text.startup", "STT_FUNC", 44) == 0, name)
    require(location(symbols, FLAG, ".bss", "STT_OBJECT", 1) == 0 and obj.get_section_by_name(".bss")["sh_size"] == 1, FLAG)
    section = ".init_array.00090"
    require(obj.get_section_by_name(section).data() == bytes(8)
            and relocations(obj, section) == [(0, 257, ".text.startup", 0)], "constructor input")
    address = location(table, name, ".text", "STT_FUNC", 44)
    require(image.get_section_by_name(".init_array").data()[:8] == struct.pack("<Q", address), "constructor")
    getauxval = location(table, "__getauxval", ".text", "STT_FUNC", 148)
    linked = link_init(code, relocations(obj, ".text.startup"), address, flag, getauxval)
    require(linked == at(image.get_section_by_name(".text"), address, 44), name)


def verify_lse(executable, objects, source):
    image = elf_file(executable, "ET_EXEC")
    table = image.get_section_by_name(".symtab")
    names = [s.name for s in table.iter_symbols()
             if s.name.startswith("__aarch64_") and s.name != FLAG]
    verify_inventory([member for member, _ in objects], names)
    archive = dict(objects)
    flag = location(table, FLAG, ".bss", "STT_OBJECT", 1)
    require(at(image.get_section_by_name(".bss"), flag, 1) == b"\0", FLAG)
    verify_init(archive["lse-init.o"], table, flag)
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "lse.S").write_bytes(source)
        (root / "auto-target.h").write_bytes(b"#define HAVE_AS_LSE 1\n")
        for member, name in HELPERS.items():
            op, width, order = Path(member).stem.split("_")
            subprocess.run([
                "clang", "--target=aarch64-linux-gnu", "-nostdinc", f"-DL_{op}", f"-DSIZE={width}",
                f"-DMODEL={order}", "-c", "lse.S", "-o", member,
            ], cwd=root, check=True, timeout=30)
            assembled = helper_object((root / member).read_bytes(), name)
            code, rows = helper_object(archive[member], name)
            require(assembled == (code, rows), member)
            address = location(table, name, ".text", "STT_FUNC", len(code))
            linked = link_helper(code, rows, address, flag)
            require(linked == at(image.get_section_by_name(".text"), address, len(code)), name)
