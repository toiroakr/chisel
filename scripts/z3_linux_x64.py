import argparse
import hashlib
import io
import json
import struct
import subprocess
import zipfile
from pathlib import Path

from elftools.elf.elffile import ELFFile


ROOT = Path(__file__).resolve().parents[1]
BASE = "https://repo.almalinux.org/almalinux/8/"
GCC = "./opt/rh/gcc-toolset-14/root/usr/lib/gcc/x86_64-redhat-linux/14/"
PACKAGES = {
    "glibc.rpm": ("BaseOS/x86_64/os/Packages/glibc-devel-2.28-251.el8_10.55.1.x86_64.rpm",
                  "42e1c480cfc1f9910b88630749e1a356fae66c17c94e78943a1967473bb88e1d"),
    "gcc.rpm": ("AppStream/x86_64/os/Packages/gcc-toolset-14-libstdc%2B%2B-devel-14.2.1-11.el8_10.x86_64.rpm",
                "a5306cbaa5f3223de9320374aeac00dbddee817e11bab3c8217e33a131eca0a1"),
    "gcc14.rpm": ("AppStream/x86_64/os/Packages/gcc-toolset-14-gcc-14.2.1-11.el8_10.x86_64.rpm",
                  "336def96706bc74cfacb9866a9f7d8dbafc479983ff261cba745800ad4216a58"),
}
NOTICE = "f3030847f290356a5d485d67f6ae693fb2b839a26939e676d5a9c9e838001731"
WHEEL = "fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060"
CLI = "da6ff4e0768c4deb4fff02b9feb77d7f0a300fcef85dccb96dff896330e874fa"
FUNCTIONS = {
    "crt1.o": ["_start", "_dl_relocate_static_pie"],
    "elf-init.oS": ["__libc_csu_init", "__libc_csu_fini"],
    "pthread_atfork.oS": ["__pthread_atfork"],
    "eh_call.o": ["__cxa_call_terminate"],
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_inputs(directory, fetch):
    def read(name, url, expected):
        path = directory / name
        if fetch and not path.exists():
            subprocess.run(["curl", "-q", "--proto", "=https", "--proto-redir", "=https",
                            "-fsSL", "--retry", "2", "--max-time", "120", "--max-filesize", "64000000",
                            "-o", str(path), url], check=True)
        data = path.read_bytes()
        if sha(data) != expected:
            raise ValueError(f"Unexpected digest for {name}")
        return data

    manifest = json.loads((ROOT / "src/z3-assets.json").read_bytes())["targets"]["linux-x64"]
    if manifest["archiveHash"] != WHEEL:
        raise ValueError("Review the comparison against the new wheel")
    wheel = read("z3.whl", manifest["url"], WHEEL)
    with zipfile.ZipFile(io.BytesIO(wheel)) as archive:
        binary = archive.read(manifest["member"])
    if sha(binary) != CLI or manifest["binaryHash"] != CLI:
        raise ValueError("Unexpected Linux x64 CLI")
    packages = {name: read(name, BASE + url, digest) for name, (url, digest) in PACKAGES.items()}

    def extract(data, member):
        return subprocess.check_output(["bsdtar", "-xOf", "-", member], input=data)

    libc = packages["glibc.rpm"]
    objects = {name: extract(libc, "./usr/lib64/" + name) for name in ("crt1.o", "crti.o", "crtn.o")}
    nonshared = extract(libc, "./usr/lib64/libc_nonshared.a")
    for name in ("elf-init.oS", "pthread_atfork.oS"):
        objects[name] = extract(nonshared, name)
    objects["eh_call.o"] = extract(extract(packages["gcc.rpm"], GCC + "libstdc++_nonshared.a"), "eh_call.o")
    objects["crtbegin.o"] = extract(packages["gcc14.rpm"], GCC + "crtbegin.o")
    return binary, objects


def symbol(elf, name):
    entry, = elf.get_section_by_name(".symtab").get_symbol_by_name(name)
    if entry["st_shndx"] == "SHN_UNDEF":
        raise ValueError(f"Undefined symbol {name}")
    return entry


def dynamic_slot(elf, name, plt):
    table = elf.get_section_by_name(".rela.plt" if plt else ".rela.dyn")
    symbols = elf.get_section(table["sh_link"])
    (index, entry), = [(i, r) for i, r in enumerate(table.iter_relocations())
                       if symbols.get_symbol(r["r_info_sym"]).name == name]
    slot = entry["r_offset"]
    if entry["r_info_type"] != (7 if plt else 6):
        raise ValueError(f"Unexpected dynamic relocation for {name}")
    if not plt:
        return slot
    section = elf.get_section_by_name(".plt")
    offset = 16 * (index + 1)
    address = section["sh_addr"] + offset
    if section.data()[offset:offset + 6] != b"\xff\x25" + struct.pack("<i", slot - address - 6):
        raise ValueError(f"PLT entry does not refer to {name}")
    return address


def relocate(elf, body, offset, base, kind, name, addend):
    if offset < 0 or body[offset:offset + 4] != bytes(4):
        raise ValueError("Invalid relocation field")
    if kind == 42 and name in {"main", "__libc_csu_init", "__libc_csu_fini"}:
        # The linker relaxed these RIP-relative loads to immediate moves.
        rex, op, mod = body[offset - 3:offset]
        if rex not in (0x48, 0x4C) or op != 0x8B or mod & 0xC7 != 5 or addend != -4:
            raise ValueError("Unexpected relaxed load")
        body[offset - 3:offset] = bytes([0x48 | ((rex & 4) >> 2), 0xC7, 0xC0 | ((mod >> 3) & 7)])
        value = symbol(elf, name)["st_value"]
    else:
        if kind in (41, 42):
            target = dynamic_slot(elf, name, False)
        elif kind == 4 and name in {"__cxa_begin_catch", "_ZSt9terminatev", "__register_atfork"}:
            target = dynamic_slot(elf, name, True)
        elif kind in (2, 4):
            target = symbol(elf, {".tm_clone_table": "__TMC_END__", ".bss": "completed.0"}.get(name, name))["st_value"]
        else:
            raise ValueError(f"Unexpected relocation {kind}")
        value = target + addend - (base + offset)
    struct.pack_into("<i", body, offset, value)


def compare_range(elf, obj, section, start, size, address):
    body = bytearray(section.data()[start:start + size])
    index = obj.get_section_index(section.name)
    fixes = []
    for table in obj.iter_sections():
        if table["sh_type"] != "SHT_RELA" or table["sh_info"] != index:
            continue
        for r in table.iter_relocations():
            offset = r["r_offset"] - start
            if not 0 <= offset < size:
                continue
            sym = obj.get_section(table["sh_link"]).get_symbol(r["r_info_sym"])
            name = sym.name or obj.get_section(sym["st_shndx"]).name
            relocate(elf, body, offset, address, r["r_info_type"], name, r["r_addend"])
            fixes.append([offset, r["r_info_type"], name, r["r_addend"]])
    segment, = [s for s in elf.iter_segments() if s["p_type"] == "PT_LOAD" and s["p_flags"] & 1
                and s["p_vaddr"] <= address <= s["p_vaddr"] + s["p_filesz"] - size]
    file_offset = segment["p_offset"] + address - segment["p_vaddr"]
    elf.stream.seek(file_offset)
    if len(body) != size or body != elf.stream.read(size):
        raise ValueError(f"Different executable bytes at {address:#x}")
    return {"address": address, "offset": file_offset, "size": size, "sha256": sha(body), "fixes": fixes}


def compare(binary, objects):
    elf = ELFFile(io.BytesIO(binary))
    ranges = []
    for filename, names in FUNCTIONS.items():
        obj = ELFFile(io.BytesIO(objects[filename]))
        for name in names:
            source, dest = symbol(obj, name), symbol(elf, name)
            size = source["st_size"]
            if not size or size != dest["st_size"]:
                raise ValueError(f"Unexpected function size for {name}")
            row = compare_range(elf, obj, obj.get_section(source["st_shndx"]), source["st_value"],
                                size, dest["st_value"])
            ranges.append(dict(row, object=filename, function=name))

    for filename in ("crtbegin.o", "crti.o", "crtn.o"):
        obj = ELFFile(io.BytesIO(objects[filename]))
        for index, section in enumerate(obj.iter_sections()):
            size = section["sh_size"]
            if not section["sh_flags"] & 4 or not size:
                continue
            if section.name == ".text" and filename == "crtbegin.o":
                if obj.get_section_by_name(".tm_clone_table")["sh_size"]:
                    raise ValueError("Expected an empty clone table")
                address = symbol(elf, "deregister_tm_clones")["st_value"]
                for sym in obj.get_section_by_name(".symtab").iter_symbols():
                    if sym["st_shndx"] == index and sym["st_info"]["type"] == "STT_FUNC":
                        if address + sym["st_value"] != symbol(elf, sym.name)["st_value"]:
                            raise ValueError(f"Different linked address for {sym.name}")
            elif section.name in (".init", ".fini") and filename in ("crti.o", "crtn.o"):
                target = elf.get_section_by_name(section.name)
                address = target["sh_addr"]
                if filename == "crtn.o":
                    address += target["sh_size"] - size
            else:
                raise ValueError(f"Unexpected executable section in {filename}")
            row = compare_range(elf, obj, section, 0, size, address)
            ranges.append(dict(row, object=filename, section=section.name))
    for section in (".init", ".fini"):
        pieces = [r for r in ranges if r.get("section") == section]
        if len(pieces) != 2 or sum(r["size"] for r in pieces) != elf.get_section_by_name(section)["sh_size"]:
            raise ValueError(f"Incomplete {section} comparison")
    if (len(ranges), sum(r["size"] for r in ranges), sum(len(r["fixes"]) for r in ranges)) != (11, 431, 21):
        raise ValueError("Incomplete comparison")
    return ranges


def report(binary, objects):
    if sha(binary) != CLI:
        raise ValueError("Unexpected Linux x64 CLI")
    if sha((ROOT / "licenses/z3-linux-x64-runtime.txt").read_bytes()) != NOTICE:
        raise ValueError("Review changes to the Linux x64 notice")
    return {"binarySha256": CLI, "wheelSha256": WHEEL, "noticeSha256": NOTICE,
            "rpmSha256": {name: value[1] for name, value in PACKAGES.items()},
            "objectSha256": {name: sha(data) for name, data in objects.items()},
            "ranges": compare(binary, objects)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True)
    print(json.dumps(report(*read_inputs(args.directory, args.fetch)), indent=2, sort_keys=True))
