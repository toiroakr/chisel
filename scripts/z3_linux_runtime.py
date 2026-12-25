import hashlib
import io
from pathlib import Path
import subprocess
import tempfile

from elftools.elf.elffile import ELFFile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(directory, name, url, expected, fetch, limit=64000000):
    path = directory / name

    def verified(source):
        data = source.read_bytes()
        if sha(data) != expected:
            raise ValueError(f"Unexpected digest for {name}")
        return data

    if not fetch or path.exists():
        return verified(path)
    with tempfile.TemporaryDirectory(dir=directory) as folder:
        temp = Path(folder) / "download"
        subprocess.run(["curl", "-q", "--proto", "=https", "--proto-redir", "=https",
                        "-fsSL", "--retry", "2", "--max-time", "240", "--retry-max-time", "300",
                        "--max-filesize", str(limit), "-o", str(temp), url], check=True)
        data = verified(temp)
        temp.replace(path)
    return data


def symbol(elf, name):
    entry, = elf.get_section_by_name(".symtab").get_symbol_by_name(name)
    if entry["st_shndx"] == "SHN_UNDEF":
        raise ValueError(f"Undefined symbol {name}")
    return entry


def compare_range(elf, obj, section, start, size, address, relocate):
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


def compare_ranges(binary, objects, functions, relocate, expected):
    elf = ELFFile(io.BytesIO(binary))
    ranges = []
    for filename, names in functions.items():
        obj = ELFFile(io.BytesIO(objects[filename]))
        for name in names:
            source, dest = symbol(obj, name), symbol(elf, name)
            size = source["st_size"]
            if not size or size != dest["st_size"]:
                raise ValueError(f"Unexpected function size for {name}")
            row = compare_range(elf, obj, obj.get_section(source["st_shndx"]), source["st_value"],
                                size, dest["st_value"], relocate)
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
            elif section.name == ".text" and filename == "crti.o" and elf["e_machine"] == "EM_AARCH64":
                address = symbol(elf, "call_weak_fn")["st_value"]
            elif section.name in (".init", ".fini") and filename in ("crti.o", "crtn.o"):
                target = elf.get_section_by_name(section.name)
                address = target["sh_addr"]
                if filename == "crtn.o":
                    address += target["sh_size"] - size
            else:
                raise ValueError(f"Unexpected executable section in {filename}")
            row = compare_range(elf, obj, section, 0, size, address, relocate)
            ranges.append(dict(row, object=filename, section=section.name))
    for section in (".init", ".fini"):
        pieces = [r for r in ranges if r.get("section") == section]
        if len(pieces) != 2 or sum(r["size"] for r in pieces) != elf.get_section_by_name(section)["sh_size"]:
            raise ValueError(f"Incomplete {section} comparison")
    if (len(ranges), sum(r["size"] for r in ranges), sum(len(r["fixes"]) for r in ranges)) != expected:
        raise ValueError("Incomplete comparison")
    ordered = sorted((r["offset"], r["offset"] + r["size"]) for r in ranges)
    if any(end > start for (_, end), (start, _) in zip(ordered, ordered[1:])):
        raise ValueError("Overlapping executable ranges")
    return ranges
