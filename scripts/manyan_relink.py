import argparse
import hashlib
import io
import json
import re
import runpy
import subprocess
import sys
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

import manyan_static_data


TRIPLETS = {"amd64": "x86_64-linux-gnu", "arm64": "aarch64-linux-gnu"}
C_FILES = ("manyan.c", "manyan-std.c")
SOURCE_FILES = {*C_FILES, "manyan.h", "manyan-std.h", "LICENSE"}
SOURCE = "0f482cce8e8aba5f0dd517e79735b25f690c8a8f"
ARCHIVES = {"libc.a", "libm-2.39.a", "libgcc.a", "libgcc_eh.a"}


def toolchain(arch, index, runtime):
    from verify_ubuntu_snapshot import package

    triplet = TRIPLETS[arch].replace("_", "-")
    names = ["libgcc-13-dev", "libc6-dev", f"gcc-13-{triplet}", f"cpp-13-{triplet}", "linux-libc-dev"]
    debs = {}
    for name in names:
        item = package(index, name)
        path = item["Filename"]
        if (item["Architecture"] != arch or not re.fullmatch(r"pool/main/[a-z]/[a-z0-9-]+/[a-zA-Z0-9_.+~-]+\.deb", path)
                or not Path(path).name.startswith(name + "_")):
            raise ValueError(f"Unexpected Ubuntu package: {name}")
        debs[path] = item["SHA256"]
    if {Path(p).name: h for p, h in list(debs.items())[:2]} != runtime:
        raise ValueError("Runtime packages differ from the pinned comparison")
    return debs


def verified_sources(work, builder):
    manifest = builder["MANIFEST"]
    if manifest["sourceCommit"] != SOURCE or set(manifest["sources"]) != SOURCE_FILES:
        raise ValueError("Unexpected Manyan sources")
    for name, sha in manifest["sources"].items():
        (work / name).write_bytes(builder["fetch_source"](SOURCE, name, sha))
    return manifest["sources"]


def link_inputs(text, work, root, arch):
    paths = [line[5:] for line in text.splitlines() if line.startswith("LOAD ")]
    objects = {work / (name + ".o") for name in C_FILES}
    loaded = set()
    for name in paths:
        if arch == "arm64" and name == "linker stubs":
            try:
                (work / name).lstat()
            except FileNotFoundError:
                continue
            raise ValueError(f"Unexpected linker input: {name}")
        path = (work / name).resolve(strict=True)
        if not path.is_relative_to(root) and path not in objects:
            raise ValueError(f"Unexpected linker input: {name}")
        loaded.add(path)
    required = ARCHIVES | {"crt1.o", "crti.o", "crtbeginT.o", "crtend.o", "crtn.o"}
    if not objects <= loaded or not required <= {path.name for path in loaded}:
        raise ValueError("Incomplete static link")
    return sorted(str(p.relative_to(work)) for p in loaded)


def selected_members(table, trace, loaded, work, ar_members):
    marker = "Archive member included to satisfy reference by file (symbol)"
    if table.count(marker + "\n\n") != 1:
        raise ValueError("Missing archive selection table")
    rows, boundary, _ = table.split(marker + "\n\n")[1].partition("\n\n")
    if not boundary:
        raise ValueError("Unterminated archive selection table")
    archives = {work / path for path in loaded if path.endswith(".a")}
    chosen = {}
    order = []
    for line in rows.splitlines():
        if line.startswith(" "):
            continue
        match = re.fullmatch(r"(.+\.a)\(([^()/\s]+\.o)\)(?:\s+.*)?", line)
        if not match:
            raise ValueError(f"Unexpected selection row: {line}")
        path = (work / match[1]).resolve(strict=True)
        if path not in archives or match[2] in chosen.setdefault(path, set()):
            raise ValueError(f"Unknown archive or duplicate member: {line}")
        chosen[path].add(match[2])
        order.append((path, match[2]))
    traced = []
    for line in trace.splitlines():
        if line.startswith("("):
            match = re.fullmatch(r"\((.+\.a)\)([^()/\s]+\.o)", line)
            if not match:
                raise ValueError(f"Unexpected trace entry: {line}")
            traced.append(((work / match[1]).resolve(strict=True), match[2]))
    if traced != order:
        raise ValueError("Linker trace and map disagree")
    if not ARCHIVES <= {p.name for p in chosen}:
        raise ValueError("Missing runtime archive selection")
    result = {}
    for archive, members in chosen.items():
        selected = {}
        for name, data in ar_members(archive.read_bytes()):
            if name in members:
                if name in selected or not data.startswith(b"\x7fELF"):
                    raise ValueError(f"Ambiguous or invalid archive object: {name}")
                selected[name] = hashlib.sha256(data).hexdigest()
        if selected.keys() != members:
            raise ValueError(f"Missing selected object in {archive.name}")
        result[str(archive.relative_to(work))] = selected
    return result


def mapped_text(table, work, selected):
    marker = "Linker script and memory map\n"
    if table.count(marker) != 1:
        raise ValueError("Missing or ambiguous linker memory map")
    pattern = re.compile(r"^ (\.text(?:\.[^\s]+)?)[ \t]*\n?[ \t]+(0x[\da-f]+)[ \t]+"
                         r"(0x[\da-f]+)[ \t]+([^\s]+\.a)\(([^()/\s]+\.o)\)[ \t]*$", re.MULTILINE)
    result = {}
    for section, address, size, path, member in pattern.findall(table.split(marker)[1]):
        if int(size, 16) == 0:
            continue
        archive = str((work / path).resolve(strict=True).relative_to(work))
        key = archive, member, section
        if member not in selected.get(archive, {}) or key in result:
            raise ValueError(f"Unexpected or repeated mapped input: {key}")
        result[key] = int(address, 16), int(size, 16)
    if not result:
        raise ValueError("Empty archive text map")
    return result


def symbol_key(symbol):
    return symbol.name, symbol["st_info"]["type"], symbol["st_size"]


def linked_text(table, work, selected, ar_members, system_notices):
    from collections import Counter
    from elftools.elf.elffile import ELFFile
    from manyan_calls import check_system_code, system_relocations, system_targets

    mapped = mapped_text(table, work, selected)
    executable = ELFFile(io.BytesIO((work / "manyan").read_bytes()))
    targets, tls = system_targets(executable)
    system_members = {Path(name).stem + ".o" for name in system_notices}
    kinds = Counter()
    excluded = Counter()
    target = executable.get_section_by_name(".text")
    target_index = executable.get_section_index(".text")
    symbols = {}
    for symbol in executable.get_section_by_name(".symtab").iter_symbols():
        if symbol["st_shndx"] == target_index and symbol.name and symbol["st_size"]:
            symbols.setdefault(symbol_key(symbol), set()).add(symbol["st_value"])
    text = target.data()
    records = []
    for archive, members in selected.items():
        for member, data in ar_members((work / archive).read_bytes()):
            if member not in members:
                continue
            if hashlib.sha256(data).hexdigest() != members[member]:
                raise ValueError("Selected archive member changed before text comparison")
            obj = ELFFile(io.BytesIO(data))
            definitions = list(obj.get_section_by_name(".symtab").iter_symbols())
            system = Path(archive).name == "libc.a" and member in system_members
            if system:
                layout = {s.name: mapped[archive, member, s.name] for s in obj.iter_sections()
                          if (archive, member, s.name) in mapped}
            for index, section in enumerate(obj.iter_sections()):
                size = section["sh_size"]
                if not size or section["sh_flags"] & 6 != 6:
                    continue
                key = archive, member, section.name
                address, length = mapped.pop(key, (None, None))
                if length != size or section["sh_type"] != "SHT_PROGBITS":
                    raise ValueError(f"Missing or resized archive text: {key}")
                candidates = [set(value - s["st_value"] for value in symbols[symbol_key(s)])
                              for s in definitions if s["st_shndx"] == index and symbol_key(s) in symbols]
                delta, count = text_location(address, size, target["sh_addr"], len(text), candidates)
                if system:
                    if obj["e_machine"] != executable["e_machine"]:
                        raise ValueError("Wrong Linux system object architecture")
                    relocs = list(system_relocations(obj, index, targets, tls, layout))
                    check_system_code(obj["e_machine"], section.data(), text[delta:delta + size], address, relocs)
                    kinds.update(r[1] for r in relocs)
                    excluded.update(r[1] for r in relocs if r[3] is None)
                records.append({"archive": archive, "member": member, "section": section.name,
                                "address": address, "offset": target["sh_offset"] + delta, "bytes": size,
                                "symbolCandidates": count,
                                "inputSha256": hashlib.sha256(section.data()).hexdigest(),
                                "linkedSha256": hashlib.sha256(text[delta:delta + size]).hexdigest()})
    expected = {
        "EM_X86_64": {2: 109, 4: 237, 22: 71},
        "EM_AARCH64": {275: 43, 277: 49, 282: 6, 283: 242, 286: 2, 311: 82, 312: 82, 541: 71, 542: 71},
    }
    address_fields = {
        "EM_X86_64": {2: 104},
        "EM_AARCH64": {275: 42, 277: 48, 286: 2, 311: 82, 312: 82},
    }
    if kinds != expected[executable["e_machine"]] or excluded != address_fields[executable["e_machine"]]:
        raise ValueError("Unexpected Linux system relocation counts")
    return checked_text(records, mapped)


def text_location(address, size, start, length, candidates):
    delta = address - start
    if delta < 0 or delta + size > length or not candidates or not all(address in values for values in candidates):
        raise ValueError(f"Unconfirmed archive text address: {address:#x}")
    return delta, len(set.intersection(*candidates))


def checked_text(records, mapped):
    records = sorted(records, key=lambda r: r["address"])
    if mapped or any(x["address"] + x["bytes"] > y["address"] for x, y in zip(records, records[1:])):
        raise ValueError("Unexpected or overlapping archive text")
    return records


OBJECT_DIGESTS = {
    "amd64": "072da8e37f518d0705e3f2e8af018fedb6d1ef8e05bb362a9b57634f29ede078",
    "arm64": "563ac381d859d4d83cff6ffe6f036897682e43322eba6657626dcf3ab757ad74",
}


def object_bytes(data, section, address, size):
    if section["sh_type"] != "SHT_PROGBITS" or section["sh_flags"] & 6 != 2:
        return None
    delta = address - section["sh_addr"]
    offset = section["sh_offset"] + delta
    if delta < 0 or size <= 0 or delta + size > section["sh_size"] or offset + size > len(data):
        raise ValueError("Object outside section or file bounds")
    return offset, data[offset:offset + size]


def add_object(rows, name, archive, member, address, offset, data):
    entry = dict(archive=archive, member=member, address=address, offset=offset,
                 bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
    row = rows.setdefault(offset, {**entry, "symbols": []})
    if name in row["symbols"] or any(row[k] != v for k, v in entry.items()):
        raise ValueError("Ambiguous data object")
    row["symbols"] = sorted([*row["symbols"], name])


def checked_objects(rows, arch):
    ordered = [rows[k] for k in sorted(rows)]
    if any(a["offset"] + a["bytes"] > b["offset"] for a, b in zip(ordered, ordered[1:])):
        raise ValueError("Data objects overlap")
    payload = json.dumps(ordered, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(payload).hexdigest() != OBJECT_DIGESTS[arch]:
        raise ValueError("Unexpected data object inventory")
    return ordered


def data_symbols(elf):
    for s in elf.get_section_by_name(".symtab").iter_symbols():
        if s.name and s["st_size"] and s["st_info"]["type"] == "STT_OBJECT" and isinstance(s["st_shndx"], int):
            yield s


def matching_objects(arch, work, selected, text, ar_members):
    from elftools.elf.elffile import ELFFile

    binary = (work / "manyan").read_bytes()
    exe = ELFFile(io.BytesIO(binary))
    outputs = {}
    for symbol in data_symbols(exe):
        outputs.setdefault(symbol_key(symbol), []).append(symbol)
    code = {(r["archive"], r["member"]) for r in text}
    rows = {}
    for archive, members in selected.items():
        for member, data in ar_members((work / archive).read_bytes()):
            if member not in members or (archive, member) in code:
                continue
            if hashlib.sha256(data).hexdigest() != members[member]:
                raise ValueError("Archive member changed before data comparison")
            obj = ELFFile(io.BytesIO(data))
            relocated = {s["sh_info"] for s in obj.iter_sections() if s["sh_type"] in ("SHT_REL", "SHT_RELA")}
            for symbol in data_symbols(obj):
                targets = outputs.get(symbol_key(symbol), [])
                index, size = symbol["st_shndx"], symbol["st_size"]
                if index in relocated or len(targets) != 1:
                    continue
                source = object_bytes(data, obj.get_section(index), symbol["st_value"], size)
                target = targets[0]
                address = target["st_value"]
                dest = object_bytes(binary, exe.get_section(target["st_shndx"]), address, size)
                if source and dest and any(source[1]) and source[1] == dest[1]:
                    add_object(rows, symbol.name, archive, member, address, dest[0], dest[1])
    return checked_objects(rows, arch)


def compare(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise ValueError(f"Rebuilt {path.name} has SHA-256 {actual}, expected {expected}")
    return actual


WIDTH_PROBE_INDEX = 80


def changed_libc(archive, member, member_sha, table):
    if (hashlib.sha256(member).hexdigest() != member_sha or archive.count(member) != 1
            or len(table) != 92 or member.count(table) != 1):
        raise ValueError("Ambiguous or changed glibc input")
    offset = archive.index(member) + member.index(table) + WIDTH_PROBE_INDEX
    changed = bytearray(archive)
    changed[offset] ^= 1
    return changed, offset


def verify_probe(original, linked, position, build_id):
    if len(original) != len(linked) or not 0 <= position < len(original):
        raise ValueError("Unexpected probe layout")
    end = build_id + 20
    if (not 0 <= build_id < end <= position or original[build_id:end] == linked[build_id:end]):
        raise ValueError("Expected a different build ID")
    expected = bytearray(original)
    expected[position] ^= 1
    expected[build_id:end] = linked[build_id:end]
    if linked != expected:
        raise ValueError("Unexpected changes after substituting libc.a")


def runtime_probe(work, report, ar_members, driver, env):
    from elftools.elf.elffile import ELFFile

    row, = [item for item in report["matchingObjects"] if item["symbols"] == ["_nl_C_LC_CTYPE_width"]]
    archive = row["archive"]
    if Path(archive).name != "libc.a" or row["member"] != "C-ctype.o":
        raise ValueError("Unexpected C locale data source")
    binary = (work / "manyan").read_bytes()
    note = ELFFile(io.BytesIO(binary)).get_section_by_name(".note.gnu.build-id")
    if note["sh_size"] != 36 or note.data()[:16] != bytes.fromhex("040000001400000003000000474e5500"):
        raise ValueError("Unexpected GNU build ID")
    original = (work / archive).read_bytes()
    member, = [data for name, data in ar_members(original) if name == row["member"]]
    table = binary[row["offset"]:row["offset"] + row["bytes"]]
    changed, offset = changed_libc(original, member, report["selectedMembers"][archive][row["member"]], table)
    position = row["offset"] + WIDTH_PROBE_INDEX
    with TemporaryDirectory() as tmp:
        clean = Path(tmp)
        (clean / "libc.a").write_bytes(changed)
        for name, sha in report["objects"].items():
            (clean / name).write_bytes((work / name).read_bytes())
            compare(clean / name, sha)
        subprocess.run([*driver, "-L.", *report["objects"], "-lm", "-o", "probe"], cwd=clean, env=env, check=True)
        linked = (clean / "probe").read_bytes()
        verify_probe(binary, linked, position, note["sh_offset"] + 16)
    return {"archiveOffset": offset, "executableOffset": position,
            "modifiedArchiveSha256": hashlib.sha256(changed).hexdigest(),
            "modifiedExecutableSha256": hashlib.sha256(linked).hexdigest()}


def verified_inputs(work, sources, objects):
    names = [src + ".o" for src in C_FILES]
    if set(sources) != SOURCE_FILES or set(objects) != set(names):
        raise ValueError("Unexpected relink inventory")
    verified = {}
    for name, sha in (sources | objects).items():
        path = work / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Expected a regular file: {name}")
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise ValueError(f"Changed relink input: {name}")
        verified[name] = data
    return verified


@contextmanager
def link_objects(verified, driver, env):
    with TemporaryDirectory() as tmp:
        clean = Path(tmp)
        names = [src + ".o" for src in C_FILES]
        for name in names:
            (clean / name).write_bytes(verified[name])
        subprocess.run([*driver, *names, "-lm", "-o", "manyan"], cwd=clean, env=env, check=True)
        yield clean / "manyan"


def replay_objects(work, sources, objects, driver, env, expected):
    verified = verified_inputs(work, sources, objects)
    with link_objects(verified, driver, env) as output:
        return compare(output, expected), verified


def check_static(arch, data):
    from elftools.elf.elffile import ELFFile

    elf = ELFFile(io.BytesIO(data))
    machine = {"amd64": "EM_X86_64", "arm64": "EM_AARCH64"}[arch]
    if (elf.elfclass != 64 or not elf.little_endian or elf["e_type"] != "ET_EXEC"
            or elf["e_machine"] != machine):
        raise ValueError("Unexpected host executable format")
    entry = elf["e_entry"]
    mapped = False
    for segment in elf.iter_segments():
        if segment["p_type"] in ("PT_INTERP", "PT_DYNAMIC"):
            raise ValueError("Unexpected dynamic link")
        if segment["p_type"] == "PT_LOAD" and segment["p_flags"] & 1:
            size = segment["p_filesz"]
            if size > segment["p_memsz"] or segment["p_offset"] + size > len(data):
                raise ValueError("Invalid executable segment")
            if 0 <= entry - segment["p_vaddr"] < size:
                mapped = True
    if not mapped:
        raise ValueError("Entry point outside executable file bytes")


def check_saved(arch, saved, sources, objects, upstream):
    if (saved.is_symlink() or not saved.is_dir()
            or {p.name for p in saved.iterdir()} != set(sources | objects)):
        raise ValueError("Unexpected saved relink directory")
    verified = verified_inputs(saved, sources, objects)
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    with link_objects(verified, ["/usr/bin/cc", "-static", "-pthread"], env) as output:
        data = output.read_bytes()
    check_static(arch, data)
    digest = hashlib.sha256(data).hexdigest()
    return {"architecture": arch, "hostSha256": digest, "matchesUpstream": digest == upstream}


def check_export(arch, saved):
    scripts = Path(__file__).resolve().parent
    manifest = json.loads((scripts.parent / "src/manyan-windows.json").read_bytes())
    evidence = json.loads((scripts / "manyan-linux-runtime-evidence.json").read_bytes())[arch]
    if manifest["sourceCommit"] != SOURCE:
        raise ValueError("Unexpected Manyan source revision")
    return check_saved(arch, saved, manifest["sources"], evidence["relink"]["objects"], evidence["executableSha256"])


def relink_evidence(report):
    if report["objectOnlySha256"] != report["executableSha256"]:
        raise ValueError("Object-only relink differs from the executable")
    comparison = report.copy()
    comparison.pop("binutils")
    data = json.dumps(comparison, sort_keys=True, separators=(",", ":")).encode()
    return {
        "reportSha256": hashlib.sha256(data).hexdigest(),
        "selectedMembers": sum(len(rows) for rows in report["selectedMembers"].values()),
        "textRanges": len(report["linkedText"]),
        "dataRanges": len(report["matchingObjects"]),
        "objects": report["objects"],
        "objectOnlySha256": report["objectOnlySha256"],
        "runtimeProbe": report["runtimeProbe"],
    }


def finish_replay(report, expected, verified, save):
    if (report["executableSha256"] != expected["executableSha256"]
            or report["snapshot"] != expected["snapshot"]
            or relink_evidence(report) != expected["relink"]):
        raise ValueError("Linux Manyan relink differs from the SPDX evidence")
    if save is not None:
        save.mkdir(mode=0o700)
        for name, data in verified.items():
            with (save / name).open("xb") as stream:
                stream.write(data)
    return report


def relink(arch, inputs, snapshot, index, save_relink_inputs=None):
    scripts = Path(__file__).resolve().parent
    observer = runpy.run_path(str(scripts / "observe-manyan-linux-runtime.py"))
    spec = observer["PINS"][arch]
    if snapshot != spec["snapshot"] or subprocess.check_output(["dpkg", "--print-architecture"], text=True).strip() != arch:
        raise ValueError("Wrong snapshot or machine")
    debs = toolchain(arch, index, spec["packages"])
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        root = work / "sysroot"
        for path, pin in debs.items():
            deb = inputs / Path(path).name
            origin = f"https://snapshot.ubuntu.com/ubuntu/{snapshot}/{Path(path).parent}/"
            data = observer["pinned_file"](deb, pin, origin)
            subprocess.run(["dpkg-deb", "--extract", "-", root], input=data, check=True)
        sources = verified_sources(work, runpy.run_path(str(scripts / "build-manyan-windows.py")))
        triplet = TRIPLETS[arch]
        cc = root / f"usr/bin/{triplet}-gcc-13"
        prefix = root / f"usr/libexec/gcc/{triplet}/13"
        gcc = root / f"usr/lib/gcc/{triplet}/13"
        libc = root / f"usr/lib/{triplet}"
        driver = [str(cc), f"--sysroot={root}", f"-B{prefix}/", f"-B{gcc}/", f"-B{libc}/", "-static", "-pthread"]
        env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
        flags = ["-O2", "-std=c11", "-Wall", "-Wextra", "-Wpedantic",
                 "-fprofile-use=empty", "-fprofile-partial-training"]
        objects = {}
        for src in C_FILES:
            name = src + ".o"
            result = subprocess.run([*driver, *flags, "-c", src, "-o", name], cwd=work, env=env,
                                    stderr=subprocess.PIPE, text=True)
            if result.returncode:
                sys.stderr.write(result.stderr)
                result.check_returncode()
            if "-Wmissing-profile" not in result.stderr:
                raise ValueError(f"Expected missing profile diagnostic for {src}")
            objects[name] = hashlib.sha256((work / name).read_bytes()).hexdigest()
        trace = subprocess.check_output([*driver, *objects, "-lm", "-Wl,-Map=link.map,-t,-t", "-o", "manyan"],
                                        cwd=work, env=env, text=True)
        digest = compare(work / "manyan", spec["executable"])
        table = (work / "link.map").read_text()
        loaded = link_inputs(table, work, root, arch)
        selected = selected_members(table, trace, loaded, work, observer["ar_members"])
        text = linked_text(table, work, selected, observer["ar_members"], observer["LINUX_SYSTEM_NOTICES"])
        observer["check_linked_libc"](text)
        report = {"architecture": arch, "manyanCommit": SOURCE, "sources": sources, "snapshot": snapshot,
                "selectedMembers": selected,
                "linkedText": text,
                "matchingObjects": matching_objects(arch, work, selected, text, observer["ar_members"]),
                "packages": debs, "objects": objects, "load": loaded, "executableSha256": digest,
                "binutils": subprocess.check_output(["dpkg-query", "-W", "-f=${Version}", f"binutils-{triplet.replace('_', '-')}"],
                                                     text=True).strip()}
        manyan_static_data.verify(arch, work, report, observer["ar_members"])
        report["runtimeProbe"] = runtime_probe(work, report, observer["ar_members"], driver, env)
        report["objectOnlySha256"], verified = replay_objects(work, sources, objects, driver, env, digest)
        pins = scripts / "manyan-linux-runtime-evidence.json"
        return finish_replay(report, json.loads(pins.read_bytes())[arch], verified, save_relink_inputs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Test saved Manyan inputs with the host static runtime.")
    parser.add_argument("arch", choices=TRIPLETS)
    parser.add_argument("saved", type=Path)
    args = parser.parse_args()
    print(json.dumps(check_export(args.arch, args.saved), sort_keys=True))
