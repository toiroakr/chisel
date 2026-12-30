import argparse
import io
import json
import struct
import subprocess
import tarfile
import zipfile
from pathlib import Path

from z3_linux_runtime import compare_ranges, read, sha, symbol


ROOT = Path(__file__).resolve().parents[1]
BASE = "https://developer.arm.com/-/media/Files/downloads/gnu/13.3.rel1/binrel/"
ARCHIVE = "arm-gnu-toolchain-13.3.rel1-x86_64-aarch64-none-linux-gnu"
TOOLCHAIN = "322f0b4482fc0d9fa0bb468134841f08d8c554c54ff5aa29a13a7a24bf7e1eb5"
NOTICE = "78e2af021af17b003d88dbf00ccb3ef6956989b2c9f55b92cfd0caa78dfdc158"
WHEEL = "c5b8e9128dc835a341ab603541e8439af2c8643ee90900f77dc37e8edd6442f4"
CLI = "61a9fdcb995c7d0a8f63d9afed24bf60415362458c24a6ba19b9d4678aadb59a"
FUNCTIONS = {
    "crt1.o": ["_start", "_dl_relocate_static_pie"],
    "pthread_atfork.oS": ["__pthread_atfork"],
    "lse-init.o": ["init_have_lse_atomics"],
    "ldadd_4_3.o": ["__aarch64_ldadd4_rel"],
    "swp_1_4.o": ["__aarch64_swp1_acq_rel"],
    "ldadd_4_4.o": ["__aarch64_ldadd4_acq_rel"],
}
SOURCES = (
    ("glibc", "bminor/glibc", "c8cb4d2b86ece572793e31a3422ea29e88d77df5", (
        ("csu/static-reloc.c", "d58083e21dfbc4b5cd48dda2422b7cd181174c06641acf9de54bbcb9e382f7e8"),
        ("sysdeps/aarch64/start.S", "a66e1ee4e122f60ac314a4c2dae182c46e361f9e70eef734f9f07e39e9d7fca5"),
        ("sysdeps/pthread/pthread_atfork.c", "065af9f96c363f4fde5e4ed3e2524727d52a84c4baf76b2eb48349350e5cb211"),
        ("sysdeps/aarch64/crti.S", "117c52965b97eec8b0be23c6eb778f74c941182d36c47d53c2ef278632508f86"),
        ("sysdeps/aarch64/crtn.S", "9347476744d07ea1b67ec44f5f6925e1dd9d1e2aac218b1c42f2c40cfc9999e6"),
        ("COPYING.LIB", "dc626520dcd53a22f727af3ee42c770e56c97a64fe3adb063799d8ab032fe551"),
    )),
    ("GCC", "gcc-mirror/gcc", "7da2f895bd3294cc3f6bd202c73bce78d71c73bf", (
        ("libgcc/config/aarch64/lse-init.c", "8613fa8777cb5796a35b5224b26690212cc717efe359df36fb601210f67e8f66"),
        ("libgcc/config/aarch64/lse.S", "a15b822fb145ec0305d7d9fbb5dbd9043e62552f93f0e2ea04e0dec7d15211d5"),
        ("libgcc/crtstuff.c", "aae037dc5d57342cfad14bbd951fd68527a0521d3196f6909cbfe7f03540818b"),
        ("COPYING.RUNTIME", "9d6b43ce4d8de0c878bf16b54d8e7a10d9bd42b75178153e3af6a815bdc90f74"),
        ("COPYING3", "8ceb4b9ee5adedde47b31e975c1d90c73ad27b6b165a1dcd80c7c545eb65b903"),
    )),
)


def check_sources(directory, fetch, notice):
    sections = []
    for project, repo, revision, sources in SOURCES:
        for path, digest in sources:
            url = f"https://raw.githubusercontent.com/{repo}/{revision}/{path}"
            data = read(directory, Path(path).name, url, digest, fetch, 100000)
            if not path.startswith("COPYING"):
                data = data[:data.index(b"*/") + 2] + b"\n"
            sections.append(f"===== {project} {path} =====\n".encode() + data + b"\n")
    expected = b"".join(sections) + b"End of supplemental runtime notices.\n"
    if notice[notice.index(b"===== "):] != expected:
        raise ValueError("Linux ARM64 notice sections differ from the pinned sources")


def read_inputs(directory, fetch):
    check_sources(directory, fetch, (ROOT / "licenses/z3-linux-arm64-runtime.txt").read_bytes())
    manifest = json.loads((ROOT / "src/z3-assets.json").read_bytes())["targets"]["linux-arm64"]
    if manifest["archiveHash"] != WHEEL or manifest["binaryHash"] != CLI:
        raise ValueError("Review changes to the Linux ARM64 wheel")
    wheel = read(directory, "z3-arm64.whl", manifest["url"], WHEEL, fetch)
    with zipfile.ZipFile(io.BytesIO(wheel)) as archive:
        binary = archive.read(manifest["member"])
    if sha(binary) != CLI:
        raise ValueError("Unexpected Linux ARM64 CLI")
    name = ARCHIVE + ".tar.xz"
    toolchain = read(directory, name, BASE + name, TOOLCHAIN, fetch, 150000000)
    paths = {f"{ARCHIVE}/aarch64-none-linux-gnu/libc/usr/lib64/{f}": f
             for f in ("crt1.o", "crti.o", "crtn.o", "libc_nonshared.a")}
    paths.update({f"{ARCHIVE}/lib/gcc/aarch64-none-linux-gnu/13.3.1/{f}": f
                  for f in ("crtbegin.o", "libgcc.a")})
    objects = {}
    with tarfile.open(fileobj=io.BytesIO(toolchain), mode="r|xz") as archive:
        for item in archive:
            if item.name in paths and item.isfile():
                objects[paths[item.name]] = archive.extractfile(item).read()
    archives = {
        "libc_nonshared.a": ["pthread_atfork.oS"],
        "libgcc.a": ["lse-init.o", "ldadd_4_3.o", "swp_1_4.o", "ldadd_4_4.o"],
    }
    for lib, members in archives.items():
        data = objects.pop(lib)
        for member in members:
            objects[member] = subprocess.check_output(["bsdtar", "-xOf", "-", member], input=data)
    return binary, objects


def page_bits(delta):
    if not -(1 << 20) <= delta < 1 << 20:
        raise ValueError("Page outside ADRP range")
    return ((delta & 3) << 29) | (((delta >> 2) & 0x7ffff) << 5)


def dynamic_slot(elf, name, plt):
    table = elf.get_section_by_name(".rela.plt" if plt else ".rela.dyn")
    symbols = elf.get_section(table["sh_link"])
    (index, entry), = [(i, r) for i, r in enumerate(table.iter_relocations())
                       if symbols.get_symbol(r["r_info_sym"]).name == name]
    slot = entry["r_offset"]
    if entry["r_info_type"] != (1026 if plt else 1025) or entry["r_addend"] or slot % 8:
        raise ValueError(f"Unexpected dynamic relocation for {name}")
    if not plt:
        return slot
    section = elf.get_section_by_name(".plt")
    offset = 32 + 16 * index
    address = section["sh_addr"] + offset
    expected = (0x90000010 | page_bits((slot >> 12) - (address >> 12)),
                0xf9400211 | ((slot & 4095) << 7), 0x91000210 | ((slot & 4095) << 10), 0xd61f0220)
    if struct.unpack_from("<4I", section.data(), offset) != expected:
        raise ValueError(f"PLT entry does not refer to {name}")
    return address


def patch_instruction(word, kind, pc, target):
    if kind in (275, 311):
        mask = 0x60ffffe0
        patch = page_bits((target >> 12) - (pc >> 12))
    elif kind in (277, 278, 286, 312):
        mask = 0x003ffc00
        if kind in (286, 312) and target % 8:
            raise ValueError("Unaligned 64-bit load")
        patch = (target & 4095) << (7 if kind in (286, 312) else 10)
    elif kind in (282, 283):
        mask = 0x03ffffff
        if not -(1 << 27) <= target - pc < 1 << 27 or (target - pc) % 4:
            raise ValueError("Invalid branch target")
        patch = ((target - pc) // 4) & mask
    else:
        raise ValueError(f"Unknown relocation {kind}")
    if word & mask:
        raise ValueError("Nonempty relocation field")
    return word | patch


def relocate(elf, body, offset, base, kind, name, addend):
    if offset < 0 or offset % 4 or offset + 4 > len(body):
        raise ValueError("Invalid relocation offset")
    if kind in (311, 312):
        target = dynamic_slot(elf, name, False)
    elif kind in (282, 283) and name in {"__gmon_start__", "__libc_start_main", "abort",
                                         "__getauxval", "__register_atfork"}:
        target = dynamic_slot(elf, name, True)
    else:
        if name == ".text":
            name = "call_weak_fn" if kind == 283 else "_start"
        elif name == ".bss":
            in_crt = base == symbol(elf, "deregister_tm_clones")["st_value"]
            name = "completed.0" if in_crt else "__aarch64_have_lse_atomics"
        elif name == ".tm_clone_table":
            name = "__TMC_END__"
        target = symbol(elf, name)["st_value"]
    word, = struct.unpack_from("<I", body, offset)
    patched = patch_instruction(word, kind, base + offset, target + addend)
    struct.pack_into("<I", body, offset, patched)


def compare(binary, objects):
    return compare_ranges(binary, objects, FUNCTIONS, relocate, (13, 480, 36))


def report(binary, objects):
    if sha(binary) != CLI:
        raise ValueError("Unexpected Linux ARM64 CLI")
    if sha((ROOT / "licenses/z3-linux-arm64-runtime.txt").read_bytes()) != NOTICE:
        raise ValueError("Review changes to the Linux ARM64 notice")
    return {"binarySha256": CLI, "wheelSha256": WHEEL, "noticeSha256": NOTICE,
            "toolchainSha256": TOOLCHAIN, "objectSha256": {name: sha(data) for name, data in objects.items()},
            "ranges": compare(binary, objects)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True)
    print(json.dumps(report(*read_inputs(args.directory, args.fetch)), indent=2, sort_keys=True))
