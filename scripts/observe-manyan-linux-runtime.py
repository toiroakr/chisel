import argparse
import hashlib
import io
import json
import os
import posixpath
import re
import struct
import subprocess
import tarfile
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory, TemporaryFile

from elftools.elf.constants import P_FLAGS, SH_FLAGS
from elftools.elf.elffile import ELFFile
from elftools.elf.enums import ENUM_RELOC_TYPE_AARCH64
from elftools.elf.relocation import RelocationSection

from manyan_calls import observations
from manyan_lse import HELPERS, verify_lse
from manyan_startup import STARTUP, verify_startup
from manyan_unwind import verify_unwind


PINS = {
    "amd64": {
        "snapshot": "20261204T125219Z",
        "release": ("manyan-0.33.2-linux-x86_64.tar.gz", "52b306060818a04acf505bb1a74297f07b41c19c21767b0ad45bf1b6ca657c4b"),
        "executable": "0310912a81fabd7b0dadae2e8b5ab1773b10a2cb00cd1f0cb5494cfc2bcc5362",
        "packages": {
            "libc6-dev_2.39-0ubuntu8.12_amd64.deb": "d81dd6dc9d515762cc93f338efa6219252acf3e2e87b5b89dd7dc517741e6eed",
            "libgcc-13-dev_13.3.0-6ubuntu2~24.04.1_amd64.deb": "cd689db2691edaa10f37329307292796bb599e722e0505c79e14caaa1fe9a93a",
        },
        "sources": {
            "glibc_2.39-0ubuntu8.12.dsc": "2dd63e1aef4623627bd67c1b8479baa585a68e98f27d2d4fe60d7cde57bcf7fc",
            "gcc-13_13.3.0-6ubuntu2~24.04.1.dsc": "86b4012c312ac13e3e092877719a62a5b5dbab082ae7e9680780a25c6a13ddc6",
        },
        "machine": "EM_X86_64",
        "counts": (84, 29),
    },
    "arm64": {
        "snapshot": "20261218T115810Z",
        "release": ("manyan-0.33.2-linux-arm64.tar.gz", "180da58b68b91313061467be95211468c0d2c5f07ed056a4ddf304913288a5ec"),
        "executable": "5aaa6d32dd86c6916a26f0a9da71dd5a747cb8d8c372e97def925f1fcdfaf919",
        "packages": {
            "libc6-dev_2.39-0ubuntu8.13_arm64.deb": "36fa41ee151b706365f87075c58a531d80dded104d453d1c4d1d759a2ccbf667",
            "libgcc-13-dev_13.3.0-6ubuntu2~24.04.2_arm64.deb": "adca1bc1b7e050e438768a0d5c3c1ceee1823ae7d9ee2e1ec1ae98255a943eeb",
        },
        "sources": {
            "glibc_2.39-0ubuntu8.13.dsc": "94247f84ef4e06270320dfffbc608d7fefa5f3afa5426a1699e87ca9aedbe28b",
            "gcc-13_13.3.0-6ubuntu2~24.04.2.dsc": "ecb2742f6afe4629ea8302c7d7def886c43104bd452005b612cd141cba9096c4",
        },
        "machine": "EM_AARCH64",
        "counts": (236, 117),
    },
}
LIBRARIES = {"libc.a", "libm-2.39.a", "libmvec.a", "libgcc.a", "libgcc_eh.a"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pinned_file(path, expected, origin=None):
    if origin and not path.exists():
        with NamedTemporaryFile(dir=path.parent, prefix=path.name + ".", delete=False) as handle:
            pending = Path(handle.name)
        try:
            subprocess.run(["curl", "--fail", "--location", "--silent", "--show-error",
                            "--retry", "2", "--max-time", "150", "--output", pending,
                            origin + path.name], check=True)
            data = pinned_file(pending, expected)
            pending.replace(path)
            return data
        finally:
            pending.unlink(missing_ok=True)
    data = path.read_bytes()
    if digest(data) != expected:
        raise ValueError(f"Digest mismatch for {path}")
    return data


def package_members(data):
    [archive] = [entry for name, entry in ar_members(data) if name == "data.tar.zst"]
    # Two full pipes can leave Python and zstd blocked on writes on macOS.
    with TemporaryFile() as source:
        source.write(archive)
        source.seek(0)
        decompressed = subprocess.check_output(["zstd", "-d", "-c"], stdin=source, timeout=60)
    with tarfile.open(fileobj=io.BytesIO(decompressed)) as package:
        for member in package:
            name = Path(member.name).name
            if member.isfile() and name in LIBRARIES | STARTUP:
                yield name, package.extractfile(member).read()


def ar_members(data):
    if not data.startswith(b"!<arch>\n"):
        raise ValueError("Expected a normal ar archive")
    offset, names = 8, b""
    while offset < len(data):
        header = data[offset:offset + 60]
        if header[58:] != b"`\n":
            raise ValueError("Invalid ar entry")
        name = header[:16].strip()
        size = int(header[48:58])
        start = offset + 60
        entry = data[start:start + size]
        if len(entry) != size:
            raise ValueError("Truncated ar entry")
        offset = start + size + size % 2
        if name == b"//":
            names = entry
        elif name not in (b"/", b"/SYM64/"):
            if name.startswith(b"/"):
                pos = int(name[1:])
                end = names.index(b"/\n", pos)
                name = names[pos:end]
            else:
                name = name.rstrip(b"/")
            yield name.decode("ascii"), entry


def readonly(section, segments):
    flags = section["sh_flags"]
    excluded = (SH_FLAGS.SHF_WRITE | SH_FLAGS.SHF_EXECINSTR | SH_FLAGS.SHF_TLS |
                SH_FLAGS.SHF_COMPRESSED | SH_FLAGS.SHF_EXCLUDE)
    if section["sh_type"] != "SHT_PROGBITS" or not flags & SH_FLAGS.SHF_ALLOC or flags & excluded:
        return False
    if segments is None:
        return True
    for segment in segments:
        delta = section["sh_offset"] - segment["p_offset"]
        if (segment["p_type"] == "PT_LOAD" and segment["p_flags"] & P_FLAGS.PF_R
                and not segment["p_flags"] & P_FLAGS.PF_W
                and delta >= 0 and delta + section["sh_size"] <= min(segment["p_filesz"], segment["p_memsz"])
                and segment["p_vaddr"] + delta == section["sh_addr"]):
            return True
    return False


def symbols(data, machine, object_file):
    elf = ELFFile(io.BytesIO(data))
    if elf["e_machine"] != machine:
        raise ValueError("Unexpected ELF architecture")
    segments = None if object_file else list(elf.iter_segments())
    sections = {}
    relocations = defaultdict(list)
    if object_file:
        for section in elf.iter_sections():
            if isinstance(section, RelocationSection):
                relocations[section["sh_info"]].extend(reloc["r_offset"] for reloc in section.iter_relocations())
    table = elf.get_section_by_name(".symtab")
    if table is None and object_file:
        return
    all_sources = {symbol.name for symbol in table.iter_symbols() if symbol["st_info"]["type"] == "STT_FILE"}
    object_source = next(iter(all_sources)) if object_file and len(all_sources) == 1 else None
    source = None
    for symbol in table.iter_symbols():
        kind = symbol["st_info"]["type"]
        if kind == "STT_FILE":
            source = symbol.name
        index, length = symbol["st_shndx"], symbol["st_size"]
        if kind not in ("STT_FUNC", "STT_OBJECT") or not isinstance(index, int) or not length:
            continue
        if kind == "STT_OBJECT" and (not symbol.name or not readonly(elf.get_section(index), segments)):
            continue
        if index not in sections:
            section = elf.get_section(index)
            sections[index] = (section["sh_addr"], section.data())
        address, code = sections[index]
        start = symbol["st_value"] - address
        window = code[start:start + length]
        if start < 0 or len(window) != length:
            raise ValueError("Symbol lies outside its section")
        attributed_source = source if symbol["st_info"]["bind"] == "STB_LOCAL" else object_source
        yield (kind, symbol.name, length), attributed_source, window, any(
            start - 8 < position < start + length for position in relocations[index]
        )


def correlations(members, symbol_index, linked_sources):
    matches = defaultdict(list)
    for identity, candidates in members.items():
        linked = symbol_index[identity]
        if len(candidates) != 1 or len(linked) != 1:
            continue
        [(library, member, source, code, relocated)] = candidates
        [(binary_source, binary_code)] = linked
        kind, name, length = identity
        if kind == "STT_OBJECT" and len(set(code)) < 4:
            continue
        matching_label = {source, member} & linked_sources
        if (not relocated and matching_label and (binary_source is None or binary_source in matching_label)
                and len(code) >= 16 and code == binary_code):
            matches[kind].append({
                "archive": library, "member": member, "source": source,
                "symbol": name, "length": length, "sha256": digest(code),
                "fileMarkers": sorted(matching_label),
                "localFileContext": binary_source in matching_label,
            })
    return matches


def decimal_tables():
    limbs = bytearray()
    powers = bytearray()
    for i in range(15):
        value = 10 ** (1 << i)
        size = 1 + (value.bit_length() + 63) // 64
        previous = (value // 10).bit_length() if i else 0
        powers.extend(struct.pack("<Qqii", len(limbs) // 8, size, value.bit_length(), previous))
        limbs.extend((value << 64).to_bytes(size * 8, "little"))
    return {
        "__tens": ("fpioconst.o", bytes(limbs)),
        "_fpioconst_pow10": ("fpioconst.o", bytes(powers)),
        "_tens_in_limb": ("tens_in_limb.o", struct.pack("<20Q", 0, *(10**n for n in range(1, 20)))),
    }


def check_decimal_tables(members, symbol_index, linked_sources):
    result = {}
    for name, (member, data) in decimal_tables().items():
        key = ("STT_OBJECT", name, len(data))
        original = members.get(key, [])
        linked = symbol_index.get(key, [])
        if (len(original) != 1 or original[0][:2] != ("libc.a", member)
                or original[0][3:] != (data, False) or linked != [(None, data)]):
            raise ValueError(f"Unexpected decimal table {name}")
        result[name] = {"length": len(data), "sha256": digest(data), "member": member,
                        "memberMarkerPresent": member in linked_sources}
    return result


def correlate(spec, inputs, fetch, calls=None):
    snapshot = f"https://snapshot.ubuntu.com/ubuntu/{spec['snapshot']}/pool/main/g/"
    release_origin = "https://github.com/soasme/manyan/releases/download/v0.33.2/"
    archive, release_hash = spec["release"]
    release = pinned_file(inputs / archive, release_hash, release_origin if fetch else None)
    with tarfile.open(fileobj=io.BytesIO(release)) as bundle:
        [member] = [member for member in bundle if member.isfile() and Path(member.name).name == "manyan"]
        executable = bundle.extractfile(member).read()
    if digest(executable) != spec["executable"]:
        raise ValueError("Unexpected Manyan executable")
    linked_table = ELFFile(io.BytesIO(executable)).get_section_by_name(".symtab")
    linked_sources = {symbol.name for symbol in linked_table.iter_symbols() if symbol["st_info"]["type"] == "STT_FILE"}
    symbol_index = defaultdict(list)
    for key, source, code, _ in symbols(executable, spec["machine"], False):
        symbol_index[key].append((source, code))
    members = defaultdict(list)
    objects_by_function = {}
    inventory = {}
    startup = {}
    atomics = []
    for package, expected in spec["packages"].items():
        source_dir = "glibc" if package.startswith("libc6-dev_") else "gcc-13"
        path = inputs / package
        data = pinned_file(path, expected, f"{snapshot}{source_dir}/" if fetch else None)
        for library, archive in package_members(data):
            if library in STARTUP:
                if library in startup or (library == "crtbeginT.o") != (source_dir == "gcc-13"):
                    raise ValueError(f"Unexpected startup object {library} in {package}")
                startup[library] = archive
                continue
            if library in inventory:
                raise ValueError(f"Duplicate library {library}")
            inventory[library] = digest(archive)
            if library == "libgcc_eh.a":
                verify_unwind(executable, ar_members(archive))
            for member, object_bytes in ar_members(archive):
                if library == "libgcc.a" and (member in HELPERS or member == "lse-init.o"):
                    atomics.append((member, object_bytes))
                if not object_bytes.startswith(b"\x7fELF"):
                    continue
                for key, source, code, relocated in symbols(object_bytes, spec["machine"], True):
                    if key in symbol_index:
                        members[key].append((library, member, source, code, relocated))
                        if key[0] == "STT_FUNC" and key[2] >= 16 and relocated:
                            objects_by_function[key] = object_bytes
    if set(inventory) != LIBRARIES:
        raise ValueError("Incomplete library inventory")
    verify_startup(executable, startup)
    records, summary, tls_summary = observations(executable, objects_by_function, members, symbol_index, linked_sources)
    check_branch_members(records["records"], spec["machine"])
    check_additional_members(records["records"], spec["machine"])
    if spec["machine"] == "EM_AARCH64":
        check_syscall_branches(records["records"], executable)
        verify_thunderx2(executable, members, objects_by_function)
    check_tls_members(records["tlsRecords"], GLIBC_SINGLE_NOTICES | LEADING_COMMENTS.keys())
    if calls is not None:
        calls.write_text(json.dumps(records, indent=2, sort_keys=True) + "\n")
    observed = correlations(members, symbol_index, linked_sources)
    matches = observed["STT_FUNC"]
    objects = observed["STT_OBJECT"]
    counts = Counter(match["archive"] for match in matches)
    member_count = len({(match["archive"], match["member"]) for match in matches})
    if (len(matches), member_count) != spec["counts"]:
        raise ValueError("Unexpected archive-member correlation count")
    check_numeric_members(matches, spec["machine"])
    check_function_members(matches, AMD64_MEMBERS if spec["machine"] == "EM_X86_64" else ARM64_MEMBERS)
    sources, parser = source_payloads(
        spec, inputs, snapshot if fetch else None, objects, matches, records["records"], members, symbol_index,
        executable, atomics,
    )
    return {
        "archives": inventory,
        "branchComparison": summary,
        "tlsComparison": tls_summary,
        "executableSha256": spec["executable"],
        "matchingFunctions": dict(counts),
        "matchingMembers": member_count,
        "matches": matches,
        "readOnlyObjects": objects,
        "matchingReadOnlyObjects": dict(Counter(row["archive"] for row in objects)),
        "matchingDataMembers": len({(row["archive"], row["member"]) for row in objects}),
        "packageSha256": spec["packages"],
        "releaseSha256": release_hash,
        "snapshot": spec["snapshot"],
        "sources": sources,
        "pluralParser": parser,
        "decimalTables": check_decimal_tables(members, symbol_index, linked_sources),
    }


def notice_files(data, names):
    with tarfile.open(fileobj=io.BytesIO(data), mode="r|*") as archive:
        found = {}
        for entry in archive:
            if entry.name not in names:
                continue
            if not entry.isfile() or entry.name in found:
                raise ValueError(f"Invalid notice member {entry.name}")
            found[entry.name] = archive.extractfile(entry).read()
    if set(found) != set(names):
        raise ValueError(f"Missing archive members: {sorted(set(names) - found.keys())}")
    return found


GCC_RUNTIME_SOURCES = {
    "gcc-13.3.0/libgcc/" + name for name in (
        "unwind-c.c", "unwind-pe.h", "unwind-generic.h",
        "crtstuff.c", "unwind-dw2.c", "unwind.inc", "unwind-dw2-fde-dip.c", "unwind-dw2-fde.c",
        "unwind-dw2-btree.h", "libgcc2.c", "libgcc2.h", "config/aarch64/sfp-exceptions.c",
        "config/aarch64/sfp-machine.h",
        "config/aarch64/lse.S", "config/aarch64/lse-init.c", "config/i386/sfp-exceptions.c",
        "unwind-dw2.h", "unwind-dw2-fde.h", "unwind-dw2-execute_cfa.h", "unwind-compat.h",
        "gbl-ctors.h", "gthr.h", "gthr-posix.h",
        "config/aarch64/linux-unwind.h", "config/aarch64/aarch64-unwind.h",
        "config/i386/linux-unwind.h", "config/i386/shadow-stack-unwind.h",
    )
} | {"gcc-13.3.0/include/dwarf2.h", "gcc-13.3.0/include/dwarf2.def"}


SOFT_FP_SOURCES = {
    "gcc-13.3.0/libgcc/soft-fp/" + name for name in (
        "addtf3.c", "letf2.c", "multf3.c", "unordtf2.c", "soft-fp.h", "quad.h",
        "op-1.h", "op-2.h", "op-4.h", "op-8.h", "op-common.h",
    )
} | {"gcc-13.3.0/include/longlong.h"}


STRING_SYMBOLS = {
    "memcmp": "memcmp", "strchr": "strchr", "strchrnul": "__strchrnul", "strcmp": "strcmp",
    "strcpy": "strcpy", "strncmp": "strncmp", "strnlen": "__strnlen", "strrchr": "strrchr",
}

ARM_STRING_FILES = {f"glibc-2.39/sysdeps/aarch64/{stem}.S": stem for stem in STRING_SYMBOLS}

ARM_RUNTIME = {
    "__mtag_tag_region": ("__libc_mtag_tag_region",),
    "__mtag_tag_zero_region": ("__libc_mtag_tag_zero_region",),
    "dl-tlsdesc": ("_dl_tlsdesc_undefweak",),
}
MEMORY_SYMBOLS = {
    **ARM_RUNTIME,
    "stpcpy": ("__stpcpy",),
    **{stem: ("__" + stem,) for stem in (
        "memchr_generic", "memchr_nosimd", "memcpy_mops", "memmove_mops",
        "memset_a64fx", "memset_emag", "memset_generic", "memset_kunpeng",
        "memset_mops", "memset_zva64", "strlen_asimd", "strlen_generic",
    )},
    **{"memcpy_" + cpu: ("__memcpy_" + cpu, "__memmove_" + cpu)
       for cpu in ("a64fx", "generic", "sve", "thunderx")},
    "memcpy_thunderx2": ("__memmove_thunderx2",),
}
ARM_ROOT = "glibc-2.39/sysdeps/aarch64/"
MEMORY_UNITS = {stem: (f"{stem}.S" if stem == "stpcpy" or stem in ARM_RUNTIME else f"multiarch/{stem}.S")
                for stem in MEMORY_SYMBOLS}
MEMORY_FILES = {ARM_ROOT + name for name in (
    *MEMORY_UNITS.values(), "memchr.S", "memcpy.S", "memset.S", "memset-reg.h", "strlen.S",
)}

LOCALE_TABLE_FILES = {
    "glibc-2.39/iconv/gconv_builtin.h", "glibc-2.39/iconv/gconv_conf.c",
    "glibc-2.39/locale/categories.def", "glibc-2.39/locale/setlocale.c",
}
FUNCTION_NOTICES = {
    "glibc-2.39/" + path for path in (
        "csu/check_fds.c", "csu/libc-tls.c", "elf/dl-addr-obj.c", "elf/dl-cache.c", "elf/dl-debug.c",
        "elf/dl-lookup-direct.c", "elf/dl-sort-maps.c", "elf/dl-sym.c", "elf/dl-tls.c",
        "elf/dl-tunables.c", "elf/dl-tunables.h", "include/file_change_detection.h",
        "include/loop_unroll.h", "intl/hash-string.c", "intl/hash-string.h",
        "io/file_change_detection.c", "locale/coll-lookup.c", "locale/coll-lookup.h",
        "malloc/alloc_buffer_alloc_array.c", "misc/tsearch.c", "nptl/alloca_cutoff.c",
        "nptl/cleanup_compat.c", "nptl/events.c", "nptl/lowlevellock.c", "nptl/pthread_attr_getstack.c",
        "nptl/pthread_join_common.c", "nptl/pthread_kill.c", "nptl/pthread_once.c",
        "nptl/pthread_self.c", "nscd/nscd_gethst_r.c", "nss/nss_hash.c", "posix/execvpe.c",
        "posix/sched_cpucount.c", "posix/spawn_faction_init.c", "resolv/ns_samebinaryname.c",
        "stdio-common/grouping_iterator.c", "stdio-common/printf_buffer_as_file.c",
        "stdio-common/printf_buffer_to_file.c", "stdio-common/wprintf_buffer_as_file.c",
        "stdio-common/wprintf_buffer_to_file.c", "string/strcasecmp.c", "string/strcasecmp_l.c",
        "string/strncase.c", "string/strncase_l.c", "sysdeps/aarch64/libc-tls.c",
        "sysdeps/nptl/lowlevellock.h", "time/era.c", "wcsmbs/wcschr.c", "wcsmbs/wcschrnul.c",
        "wcsmbs/wcslen.c", "wcsmbs/wmemchr.c", "wcsmbs/wmemset.c", "wctype/iswctype.c",
        "wctype/towctrans.c",
    )
}
FUNCTION_MEMBERS = {Path(path).stem + ".o" for path in FUNCTION_NOTICES if path.endswith(".c")} - {
    "strcasecmp.o", "strncase.o",
}
AMD64_MEMBERS = {
    "dl-cache.o", "dl-sort-maps.o", "dl-tunables.o", "era.o", "grouping_iterator.o",
    "nscd_gethst_r.o", "printf_buffer_to_file.o", "pthread_join_common.o", "pthread_once.o", "tsearch.o",
}
ARM64_MEMBERS = FUNCTION_MEMBERS - {"pthread_join_common.o"}


def check_function_members(matches, expected):
    observed = {row["member"] for row in matches if row["archive"] == "libc.a"}
    if observed & FUNCTION_MEMBERS != expected:
        raise ValueError("Unexpected glibc function member inventory")


NUMERIC_NOTICES = {
    "glibc-2.39/" + path for path in (
        "stdlib/add_n.c", "stdlib/addmul_1.c", "stdlib/cmp.c", "stdlib/gmp-impl.h", "stdlib/gmp.h",
        "stdlib/longlong.h", "stdlib/lshift.c", "stdlib/mul_1.c", "stdlib/sub_n.c", "stdlib/submul_1.c",
        "sysdeps/aarch64/fpu/s_llround.c", "sysdeps/ieee754/dbl-64/dbl2mpn.c",
        "sysdeps/ieee754/dbl-64/e_sqrt.c", "sysdeps/ieee754/dbl-64/lgamma_product.c",
        "sysdeps/ieee754/dbl-64/math_err.c", "sysdeps/ieee754/dbl-64/mpn2dbl.c",
        "sysdeps/ieee754/flt-32/mpn2flt.c", "sysdeps/ieee754/ldbl-128/ldbl2mpn.c",
        "sysdeps/ieee754/ldbl-128/mpn2ldbl.c", "sysdeps/unix/syscall-template.S",
        "sysdeps/unix/sysv/linux/aarch64/sysdep.h",
    )
}
MATH_MEMBERS = {"math_err.o", "e_sqrt.o", "s_llround.o", "lgamma_product.o"}
MP_MEMBERS = {Path(name).stem + ".o" for name in NUMERIC_NOTICES if name.endswith(".c")} - MATH_MEMBERS
SYSCALL_MEMBERS = {"getpid.o", "getgid.o", "getuid.o"}


def numeric_members(machine):
    if machine == "EM_X86_64":
        return {("libm-2.39.a", "math_err.o")}
    if machine != "EM_AARCH64":
        raise ValueError("Unknown numeric comparison target")
    return ({("libc.a", member) for member in MP_MEMBERS | SYSCALL_MEMBERS}
            | {("libm-2.39.a", member) for member in MATH_MEMBERS})


def check_numeric_members(matches, machine):
    names = MP_MEMBERS | SYSCALL_MEMBERS | MATH_MEMBERS
    rows = {(m["archive"], m["member"]) for m in matches if m["member"] in names}
    if rows != numeric_members(machine):
        raise ValueError("Unexpected glibc numeric or syscall members")


SHARED_BRANCH_SOURCES = {
    "dlfcn/dlsym.c", "dlfcn/dlvsym.c", "elf/dl-catch.c", "elf/dl-deps.c", "elf/dl-exception.c",
    "elf/dl-libc.c", "elf/dl-version.c", "iconv/gconv_charset.c", "iconv/gconv_db.c", "inet/idna.c",
    "nptl/pthread_cancel.c", "nptl/tpp.c", "nscd/nscd_helper.c", "nss/nss_files_data.c",
    "stdio-common/printf_fp.c", "stdio-common/printf_fphex.c", "stdio-common/vfscanf-internal.c",
    "stdlib/qsort.c", "sysdeps/unix/sysv/linux/clone-internal.c", "sysdeps/unix/sysv/linux/ifaddrs.c",
}
X64_BRANCH_SOURCES = {
    "dlfcn/dlinfo.c", "dlfcn/dlmopen.c", "dlfcn/dlopen.c", "nscd/nscd_getserv_r.c",
    "sysdeps/unix/sysv/linux/getsysstats.c", "time/strftime_l.c", "wcsmbs/wcsmbsload.c",
}
ARM64_BRANCH_SOURCES = {
    "dlfcn/dladdr.c", "dlfcn/dladdr1.c", "iconv/gconv_close.c", "nptl/cancellation.c",
    "nptl/libc-cleanup.c", "nptl/nptl_free_tcb.c", "nptl/pthread_attr_destroy.c",
    "nptl/pthread_attr_init.c", "nptl/pthread_attr_setsigmask_internal.c", "nptl/pthread_join.c",
    "nptl/pthread_mutex_unlock.c", "nptl/pthread_setcancelstate.c", "nss/digits_dots.c",
    "nss/nss_files/files-alias.c", "nss/nss_files/files-ethers.c", "nss/nss_files/files-grp.c",
    "nss/nss_files/files-netgrp.c", "nss/nss_files/files-network.c", "nss/nss_files/files-proto.c",
    "nss/nss_files/files-pwd.c", "nss/nss_files/files-rpc.c", "nss/nss_files/files-service.c",
    "nss/nss_files/files-sgrp.c", "nss/nss_files/files-spwd.c", "nss/nsswitch.c",
    "sysdeps/unix/sysv/linux/if_index.c",
}

BRANCH_NOTICES = {
    "glibc-2.39/" + path for path in SHARED_BRANCH_SOURCES | X64_BRANCH_SOURCES | ARM64_BRANCH_SOURCES
}


def check_branch_members(records, machine):
    specific = {"EM_X86_64": X64_BRANCH_SOURCES, "EM_AARCH64": ARM64_BRANCH_SOURCES}[machine]
    expected = {("libc.a", Path(path).stem + ".o") for path in SHARED_BRANCH_SOURCES | specific}
    names = {Path(path).stem + ".o" for path in BRANCH_NOTICES}
    observed = {(row["lib"], row["member"]) for row in records if row["member"] in names}
    if observed != expected:
        raise ValueError("Unexpected glibc branch comparison members")


READ_ONLY_NOTICES = {
    "glibc-2.39/" + path for path in (
        "csu/libc-start.c", "elf/dl-find_object.c", "elf/dl-lookup.c", "elf/dl-misc.c", "elf/dl-open.c",
        "elf/dl-support.c", "iconv/gconv_dl.c", "iconv/gconv_simple.c", "intl/dcigettext.c",
        "locale/bits/locale.h", "locale/langinfo.h",
        "locale/findlocale.c", "locale/loadarchive.c", "locale/loadlocale.c", "locale/localeinfo.h",
        "nptl/pthread_create.c", "nptl/pthread_mutex_lock.c", "nss/databases.def", "nss/function.def",
        "nss/nss_database.c", "nss/nss_files/files-hosts.c", "nss/nss_module.c", "resolv/res_hconf.c",
        "resolv/resolv_conf.c", "stdio-common/errname.c", "stdio-common/itoa-digits.c",
        "stdio-common/itoa-udigits.c", "stdio-common/itowa-digits.c",
        "stdio-common/vfprintf-internal.c", "stdlib/strtol_l.c", "sysdeps/posix/tempname.c",
        "sysdeps/unix/sysv/linux/aarch64/dl-procinfo.c", "sysdeps/unix/sysv/linux/malloc-hugepages.c",
        "sysdeps/unix/sysv/linux/x86_64/____longjmp_chk.S", "sysdeps/x86/dl-cacheinfo.h",
        "sysdeps/x86/dl-procinfo.c", "sysdeps/x86_64/dl-procinfo.c", "time/tzfile.c",
    )
}
ADDITIONAL_SOURCES = {
    "glibc-2.39/" + path for path in (
        "debug/longjmp_chk.c", "debug/read_chk.c", "debug/vfprintf_chk.c", "debug/vsnprintf_chk.c",
        "intl/dcgettext.c", "libio/memstream.c", "malloc/alloc_buffer_allocate.c",
        "misc/allocate_once.c", "misc/mkdtemp.c", "nptl/unwind.c", "posix/spawn.c",
        "posix/spawn_faction_addclose.c", "posix/spawn_faction_adddup2.c",
        "posix/spawn_faction_destroy.c", "posix/spawn_valid_fd.c", "posix/waitpid.c",
        "setjmp/longjmp.c", "setjmp/sigjmp.c", "stdio-common/_itoa.c", "stdio-common/getline.c",
        "stdio-common/printf-parse.h", "stdio-common/reg-printf.c",
        "stdio-common/vfprintf-process-arg.c", "stdlib/mul_n.c", "stdlib/strtod_l.c",
        "stdlib/strtof_l.c", "stdlib/strtold_l.c", "stdlib/strtoul_l.c", "string/strndup.c",
        "string/strpbrk.c", "string/strsep.c", "string/strtok_r.c", "sysdeps/aarch64/dl-trampoline.S",
        "sysdeps/aarch64/tlsdesc.c", "sysdeps/nptl/jmp-unwind.c", "sysdeps/unix/bsd/tcsetpgrp.c",
        "sysdeps/unix/sysv/linux/aarch64/clone.S", "sysdeps/unix/sysv/linux/aarch64/clone3.S",
        "sysdeps/unix/sysv/linux/aarch64/ioctl.S", "sysdeps/unix/sysv/linux/aarch64/syscall.S",
        "sysdeps/unix/sysv/linux/lstat64.c", "sysdeps/unix/sysv/linux/opendir.c",
        "sysdeps/unix/sysv/linux/rewinddir.c", "sysdeps/unix/sysv/linux/stat64.c",
        "time/lc-time-cleanup.c", "time/localtime.c", "wcsmbs/wcsnlen.c",
    )
}

LINUX_SYSTEM_NOTICES = {
    f"glibc-2.39/sysdeps/unix/sysv/linux/{stem}.c" for stem in (
        "accept", "brk", "check_native", "check_pf", "clock", "clock_gettime", "clock_nanosleep", "close",
        "connect", "dl-early_allocate", "dl-origin", "fcntl64", "fcntl_nocancel", "fdopendir", "getclktck",
        "getcwd", "getdtsz", "getpagesize", "getrandom", "ifreq", "libc_fatal", "mremap", "open64", "openat64",
        "poll", "read", "readonly-area", "readv", "recvfrom", "recvmsg", "send", "sendmmsg", "sendto", "spawni",
        "sysconf", "tcgetattr", "time", "wait4", "write", "writev",
    )
}
LINUX_SYSTEM_VARIANTS = {
    "glibc-2.39/sysdeps/posix/getcwd.c",
    "glibc-2.39/sysdeps/posix/getdtsz.c",
    "glibc-2.39/sysdeps/posix/libc_fatal.c",
    "glibc-2.39/sysdeps/posix/sysconf.c",
    "glibc-2.39/sysdeps/unix/sysv/linux/aarch64/sysconf.c",
    "glibc-2.39/sysdeps/unix/sysv/linux/x86/sysconf.c",
    "glibc-2.39/sysdeps/unix/sysv/linux/x86/time.c",
}


LINKED_LIBC_NOTICES = {
    "glibc-2.39/" + name for name in (
        "assert/__libc_assert_fail.c", "ctype/ctype-info.c", "debug/asprintf_chk.c", "debug/chk_fail.c",
        "debug/fortify_fail.c", "debug/fprintf_chk.c", "debug/printf_chk.c", "debug/snprintf_chk.c",
        "debug/sprintf_chk.c", "debug/stack_chk_fail.c", "debug/stpcpy_chk.c", "dlfcn/dlclose.c",
        "dlfcn/dlerror.c", "dlfcn/libc_dlerror_result.c", "elf/dl-addr.c", "elf/dl-call-libc-early-init.c",
        "elf/dl-call_fini.c", "elf/dl-close.c", "elf/dl-object.c", "elf/dl-scope.c", "elf/dl-setup_hash.c",
        "elf/libc_early_init.c", "elf/rtld_static_init.c", "iconv/gconv.c", "iconv/gconv_builtin.c",
        "iconv/gconv_cache.c", "iconv/gconv_open.c", "iconv/gconv_trans.c", "inet/idna_name_classify.c",
        "inet/inet6_scopeid_pton.c", "intl/finddomain.c", "intl/loadmsgcat.c", "intl/localealias.c",
        "intl/plural-exp.c", "libio/fputc.c", "libio/fseek.c", "libio/fseeko.c", "libio/ftello.c", "libio/getc.c",
        "libio/iofclose.c", "libio/iofdopen.c", "libio/iofflush.c", "libio/iofgetpos.c", "libio/iofputs.c",
        "libio/iofread.c", "libio/iofsetpos.c", "libio/ioftell.c", "libio/iofwrite.c", "libio/iogetdelim.c",
        "libio/iopopen.c", "libio/ioputs.c", "libio/ioseekoff.c", "libio/ioseekpos.c", "libio/ioungetc.c",
        "libio/iovsprintf.c", "libio/putc.c", "libio/rewind.c", "libio/vtables.c", "locale/lc-ctype.c",
        "locale/uselocale.c", "malloc/alloc_buffer_copy_bytes.c", "malloc/alloc_buffer_copy_string.c",
        "malloc/alloc_buffer_create_failure.c", "malloc/dynarray_at_failure.c", "malloc/thread-freeres.c",
        "misc/init-misc.c", "nptl/futex-internal.c", "nptl/nptl-stack.c", "nptl/nptl_setxid.c",
        "nptl/pthread_attr_copy.c", "nptl/pthread_attr_setaffinity.c", "nptl/pthread_cleanup_upto.c",
        "nptl/pthread_getaffinity.c", "nptl/pthread_getattr_default_np.c", "nptl/pthread_getattr_np.c",
        "nptl/pthread_getspecific.c", "nptl/pthread_key_create.c", "nptl/pthread_key_delete.c",
        "nptl/pthread_mutex_conf.c", "nptl/pthread_mutex_trylock.c", "nptl/pthread_rwlock_init.c",
        "nptl/pthread_rwlock_rdlock.c", "nptl/pthread_rwlock_unlock.c", "nptl/pthread_rwlock_wrlock.c",
        "nptl/pthread_setspecific.c", "nptl/pthread_sigmask.c", "nscd/nscd_getai.c", "nss/fgetgrent_r.c",
        "nss/fgetpwent_r.c", "nss/gethstbynm2_r.c", "nss/hosts-lookup.c", "nss/nss_action.c",
        "nss/nss_action_parse.c", "nss/nss_fgetent_r.c", "nss/nss_files/files-initgroups.c",
        "nss/nss_files_fopen.c", "nss/nss_files_functions.c", "nss/nss_parse_line_result.c",
        "nss/service-lookup.c", "posix/execlp.c", "posix/execvp.c", "posix/fork.c", "posix/register-atfork.c",
        "resolv/ns_rr_cursor_next.c", "resolv/nss_dns/dns-canon.c", "resolv/nss_dns_functions.c",
        "resolv/res-noaaaa.c", "resolv/res_get_nsaddr.c", "resolv/resolv_context.c", "stdio-common/asprintf.c",
        "stdio-common/fxprintf.c", "stdio-common/isoc23_sscanf.c", "stdio-common/isoc99_fscanf.c",
        "stdio-common/printf-parsemb.c", "stdio-common/printf_buffer_flush.c",
        "stdio-common/printf_buffer_pad_1.c", "stdio-common/printf_buffer_putc_1.c",
        "stdio-common/printf_buffer_puts_1.c", "stdio-common/printf_buffer_write.c",
        "stdio-common/printf_function_invoke.c", "stdio-common/reg-modifier.c", "stdio-common/reg-type.c",
        "stdio-common/snprintf.c", "stdio-common/translated_number_width.c", "stdio-common/wprintf_buffer_flush.c",
        "stdio-common/wprintf_buffer_pad_1.c", "stdio-common/wprintf_buffer_putc_1.c",
        "stdio-common/wprintf_buffer_write.c", "stdio-common/wprintf_function_invoke.c", "stdlib/abort.c",
        "stdlib/cxa_atexit.c", "stdlib/divrem.c", "stdlib/exit.c", "stdlib/getenv.c", "stdlib/grouping.c",
        "stdlib/mul.c", "stdlib/secure-getenv.c", "stdlib/strtod_nan.c", "stdlib/strtof_nan.c",
        "stdlib/strtold_nan.c", "string/argz-addsep.c", "string/argz-ctsep.c", "string/strdup.c",
        "string/strtok.c", "sysdeps/unix/sysv/linux/clone-pidfd-support.c",
        "sysdeps/unix/sysv/linux/closefrom_fallback.c", "sysdeps/unix/sysv/linux/netlink_assert_response.c",
        "sysdeps/unix/sysv/linux/open64_nocancel.c", "sysdeps/unix/sysv/linux/openat64_nocancel.c",
        "sysdeps/unix/sysv/linux/setvmaname.c", "time/alt_digit.c", "time/offtime.c", "time/tzset.c",
        "wcsmbs/btowc.c", "wcsmbs/mbrlen.c", "wcsmbs/mbrtowc.c", "wcsmbs/mbsrtowcs.c", "wcsmbs/mbsrtowcs_l.c",
        "wcsmbs/wcsrtombs.c", "wcsmbs/wmemcpy.c", "wcsmbs/wmemmove.c", "wcsmbs/wmempcpy.c", "wctype/wctrans.c",
        "wctype/wctype.c",
    )
}

DATA_NOTICES = {
    "glibc-2.39/" + name for name in (
        "csu/errno.c", "elf/dl-debug-symbols.S", "elf/enbl-secure.c", "inet/herrno.c", "inet/in6_addr.c",
        "libio/stdio.c", "locale/C-address.c", "locale/C-identification.c", "locale/C-measurement.c",
        "locale/C-messages.c", "locale/C-monetary.c", "locale/C-name.c", "locale/C-numeric.c",
        "locale/C-paper.c", "locale/C-telephone.c", "locale/C-time.c", "locale/global-locale.c",
        "locale/lc-collate.c", "locale/lc-numeric.c", "locale/xlocale.c", "misc/single_threaded.c",
        "misc/sys/single_threaded.h", "nptl/nptl_nthreads.c", "nptl/pthread_keys.c", "nptl/vars.c",
        "stdio-common/errlist.c", "sysdeps/unix/sysv/linux/errlist-compat-data.h",
        "sysdeps/x86_64/multiarch/varshift.c", "sysdeps/x86_64/multiarch/varshift.h",
        "sysdeps/x86_64/varshift.c",
    )
}

ERROR_NOTICES = {
    "glibc-2.39/" + name for name in (
        "include/array_length.h", "intl/libintl.h", "stdio-common/err_map.h",
        "stdio-common/errlist-data-gen.c",
    )
}

LIBM_NOTICES = {
    "glibc-2.39/" + path for path in (
        "math/w_exp_template.c", "math/w_lgamma_template.c", "math/w_log_template.c",
        "sysdeps/ieee754/dbl-64/e_exp.c", "sysdeps/ieee754/dbl-64/e_log.c",
        "sysdeps/ieee754/dbl-64/s_sin.c", "sysdeps/ieee754/dbl-64/s_sincos.c",
        "sysdeps/ieee754/dbl-64/mydefs.h", "sysdeps/ieee754/dbl-64/usncs.h",
        "sysdeps/x86_64/fpu/multiarch/e_exp.c", "sysdeps/x86_64/fpu/multiarch/e_log.c",
        "sysdeps/x86_64/fpu/multiarch/s_sin.c", "sysdeps/x86_64/fpu/multiarch/s_sincos.c",
        "sysdeps/x86_64/fpu/multiarch/s_log1p.c", "sysdeps/x86_64/fpu/multiarch/ifunc-avx-fma4.h",
        "sysdeps/x86_64/fpu/multiarch/ifunc-fma.h", "sysdeps/x86_64/fpu/multiarch/ifunc-fma4.h",
    )
}
FDLIBM_HEADERS = {
    "glibc-2.39/sysdeps/ieee754/dbl-64/e_lgamma_r.c": "82d5321cb1d47e089595ab6db2bf804740921e4a2f682713ecac6ad2b7b256d4",
    "glibc-2.39/sysdeps/ieee754/dbl-64/s_log1p.c": "f8f3ad5bc5c29b00b6f9be8aac45d06d87875b7efc540bd3a75542bfa7b5f312",
}


def fdlibm_notice(path, data):
    header, boundary, _ = data.partition(b"\n\n")
    if not boundary or digest(header) != FDLIBM_HEADERS[path]:
        raise ValueError(f"Unexpected fdlibm notice in {path}")
    return header


X86_ROOT = "glibc-2.39/sysdeps/x86_64/"
X86_UNITS = (
    "memchr-avx2", "memchr-avx2-rtm", "memchr-evex", "memchr-evex-rtm", "memcmp-evex-movbe", "memcmp-sse2",
    "stpcpy-avx2-rtm", "strcat-avx2", "strcat-avx2-rtm", "strchr-evex", "strchrnul-avx2",
    "strchrnul-avx2-rtm", "strchrnul-evex", "strcmp-sse2-unaligned", "strcpy-avx2-rtm", "strnlen-evex",
    "strrchr-evex", "wcschr-evex", "wcslen-sse4_1", "wcsnlen-evex", "wmemchr-evex", "wmemchr-evex-rtm",
)
X86_INPUTS = {X86_ROOT + "sysdep.h"} | {X86_ROOT + "multiarch/" + name for name in (
    *(stem + ".S" for stem in X86_UNITS),
    "reg-macros.h", "stpcpy-avx2.S", "strcat-strlen-avx2.h.S", "strchr-avx2-rtm.S", "strchr-avx2.S",
    "strcmp-naming.h", "strcpy-avx2.S", "strlen-sse2.S", "strrchr-evex-base.S", "x86-avx-rtm-vecs.h",
    "x86-avx-vecs.h", "x86-evex-vecs-common.h", "x86-evex256-vecs.h", "x86-vec-macros.h",
)}
X86_NOTICES = {path for path in X86_INPUTS if Path(path).name not in {
    "memchr-avx2-rtm.S", "memchr-evex-rtm.S", "stpcpy-avx2-rtm.S", "stpcpy-avx2.S", "strcat-avx2-rtm.S",
    "strchr-avx2-rtm.S", "strchrnul-avx2-rtm.S", "strchrnul-avx2.S", "strchrnul-evex.S", "strcmp-naming.h",
    "strcpy-avx2-rtm.S", "strrchr-evex.S", "wcschr-evex.S", "wcslen-sse4_1.S", "wcsnlen-evex.S",
    "wmemchr-evex-rtm.S", "wmemchr-evex.S",
}}


GLIBC_SINGLE_NOTICES = X86_NOTICES | LINKED_LIBC_NOTICES | LINUX_SYSTEM_NOTICES | LINUX_SYSTEM_VARIANTS | {
    "glibc-2.39/nptl/pthread_rwlock_common.c",
    "glibc-2.39/nss/XXX-lookup.c",
    "glibc-2.39/nss/getXXbyYY_r.c",
    "glibc-2.39/stdio-common/Xprintf_buffer_flush.c",
    "glibc-2.39/stdio-common/Xprintf_buffer_pad_1.c",
    "glibc-2.39/stdio-common/Xprintf_buffer_putc_1.c",
    "glibc-2.39/stdio-common/Xprintf_buffer_puts_1.c",
    "glibc-2.39/stdio-common/Xprintf_buffer_write.c",
    "glibc-2.39/stdio-common/Xprintf_function_invoke.c",
    "glibc-2.39/stdlib/strtod_nan_main.c",
} | ERROR_NOTICES | DATA_NOTICES | LIBM_NOTICES | ADDITIONAL_SOURCES | BRANCH_NOTICES | NUMERIC_NOTICES | FUNCTION_NOTICES | READ_ONLY_NOTICES | LOCALE_TABLE_FILES | ARM_STRING_FILES.keys() | MEMORY_FILES | {
    f"glibc-2.39/sysdeps/{arch}/{name}"
    for arch in ("x86_64", "aarch64") for name in ("start.S", "crti.S", "crtn.S")
} | {
    "glibc-2.39/csu/init.c",
    "glibc-2.39/csu/static-reloc.c",
    "glibc-2.39/time/mktime.c",
    "glibc-2.39/intl/explodename.c",
    "glibc-2.39/wcsmbs/wcrtomb.c",
} | {
    "glibc-2.39/posix/" + name for name in (
        "regex.c", "regex.h", "regex_internal.c", "regex_internal.h", "regcomp.c", "regexec.c",
    )
} | {
    "glibc-2.39/elf/" + name for name in ("dl-load.c", "dl-printf.c", "dl-reloc.c")
} | {
    "glibc-2.39/malloc/" + name for name in ("malloc.c", "malloc.h")
} | {
    "glibc-2.39/libio/" + name for name in (
        "fileops.c", "genops.c", "iofopen.c", "iofread_u.c", "iofwide.c", "iogetline.c",
        "pclose.c", "strops.c", "vasprintf.c", "vsnprintf.c", "wfileops.c", "wgenops.c",
    )
} | {
    "glibc-2.39/stdlib/" + name for name in ("fpioconst.c", "fpioconst.h", "gen-fpioconst.c")
} | {
    "glibc-2.39/locale/" + name for name in (
        "C-translit.h.in", "gen-translit.py", "C-ctype.c", "C-collate-seq.c", "C-collate.c",
    )
} | {
    "glibc-2.39/sysdeps/ieee754/dbl-64/" + name for name in (
        "lgamma_neg.c", "branred.h", "branred.c", "sincostab.c", "e_exp_data.c", "e_log_data.c", "math_config.h",
    )
} | {
    "glibc-2.39/" + name for name in (
        "iconv/loop.c", "iconv/skeleton.c", "malloc/arena.c", "malloc/dynarray-skeleton.c",
        "malloc/hooks.c", "malloc/morecore.c", "nptl/allocatestack.c", "nptl_db/db_info.c",
        "nss/nss_files/files-XXX.c", "sysdeps/unix/sysv/linux/dl-vdso-setup.c",
        "sysdeps/x86_64/__longjmp.S", "sysdeps/x86_64/dl-procruntime.c",
        "csu/errno-loc.c", "libio/fileno.c", "libio/iofgets_u.c", "locale/localename.c",
        "malloc/dynarray_emplace_enlarge.c", "malloc/dynarray_resize.c", "malloc/scratch_buffer_grow.c",
        "malloc/scratch_buffer_grow_preserve.c", "malloc/scratch_buffer_set_array_size.c",
        "math/w_sqrt_compat.c", "math/w_sqrt_template.c", "nptl/pthread_attr_extension.c",
        "nss/nss_files/files-parse.c", "nss/nss_readline.c", "nss/sgetsgent_r.c", "nss/sgetspent_r.c",
        "resolv/ns_name_length_uncompressed.c", "resolv/ns_rr_cursor_init.c", "signal/sigaction.c",
        "signal/sigfillset.c", "socket/opensock.c", "stdio-common/Xprintf_buffer_done.c",
        "stdio-common/printf_buffer_done.c", "stdio-common/wprintf_buffer_done.c", "stdlib/setenv.c",
        "stdlib/strtod.c", "stdlib/strtof.c", "stdlib/strtol.c", "stdlib/strtold.c", "stdlib/strtoul.c",
        "string/strerror.c", "sysdeps/nptl/_Fork.c", "sysdeps/posix/raise.c", "sysdeps/posix/remove.c",
        "sysdeps/unix/sysv/linux/_exit.c", "sysdeps/unix/sysv/linux/access.c",
        "sysdeps/unix/sysv/linux/bind.c", "sysdeps/unix/sysv/linux/close_nocancel.c",
        "sysdeps/unix/sysv/linux/aarch64/sysdep.c",
        "sysdeps/unix/sysv/linux/closedir.c", "sysdeps/unix/sysv/linux/dl-execstack.c",
        "sysdeps/unix/sysv/linux/dup2.c", "sysdeps/unix/sysv/linux/fstat64.c",
        "sysdeps/unix/sysv/linux/fstatat64.c", "sysdeps/unix/sysv/linux/ftruncate64.c",
        "sysdeps/unix/sysv/linux/getdents64.c", "sysdeps/unix/sysv/linux/getpeername.c",
        "sysdeps/unix/sysv/linux/getrlimit64.c", "sysdeps/unix/sysv/linux/getsockname.c",
        "sysdeps/unix/sysv/linux/libc_sigaction.c", "sysdeps/unix/sysv/linux/listen.c",
        "sysdeps/unix/sysv/linux/lseek64.c", "sysdeps/unix/sysv/linux/mkdir.c",
        "sysdeps/unix/sysv/linux/mmap64.c", "sysdeps/unix/sysv/linux/nanosleep.c",
        "sysdeps/unix/sysv/linux/pipe.c", "sysdeps/unix/sysv/linux/pread64_nocancel.c",
        "sysdeps/unix/sysv/linux/read_nocancel.c", "sysdeps/unix/sysv/linux/readdir64.c",
        "sysdeps/unix/sysv/linux/rename.c", "sysdeps/unix/sysv/linux/rmdir.c",
        "sysdeps/unix/sysv/linux/setsockopt.c", "sysdeps/unix/sysv/linux/sigprocmask.c",
        "sysdeps/unix/sysv/linux/socket.c", "sysdeps/unix/sysv/linux/truncate64.c",
        "sysdeps/unix/sysv/linux/unlink.c", "sysdeps/unix/sysv/linux/write_nocancel.c",
        "sysdeps/unix/sysv/linux/x86_64/libc_sigaction.c", "time/strftime.c", "wctype/wcfuncs.c",
    )
}


LEADING_COMMENTS = {
    "glibc-2.39/libio/stdfiles.c": 2,
    "glibc-2.39/inet/inet_mkadr.c": 1,
    "glibc-2.39/inet/inet_net.c": 2,
    "glibc-2.39/libio/filedoalloc.c": 3,
    "glibc-2.39/nss/getaddrinfo.c": 3,
    "glibc-2.39/resolv/dn_expand.c": 4,
    "glibc-2.39/resolv/dn_skipname.c": 4,
    "glibc-2.39/resolv/inet_addr.c": 4,
    "glibc-2.39/resolv/inet_pton.c": 2,
    "glibc-2.39/resolv/ns_makecanon.c": 1,
    "glibc-2.39/resolv/ns_name_compress.c": 1,
    "glibc-2.39/resolv/ns_name_ntop.c": 1,
    "glibc-2.39/resolv/ns_name_pack.c": 1,
    "glibc-2.39/resolv/ns_name_pton.c": 1,
    "glibc-2.39/resolv/ns_name_skip.c": 1,
    "glibc-2.39/resolv/ns_name_uncompress.c": 1,
    "glibc-2.39/resolv/ns_name_unpack.c": 1,
    "glibc-2.39/resolv/ns_samename.c": 1,
    "glibc-2.39/resolv/nss_dns/dns-host.c": 3,
    "glibc-2.39/resolv/nss_dns/dns-network.c": 4,
    "glibc-2.39/resolv/res-close.c": 4,
    "glibc-2.39/resolv/res-name-checking.c": 4,
    "glibc-2.39/resolv/res_context_hostalias.c": 4,
    "glibc-2.39/resolv/res_init.c": 4,
    "glibc-2.39/resolv/res_libc.c": 2,
    "glibc-2.39/resolv/res_mkquery.c": 4,
    "glibc-2.39/resolv/res_nameinquery.c": 4,
    "glibc-2.39/resolv/res_queriesmatch.c": 4,
    "glibc-2.39/resolv/res_query.c": 3,
    "glibc-2.39/resolv/res_randomid.c": 4,
    "glibc-2.39/resolv/res_send.c": 5,
    "glibc-2.39/stdlib/atexit.c": 1,
}


def leading_notice(data, count):
    offset = 0
    for _ in range(count):
        start = data.find(b"/*", offset)
        end = data.find(b"*/", start + 2)
        if start < 0 or end < 0 or data[offset:start].strip() or b"/*" in data[start + 2:end]:
            raise ValueError("Missing glibc notice block")
        offset = end + 2
    if not data[offset:].lstrip().startswith(b"#include ") or b"Copyright" not in data[:offset]:
        raise ValueError("Unexpected glibc notice boundary")
    return data[:offset]


def glibc_notice(data):
    if data.lstrip(b" ").startswith(b"/*"):
        body, end, _ = data.partition(b"*/")
        text = body + end
    else:
        text, end, _ = data.partition(b"\n\n")
        if not all(line.startswith(b"#") for line in text.splitlines()):
            raise ValueError("Unexpected glibc preamble")
    if (not end or not re.search(rb"Copyright \([Cc]\)", text) or b"GNU Lesser General Public" not in text
            or not re.search(rb"<https?://www\.gnu\.org/licenses/>", text)):
        raise ValueError("Missing glibc copyright or license statement")
    return text


def soft_fp_notice(data):
    body, end, _ = data.partition(b"*/")
    if (not body.startswith(b"/*") or not end or b"Copyright (C)" not in body
            or b"GNU Lesser General Public" not in body
            or b"permission to link the compiled version of this file" not in body):
        raise ValueError("Missing GCC soft-fp copyright or linking permission")
    return body + end


def libgcc_notice(data):
    rest = data.lstrip()
    while rest.startswith(b"/*"):
        body, end, rest = rest.partition(b"*/")
        if not end:
            break
        if b"Copyright" in body:
            if b"GCC Runtime Library Exception" not in body:
                break
            return body + end
        rest = rest.lstrip()
    raise ValueError("Missing libgcc copyright or exception statement")


PLURAL_GRAMMAR = "glibc-2.39/intl/plural.y"
PARSER_NOTICE = "generated/bison-3.8.2/intl/plural.c"


def check_plural_tables(output, objects):
    rows = [row for row in objects if row["archive"] == "libc.a" and row["member"] == "plural.o"]
    names = {"yytranslate", "yypact", "yydefact", "yytable", "yycheck"}
    if len(rows) != len(names) or {row["symbol"] for row in rows} != names:
        raise ValueError("Unexpected plural.o table inventory")
    for row in rows:
        name = row["symbol"].encode("ascii")
        pattern = rb"^static const yytype_int8 " + name + rb"\[\] =\s*\{([^{}]+)\};"
        bodies = re.findall(pattern, output, re.MULTILINE)
        if len(bodies) != 1:
            raise ValueError("Missing or duplicate generated plural table")
        tokens = [token.strip() for token in bodies[0].split(b",")]
        if not all(re.fullmatch(rb"0|-?[1-9][0-9]*", token) for token in tokens):
            raise ValueError("Expected decimal plural table entries")
        values = [int(token) for token in tokens]
        if any(value < -128 or value > 127 for value in values):
            raise ValueError("Invalid signed byte in plural table")
        table = bytes(value & 255 for value in values)
        if not row["localFileContext"] or row["length"] != len(table) or row["sha256"] != digest(table):
            raise ValueError("Generated plural table differs from the observed object")


def plural_parser(grammar, objects):
    if digest(grammar) != "812ee43dc34e41b65e2fd62cfb36b971acf471ce4c24887fb19d187865e4c432":
        raise ValueError("Unexpected glibc plural grammar")
    with TemporaryDirectory() as directory:
        Path(directory, "plural.y").write_bytes(grammar)
        subprocess.run(["bison", "-o", "plural.c", "plural.y"], cwd=directory, check=True, timeout=30)
        output = Path(directory, "plural.c").read_bytes()
    header = output.partition(b"\n\n/* DO NOT RELY ON FEATURES")[0]
    if digest(header) != "07fde654b40bc4cddfc18fbb189ef14d0be6bb4d704ebe3837fb403a23523d19":
        raise ValueError("Unexpected Bison parser notice or exception")
    check_plural_tables(output, objects)
    return header


def locale_tables(aliases, categories):
    if re.findall(rb"^#[^\n]*", aliases, re.M) != [b"#if BYTE_ORDER == BIG_ENDIAN", b"#else", b"#endif"]:
        raise ValueError("Unexpected glibc alias byte order selection")
    little = aliases.partition(b"#if")[0] + aliases.partition(b"#else")[2]
    pairs = re.findall(rb'^BUILTIN_ALIAS \("([^"\\\n]+)", "([^"\\\n]+)"\)', little, re.M)
    names = re.findall(rb'^DEFINE_CATEGORY\s*\(\s*(LC_[A-Z]+),\s*"\1",', categories, re.M)
    if (len(pairs) != 36 or len(names) != 12 or len(set(names)) != len(names)
            or len(re.findall(rb"^BUILTIN_ALIAS\b", little, re.M)) != len(pairs)
            or len(re.findall(rb"^DEFINE_CATEGORY\b", categories, re.M)) != len(names)):
        raise ValueError("Unexpected glibc conversion or locale declaration")
    return {
        "builtin_aliases": ("gconv_conf.o", b"".join(a + b"\0" + b + b"\0" for a, b in pairs) + b"\0"),
        "_nl_category_names": ("setlocale.o", b"".join(name + b"\0" for name in names)),
    }


def loadlocale_tables(entries, machine):
    expected = {"_nl_category_num_items", "_nl_value_type_LC_COLLATE", "_nl_value_type_LC_CTYPE",
                "_nl_value_type_LC_MONETARY", "_nl_value_type_LC_TIME"}
    if machine == "EM_AARCH64":
        expected.add("_nl_value_type_LC_NUMERIC")
    tables = {}
    for (kind, name, _), _, data, relocated in entries:
        if name in expected:
            if name in tables or relocated or kind != "STT_OBJECT":
                raise ValueError("Unexpected compiled locale object: " + name)
            tables[name] = ("loadlocale.o", data)
    if tables.keys() != expected:
        raise ValueError("Incomplete compiled locale tables")
    return tables


def compile_loadlocale(files, machine):
    target = {"EM_AARCH64": "aarch64", "EM_X86_64": "x86_64"}[machine] + "-linux-gnu"

    def source(name):
        return files["glibc-2.39/locale/" + name]

    def fragment(name, start, end):
        data = source(name)
        first = data.index(start)
        return data[first:data.index(end, first) + len(end)]

    categories = re.findall(rb"^#define (__LC_[A-Z]+)\s+\d+$", source("bits/locale.h"), re.M)
    if len(set(categories)) != 13:
        raise ValueError("Unexpected glibc locale category identifiers")
    code = b"\n".join([
        b"#define _LANGINFO_H 1\n#define __USE_GNU 1\ntypedef unsigned long size_t;",
        source("bits/locale.h"),
        *(b"#define " + key[2:] + b" " + key for key in categories),
        fragment("langinfo.h", b"#define _NL_ITEM(", b"\n};"),
        fragment("localeinfo.h", b"enum value_type\n{", b"\n};"),
        fragment("loadlocale.c", b"static const size_t _nl_category_num_items[]", b"#undef DEFINE_CATEGORY"),
    ])
    with TemporaryDirectory() as directory:
        Path(directory, "categories.def").write_bytes(source("categories.def"))
        subprocess.run(["clang", "--target=" + target, "-nostdinc", "-I.", "-femit-all-decls",
                        "-x", "c", "-c", "-", "-o", "locale.o"], input=code, cwd=directory, check=True, timeout=30)
        return loadlocale_tables(symbols(Path(directory, "locale.o").read_bytes(), machine, True), machine)


def nss_names(source, macro, count, width):
    rows = re.sub(rb"/\*.*?\*/", b" ", source, flags=re.S).splitlines()
    names = []
    for row in rows:
        if not row.strip():
            continue
        match = re.fullmatch(macro + rb" \(([a-z_][a-z_0-9]*)\)", row)
        if not match or len(match[1]) >= width:
            raise ValueError("Unexpected glibc NSS name")
        names.append(match[1])
    if len(names) != count or names != sorted(set(names)):
        raise ValueError("Unexpected glibc NSS inventory")
    return b"".join(name.ljust(width, b"\0") for name in names)


def check_glibc_tables(tables, objects):
    for symbol, (member, data) in tables.items():
        matches = [row for row in objects if row["symbol"] == symbol]
        if (len(matches) != 1 or matches[0]["archive"] != "libc.a" or matches[0]["member"] != member
                or matches[0]["length"] != len(data) or matches[0]["sha256"] != digest(data)):
            raise ValueError("Unexpected glibc table: " + symbol)


def comparison_path(name):
    return all(part not in (".", "..") and re.fullmatch(r"[A-Za-z0-9_+@.-]+", part)
               for part in name.split("/"))


def patch_names(series, count):
    names = [line.strip() for line in series.decode("ascii").splitlines()
             if line.strip() and not line.lstrip().startswith("#")]
    if len(names) != count or len(set(names)) != count or not all(map(comparison_path, names)):
        raise ValueError("Unexpected glibc patch series")
    return names


def patched_files(originals, notices, patches, *, prefix, directory=""):
    changed = {}
    with TemporaryDirectory() as folder:
        root = Path(folder).resolve()
        env = {"PATH": os.environ["PATH"], "GIT_CEILING_DIRECTORIES": str(root.parent),
               "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        targets = {}
        for name, contents in originals.items():
            relative = directory + name.removeprefix(prefix)
            if not name.startswith(prefix) or not comparison_path(relative):
                raise ValueError("Invalid source comparison path")
            target = root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(contents)
            targets[relative] = name
        command = ["git", "apply", "--whitespace=nowarn", "--allow-empty",
                   *("--include=" + path for path in sorted(targets))]
        for patch in patches:
            subprocess.run(command, input=patch, cwd=root, env=env, check=True, capture_output=True, timeout=30)
        for relative, name in targets.items():
            target = root / relative
            if not target.is_file() or target.resolve() != target:
                raise ValueError("Unexpected source patch output")
            data = target.read_bytes()
            if data != originals[name]:
                if not data.startswith(notices[name]):
                    raise ValueError("Ubuntu patch changed a source notice")
                changed[relative] = digest(data)
    return changed


GCC_UNWIND = "gcc-13.3.0/libgcc/unwind-generic.h"
GCC_LSE = "gcc-13.3.0/libgcc/config/aarch64/lse.S"
PATCHED_UNWIND_SHA256 = "108a84e58e7212d5e66cc9b4c5df894fa2c055d7b03f2a73f536792df9e803ae"


def verify_gcc_patch(originals, notices, debian):
    if debian is None or set(originals) != {GCC_UNWIND}:
        raise ValueError("Incomplete Ubuntu GCC comparison inputs")
    path = "debian/patches/cross-fixes.diff"
    patch = notice_files(debian, {path})[path]
    changed = patched_files(originals, notices, [patch], prefix="gcc-13.3.0/", directory="src/")
    if changed != {"src/libgcc/unwind-generic.h": PATCHED_UNWIND_SHA256}:
        raise ValueError("Review the Ubuntu GCC unwinding header patch")


def verify_glibc_patches(originals, notices, debian, machine):
    count, expected = {
        "EM_X86_64": (125, "e2e1c74e6f5b2dff15f2891a72a0e2e8bb414b83d85ac0522b714d37b0148aba"),
        "EM_AARCH64": (134, "802785e09447cdd0426d7e1c7424c517d8e99ddd72ae8f620b408aad40e956c5"),
    }[machine]
    series = "debian/patches/series"
    names = patch_names(notice_files(debian, {series})[series], count)
    paths = ["debian/patches/" + name for name in names]
    files = notice_files(debian, paths)
    changed = patched_files(originals, notices, (files[path] for path in paths), prefix="glibc-2.39/")
    if digest(json.dumps(changed, sort_keys=True).encode()) != expected:
        raise ValueError("Review the Ubuntu glibc patch results")


SYSCALL_BRANCHES = {
    "chdir": 49, "dup": 23, "execve": 221, "fchdir": 50, "getpgid": 155, "kill": 129, "madvise": 233,
    "mprotect": 226, "munmap": 215, "pipe2": 59, "sched_getp": 121, "sched_gets": 120,
    "sched_primax": 125, "sched_primin": 126, "sched_setp": 118, "sched_sets": 119, "sched_yield": 124,
    "setpgid": 154, "setsid": 157, "sysinfo": 179, "uname": 160,
}
SYSCALL_LISTS = ("glibc-2.39/sysdeps/unix/syscalls.list", "glibc-2.39/sysdeps/unix/sysv/linux/syscalls.list")


def check_linked_libc(text):
    expected = {Path(name).stem + ".o" for name in LINKED_LIBC_NOTICES | LINUX_SYSTEM_NOTICES}
    linked = {row["member"] for row in text if Path(row["archive"]).name == "libc.a"}
    if len(expected) != 204 or not expected <= linked:
        raise ValueError("Missing linked libc members for the notice inventory")


def check_additional_members(records, machine):
    libc = {Path(path).stem + ".o" for path in ADDITIONAL_SOURCES} - {"printf-parse.o", "vfprintf-process-arg.o"}
    libc.update(name + ".o" for name in SYSCALL_BRANCHES)
    expected = {
        "EM_X86_64": {("libc.a", "unwind.o")},
        "EM_AARCH64": {("libc.a", member) for member in libc} | {("libgcc_eh.a", "unwind-c.o")},
    }[machine]
    observed = {(r["lib"], r["member"]) for r in records if r["member"] in libc or r["member"] == "unwind-c.o"}
    if observed != expected:
        raise ValueError("Unexpected additional branch members")


def check_syscall_branches(records, executable):
    wrappers = defaultdict(list)
    members = {name + ".o" for name in SYSCALL_BRANCHES}
    for row in records:
        if row["member"] in members:
            wrappers[row["member"][:-2]].append(row)
    for name, number in SYSCALL_BRANCHES.items():
        rows = wrappers[name]
        if (len(rows) != 2 or len({r["name"] for r in rows}) != 2
                or len({(r["offset"], r["address"]) for r in rows}) != 1):
            raise ValueError("Missing syscall wrapper alias")
        prefix = struct.pack("<6I", 0xd503201f, 0xd2800008 | number << 5, 0xd4000001,
                             0xb13ffc1f, 0x54000042, 0xd65f03c0)
        for row in rows:
            offset = row["offset"]
            if (offset < 0 or offset + 28 > len(executable) or row["lib"] != "libc.a"
                    or row["size"] != 28 or len(row["relocs"]) != 1
                    or row["relocs"][0][:3] != [24, 282, "__syscall_error"]
                    or executable[offset:offset + 24] != prefix):
                raise ValueError("Unexpected ARM64 syscall wrapper")


def check_syscall_names(files, records):
    names = {}
    for path in SYSCALL_LISTS:
        seen = set()
        for line in files[path].decode().splitlines():
            fields = line.split()
            if fields and fields[0] in SYSCALL_BRANCHES:
                if fields[0] in seen or len(fields) != 6 or fields[4] == fields[5]:
                    raise ValueError("Invalid syscall list entry")
                seen.add(fields[0])
                names[fields[0]] = set(fields[4:])
    observed = defaultdict(set)
    for row in records:
        if row["lib"] == "libc.a" and row["member"][:-2] in SYSCALL_BRANCHES:
            observed[row["member"][:-2]].add(row["name"])
    if set(names) != SYSCALL_BRANCHES.keys() or names != observed:
        raise ValueError("Unexpected ARM64 syscall names")


NONLOCAL_IMPLEMENTATIONS = {
    **{("stdlib/" + file, "<", "strtod_nan_main.c"): ("stdlib/strtod_nan_main.c",)
       for file in ("strtod_nan.c", "strtof_nan.c", "strtold_nan.c")},
    ("sysdeps/x86_64/varshift.c", '"', "multiarch/varshift.c"): ("sysdeps/x86_64/multiarch/varshift.c",),
    ("intl/dcigettext.c", '"', "tsearch.c"): ("misc/tsearch.c",),
    ("elf/dl-support.c", "<", "dl-procinfo.c"): (
        "sysdeps/unix/sysv/linux/aarch64/dl-procinfo.c",
        "sysdeps/x86_64/dl-procinfo.c",
        "sysdeps/x86/dl-procinfo.c",
    ),
    ("elf/dl-support.c", "<", "dl-procruntime.c"): ("sysdeps/x86_64/dl-procruntime.c",),
    ("elf/dl-support.c", "<", "dl-vdso-setup.c"): ("sysdeps/unix/sysv/linux/dl-vdso-setup.c",),
    ("sysdeps/unix/sysv/linux/x86_64/____longjmp_chk.S", "<", "__longjmp.S"): ("sysdeps/x86_64/__longjmp.S",),
}


def included_paths(path, delimiter, name):
    key = (path, delimiter, name)
    if key in NONLOCAL_IMPLEMENTATIONS:
        return NONLOCAL_IMPLEMENTATIONS[key]
    if "/" in name:
        if name.startswith(("../", "./")):
            return (posixpath.normpath(posixpath.join(posixpath.dirname(path), name)),)
        return (name,)
    if delimiter == '"':
        return (posixpath.join(posixpath.dirname(path), name),)
    raise ValueError(f"Unreviewed included implementation {name} from {path}")


def check_included_sources(files):
    files = {path.removeprefix("glibc-2.39/"): data for path, data in files.items()}
    pattern = rb'^[ \t]*#[ \t]*include[ \t]*([<"])([^">\r\n]+\.(?:c|S))[">]'
    for path, data in files.items():
        for delimiter, target in re.findall(pattern, data, re.M):
            for name in included_paths(path, delimiter.decode("ascii"), target.decode("ascii")):
                if name not in files:
                    raise ValueError(f"Missing included implementation {name} from {path}")


def check_tls_members(records, paths):
    sources = {Path(p).stem + ".o" for p in paths if p.endswith((".c", ".S"))}
    if "vfprintf-internal.o" in sources:
        sources.add("vfwprintf-internal.o")
    if {"w_sqrt_compat.o", "w_sqrt_template.o"} <= sources:
        sources.add("w_sqrt.o")
    for row in records:
        if row["lib"] not in {"libc.a", "libm-2.39.a"} or row["member"] not in sources:
            raise ValueError(f"Missing glibc source notice for TLS member {row['member']}")


def source_notices(package, name, data, objects, machine, originals, branches):
    if name.endswith(".debian.tar.xz"):
        text = notice_files(data, {"debian/copyright"})["debian/copyright"]
        return {package + "/debian/copyright": text}
    if name == "glibc_2.39.orig.tar.xz":
        licenses = {"glibc-2.39/COPYING", "glibc-2.39/COPYING.LIB", "glibc-2.39/LICENSES"}
        paths = GLIBC_SINGLE_NOTICES | LEADING_COMMENTS.keys() | FDLIBM_HEADERS.keys() | licenses | {PLURAL_GRAMMAR}
        files = notice_files(data, paths | set(SYSCALL_LISTS))
        if machine == "EM_AARCH64":
            check_syscall_names(files, branches)
        for path in SYSCALL_LISTS:
            del files[path]
        check_included_sources(files)
        originals.update(files)
        tables = locale_tables(files["glibc-2.39/iconv/gconv_builtin.h"], files["glibc-2.39/locale/categories.def"])
        tables["nss_database_name_array"] = ("nss_database.o", nss_names(
            files["glibc-2.39/nss/databases.def"], b"DEFINE_DATABASE", 17, 14))
        tables["nss_function_name_array"] = ("nss_module.o", nss_names(
            files["glibc-2.39/nss/function.def"], b"DEFINE_NSS_FUNCTION", 64, 19))
        tables.update(compile_loadlocale(files, machine))
        check_glibc_tables(tables, objects)
        for path in FDLIBM_HEADERS:
            files[path] = fdlibm_notice(path, files[path])
        for path, count in LEADING_COMMENTS.items():
            files[path] = leading_notice(files[path], count)
        for path in GLIBC_SINGLE_NOTICES:
            files[path] = glibc_notice(files[path])
        return files
    if name == "gcc-13_13.3.0.orig.tar.gz":
        nested = "gcc-13-13.3.0/gcc-13.3.0.tar.xz"
        gcc = notice_files(data, {nested})[nested]
        files = notice_files(gcc, GCC_RUNTIME_SOURCES | SOFT_FP_SOURCES | {"gcc-13.3.0/COPYING3", "gcc-13.3.0/COPYING.RUNTIME"})
        originals[GCC_UNWIND] = files[GCC_UNWIND]
        if machine == "EM_AARCH64":
            originals[GCC_LSE] = files[GCC_LSE]
        for path in GCC_RUNTIME_SOURCES:
            files[path] = libgcc_notice(files[path])
        for path in SOFT_FP_SOURCES:
            files[path] = soft_fp_notice(files[path])
        return files
    return {}


def notice_corpus(notices):
    return b"".join(b"===== " + path.encode("ascii") + b" =====\n" + text + b"\n"
                    for path, text in sorted(notices.items()))


STRING_HEADER = b"""#pragma once
#define BTI_C nop
#define ENTRY(n) ENTRY_ALIGN(n,6)
#define ENTRY_ALIGN(n,a) .text ; .p2align a ; .global n ; .type n, %function ; n: ; BTI_C
#define PTR_REG(n) x##n
#define PTR_SIZE 8
#define RET ret
#define cfi_startproc
#define cfi_endproc
#define cfi_adjust_cfa_offset(n)
#define PTR_ARG(i)
#define SIZE_ARG(i)
#define L(n) .L##n
#define END(n) .size n, . - n
#define weak_alias(x,y)
#define strong_alias(x,y)
#define libc_hidden_builtin_def(name)
#define libc_hidden_def(n)
"""


def assemble_string(directory, symbol, source):
    (directory / "sysdep.h").write_bytes(STRING_HEADER)
    subprocess.run(
        ["clang", "--target=aarch64-linux-gnu", "-nostdinc", "-I.", "-x", "assembler-with-cpp",
         "-c", "-", "-o", "string.o"],
        cwd=directory, input=source, check=True, timeout=30,
    )
    [(key, _, code, relocated)] = symbols((directory / "string.o").read_bytes(), "EM_AARCH64", True)
    if key != ("STT_FUNC", symbol, len(code)) or relocated:
        raise ValueError(f"Unexpected reassembled function {symbol}")
    return code


def check_string_code(stem, symbol, code, matches):
    [row] = [item for item in matches if item["archive"] == "libc.a"
             and item["member"] == stem + ".o" and item["symbol"] == symbol]
    if row["length"] != len(code) or row["sha256"] != digest(code):
        raise ValueError(f"Reassembled {symbol} differs from the matched function")


THUNDERX2_COPY = ("STT_FUNC", "__memcpy_thunderx2", 1748)
THUNDERX2_ADDRESS = 0x5a6fc0
THUNDERX2_TABLE = 0x65b0d0


def replay_thunderx2(code, changes):
    kinds = ENUM_RELOC_TYPE_AARCH64
    expected = [
        (".text", 696, kinds["R_AARCH64_ADR_PREL_PG_HI21"], ".rodata", 0),
        (".text", 700, kinds["R_AARCH64_ADD_ABS_LO12_NC"], ".rodata", 0),
    ]
    expected.extend((".rodata", 4 * (i + 1), kinds["R_AARCH64_PREL32"], ".text", 724 + 64 * i)
                    for i in range(15))
    if sorted(changes) != sorted(expected) or len(code) != THUNDERX2_COPY[2]:
        raise ValueError("Unexpected ThunderX2 relocation layout")
    adrp, add = struct.unpack_from("<II", code, 632)
    if (adrp, add) != (0x90000006, 0x910000c6):
        raise ValueError("Unexpected ThunderX2 table reference")
    page_delta = (THUNDERX2_TABLE >> 12) - ((THUNDERX2_ADDRESS + 632) >> 12)
    linked = bytearray(code)
    struct.pack_into("<II", linked, 632, adrp | (page_delta & 3) << 29 | (page_delta >> 2) << 5,
                     add | (THUNDERX2_TABLE & 4095) << 10)
    table = bytearray(64)
    for section, offset, _, _, addend in changes:
        if section == ".rodata":
            target = THUNDERX2_ADDRESS - 64 + addend
            struct.pack_into("<i", table, offset, target - (THUNDERX2_TABLE + offset))
    return bytes(linked), bytes(table)


def thunderx2_input(data):
    elf = ELFFile(io.BytesIO(data))
    if (elf["e_type"], elf["e_machine"], elf.elfclass, elf.little_endian) != ("ET_REL", "EM_AARCH64", 64, True):
        raise ValueError("Unexpected ThunderX2 object")
    sections = list(elf.iter_sections())
    [text] = [s for s in sections if s.name == ".text"]
    [rodata] = [s for s in sections if s.name == ".rodata"]
    [symbol] = elf.get_section_by_name(".symtab").get_symbol_by_name(THUNDERX2_COPY[1]) or []
    if (not readonly(rodata, None) or rodata.data() != bytes(64)
            or text["sh_type"] != "SHT_PROGBITS" or text["sh_flags"] != 6 or text["sh_size"] != 1812
            or symbol["st_shndx"] != elf.get_section_index(".text")
            or (symbol["st_info"]["type"], symbol["st_value"], symbol["st_size"]) != ("STT_FUNC", 64, 1748)):
        raise ValueError("Unexpected ThunderX2 sections")
    changes = []
    for section in sections:
        if not isinstance(section, RelocationSection):
            continue
        name = sections[section["sh_info"]].name
        if name not in (".text", ".rodata"):
            continue
        syms = elf.get_section(section["sh_link"])
        for row in section.iter_relocations():
            target = syms.get_symbol(row["r_info_sym"])
            if (not row.is_RELA() or not isinstance(target["st_shndx"], int)
                    or target["st_info"]["type"] != "STT_SECTION"
                    or target["st_info"]["bind"] != "STB_LOCAL" or target["st_value"] != 0):
                raise ValueError("Unexpected ThunderX2 relocation target")
            changes.append((name, row["r_offset"], row["r_info_type"],
                            sections[target["st_shndx"]].name, row["r_addend"]))
    code = text.data()[64:]
    if digest(code) != "8a5f96f41326ea21e3f921882d04e080272e0ba95f8f634f56b27e9d5bc74ff5":
        raise ValueError("Unexpected ThunderX2 copy bytes")
    return replay_thunderx2(code, changes)


def verify_thunderx2(executable, members, objects):
    [(library, member, _, _, relocated)] = members[THUNDERX2_COPY]
    if (library, member, relocated) != ("libc.a", "memcpy_thunderx2.o", True):
        raise ValueError("Unexpected ThunderX2 archive member")
    code, table = thunderx2_input(objects[THUNDERX2_COPY])
    elf = ELFFile(io.BytesIO(executable))
    [symbol] = elf.get_section_by_name(".symtab").get_symbol_by_name(THUNDERX2_COPY[1]) or []
    text = elf.get_section_by_name(".text")
    rodata = elf.get_section_by_name(".rodata")
    start = THUNDERX2_ADDRESS - text["sh_addr"]
    offset = THUNDERX2_TABLE - rodata["sh_addr"]
    if (symbol["st_shndx"] != elf.get_section_index(".text") or text["sh_flags"] != 6
            or symbol["st_value"] != THUNDERX2_ADDRESS
            or (symbol["st_info"]["type"], symbol.name, symbol["st_size"]) != THUNDERX2_COPY
            or start < 0 or text.data()[start:start + len(code)] != code
            or not readonly(rodata, list(elf.iter_segments())) or offset < 0
            or rodata.data()[offset:offset + len(table)] != table):
        raise ValueError("ThunderX2 copy or jump table differs from the executable")


def memory_functions(stem, rows):
    functions = {}
    exclusions = {
        "memcpy_thunderx2": (*THUNDERX2_COPY, True),
        "dl-tlsdesc": ("STT_FUNC", "_dl_tlsdesc_return", 12, False),
    }
    excluded = False
    for (kind, name, size), _, code, relocated in rows:
        if not excluded and (kind, name, size, relocated) == exclusions.get(stem):
            excluded = True
            continue
        if kind != "STT_FUNC" or relocated or name in functions:
            raise ValueError(f"Unexpected reassembled symbol {name}")
        functions[name] = code
    if functions.keys() != set(MEMORY_SYMBOLS[stem]) or excluded != (stem in exclusions):
        raise ValueError(f"Unexpected reassembled functions in {stem}")
    return functions


def verify_memory_assembly(directory, sources, matches):
    root = directory / "sysdeps/aarch64"
    (root / "multiarch").mkdir(parents=True)
    for name in MEMORY_FILES | {ARM_ROOT + "strcpy.S"}:
        (root / name.removeprefix(ARM_ROOT)).write_bytes(sources[name])
    (directory / "sysdep.h").write_bytes(STRING_HEADER)
    for name in ("tls.h", "tlsdesc.h"):
        (directory / name).write_bytes(b"")
    for stem, unit in MEMORY_UNITS.items():
        subprocess.run(
            ["clang", "--target=aarch64-linux-gnu", "-nostdinc", "-Isysdeps/aarch64/multiarch",
             "-I.", "-Isysdeps/aarch64", "-DIS_IN(x)=1", "-DHAVE_AARCH64_SVE_ASM=1", "-DUSE_MTAG",
             "-c", root / unit, "-o", "memory.o"],
            cwd=directory, check=True, timeout=30,
        )
        data = (directory / "memory.o").read_bytes()
        if stem == "memcpy_thunderx2":
            thunderx2_input(data)
        rows = symbols(data, "EM_AARCH64", True)
        for symbol, code in memory_functions(stem, rows).items():
            check_string_code(stem, symbol, code, matches)


def verify_string_assembly(payload, matches):
    sources = notice_files(payload, ARM_STRING_FILES.keys() | MEMORY_FILES)
    with TemporaryDirectory() as directory:
        verify_memory_assembly(Path(directory), sources, matches)
        for path, stem in ARM_STRING_FILES.items():
            source = sources[path]
            symbol = STRING_SYMBOLS[stem]
            code = assemble_string(Path(directory), symbol, source)
            check_string_code(stem, symbol, code, matches)


def check_x86_unit(stem, rows, members, symbol_index):
    [((kind, name, length), _, code, relocated)] = rows
    if (kind != "STT_FUNC" or name != "__" + stem.replace("-", "_") or relocated
            or len(code) != length or length < 16):
        raise ValueError(f"Unexpected reassembled function in {stem}")
    key = kind, name, length
    [original] = members.get(key, [])
    [linked] = symbol_index.get(key, [])
    if (original[:2] != ("libc.a", stem + ".o") or original[3:] != (code, False)
            or linked[1] != code):
        raise ValueError(f"Reassembled {name} differs from the archive or executable")
    return code


def verify_x86_assembly(payload, members, symbol_index):
    sources = notice_files(payload, X86_INPUTS)
    header = sources.pop(X86_ROOT + "sysdep.h")
    start = header.index(b"#define RAX_LP")
    end = header.index(b"#else\t/* __ASSEMBLER__ */", start)
    result = {}
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for path, data in sources.items():
            (root / Path(path).name).write_bytes(data)
        (root / "isa-level.h").write_bytes(b"#define ISA_SHOULD_BUILD(x) 1\n")
        (root / "sysdep.h").write_bytes(b"""#define L(x) .L##x
#define ENTRY_P2ALIGN(F,n) .globl F; .type F,@function; .p2align n; F:; endbr64
#define ENTRY(F) ENTRY_P2ALIGN(F,4)
#define END(F) .size F,.-F
#define libc_hidden_builtin_def(x)
#define libc_hidden_def(x)
#define weak_alias(x,y)
#define strong_alias(x,y)
#define _CET_NOTRACK notrack
""" + header[start:end])
        for stem in X86_UNITS:
            subprocess.run(
                ["clang", "--target=x86_64-linux-gnu", "-nostdinc", "-DUSE_MULTIARCH", "-DIS_IN(x)=IS_IN_##x",
                 "-DIS_IN_libc=1", "-I.", "-c", stem + ".S", "-o", stem + ".o"],
                cwd=root, check=True, timeout=30,
            )
            rows = symbols((root / (stem + ".o")).read_bytes(), "EM_X86_64", True)
            code = check_x86_unit(stem, rows, members, symbol_index)
            result[stem] = {"length": len(code), "sha256": digest(code)}
    return result


def source_payloads(spec, inputs, snapshot, objects, matches, branches, members, symbol_index, executable, atomics):
    parser = None
    notices = {}
    records = {}
    for descriptor, expected in spec["sources"].items():
        package = descriptor.split("_", 1)[0]
        origin = f"{snapshot}{package}/" if snapshot else None
        data = pinned_file(inputs / "sources" / descriptor, expected, origin)
        fields = data.decode("utf-8").split("\nChecksums-Sha256:\n", 1)[1].split("\nFiles:", 1)[0]
        files = {}
        originals = {}
        debian = None
        for line in fields.splitlines():
            sha256, size, name = line.split()
            if Path(name).name != name or not name.startswith(package + "_") or name in files:
                raise ValueError(f"Invalid source payload name in {descriptor}")
            size = int(size)
            payload = pinned_file(inputs / "sources" / name, sha256, origin)
            if len(payload) != size:
                raise ValueError(f"Unexpected source payload size for {name}")
            if spec["machine"] == "EM_AARCH64" and name == "glibc_2.39.orig.tar.xz":
                verify_string_assembly(payload, matches)
            if name.endswith(".debian.tar.xz"):
                debian = payload
            texts = source_notices(package, name, payload, objects, spec["machine"], originals, branches)
            if PLURAL_GRAMMAR in texts:
                grammar = texts[PLURAL_GRAMMAR]
                header = plural_parser(grammar, objects)
                texts[PLURAL_GRAMMAR] = glibc_notice(grammar.removeprefix(b"%{\n"))
                notices[PARSER_NOTICE] = header
                parser = {"grammarSha256": digest(grammar), "generatedNoticeSha256": digest(header)}
            if notices.keys() & texts.keys():
                raise ValueError(f"Duplicate attribution source in {name}")
            notices.update(texts)
            files[name] = {"sha256": sha256, "size": size}
            if spec["machine"] == "EM_X86_64" and name == "glibc_2.39.orig.tar.xz":
                files[name]["x86Assembly"] = verify_x86_assembly(payload, members, symbol_index)
            if texts:
                files[name]["notices"] = {path: digest(text) for path, text in texts.items()}
        if not files:
            raise ValueError(f"No source payloads listed in {descriptor}")
        if package == "glibc":
            if debian is None or len(originals) != 712:
                raise ValueError("Incomplete Ubuntu glibc comparison inputs")
            verify_glibc_patches(originals, notices, debian, spec["machine"])
        elif package == "gcc-13":
            if spec["machine"] == "EM_AARCH64":
                verify_lse(executable, atomics, originals.pop(GCC_LSE))
            verify_gcc_patch(originals, notices, debian)
        records[descriptor] = {"sha256": expected, "payloads": files}
    notice = Path(__file__).resolve().parents[1] / "licenses/manyan-linux-runtime.txt"
    if parser is None or len(notices) != 758 or notice.read_bytes() != notice_corpus(notices):
        raise ValueError("Linux Manyan notice corpus differs from verified sources")
    return records, parser


def runtime_evidence(report):
    fields = ("snapshot", "executableSha256", "releaseSha256", "packageSha256", "matchingFunctions", "matchingMembers",
              "matchingReadOnlyObjects", "matchingDataMembers", "branchComparison", "tlsComparison")
    summary = {key: report[key] for key in fields}
    summary["sourceDescriptorSha256"] = {name: source["sha256"] for name, source in report["sources"].items()}
    ordered = report.copy()
    for key in ("matches", "readOnlyObjects"):
        ordered[key] = sorted(report[key], key=lambda row: (row["archive"], row["member"], row["symbol"], row["length"]))
    canonical = json.dumps(ordered, sort_keys=True, separators=(",", ":"))
    summary["reportSha256"] = digest(canonical.encode())
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Read-only Linux Manyan archive-member observation")
    parser.add_argument("arch", choices=PINS)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--calls", type=Path)
    args = parser.parse_args()
    if args.fetch:
        (args.inputs / "sources").mkdir(parents=True, exist_ok=True)
    report = correlate(PINS[args.arch], args.inputs, args.fetch, args.calls)
    pins = Path(__file__).with_name("manyan-linux-runtime-evidence.json")
    expected = json.loads(pins.read_bytes())[args.arch]
    relink = expected.pop("relink")
    if relink["objectOnlySha256"] != report["executableSha256"] or runtime_evidence(report) != expected:
        raise ValueError("Linux Manyan observation differs from the SPDX evidence")
    print(json.dumps(report, indent=2, sort_keys=True))
