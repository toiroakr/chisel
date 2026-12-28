"""Audit-only exact relink and archive-member observations for Windows Manyan.

The inventory is evidence of selected archive members under the pinned linker,
not proof of all inlined/header attribution or a redistribution authorization.
"""
import hashlib
import importlib.util
import json
import pathlib
import re
import shlex
import struct
import subprocess
import sys
from fractions import Fraction

import manyan_zig_text
import pe_runtime

INVENTORY = json.loads(pathlib.Path(__file__).with_name("manyan-windows-link-inventory.json").read_text())
LOADED = re.compile(r"^lld-link: Loaded ([^()]+)\(([^()]+)\) for (.+)$")


def parse_static_members(trace):
    selected = {}
    for line in trace.splitlines():
        if not line.startswith("lld-link: Loaded "):
            continue
        match = LOADED.fullmatch(line)
        if not match:
            raise RuntimeError(f"Unrecognized linker member record: {line}")
        archive, member, trigger = match.groups()
        if member.lower().endswith(".dll"):
            # These are import-library entries, not copies of DLL code.
            continue
        if not member.lower().endswith(".obj"):
            raise RuntimeError(f"Unrecognized linker member type: {member}")
        key = f"{archive}({member})"
        if key in selected:
            raise RuntimeError(f"Ambiguous duplicate loaded archive member: {key}")
        selected[key] = trigger
    if not selected:
        raise RuntimeError("No static archive selection evidence")
    return selected


def check_inventory(trace, arch, root):
    actual = parse_static_members(trace)
    expected = INVENTORY["targets"][arch]
    if actual.keys() != expected.keys():
        raise RuntimeError(f"Static link inventory changed: extra={sorted(actual.keys()-expected.keys())}, missing={sorted(expected.keys()-actual.keys())}")
    for key, item in expected.items():
        # Distinguish gdtoa/misc.c from the same-named winpthreads archive member;
        # the full trigger inventory is also fixed to expose future selection changes.
        if actual[key] != item["trigger"]:
            raise RuntimeError(f"Archive selection changed: {key}")
        if "source" in item:
            path = root / item["source"]
            if hashlib.sha256(path.read_bytes()).hexdigest() != item["sha256"]:
                raise RuntimeError(f"Audited source changed: {item['source']}")
    return actual


def relink_arguments(driver_log, original, replay_output, map_path):
    lines = [line for line in driver_log.splitlines() if line.startswith("lld-link ")]
    if len(lines) != 1:
        raise RuntimeError("Expected exactly one lld-link driver invocation")
    args = shlex.split(lines[0])[1:]
    outputs = [arg for arg in args if arg.upper().startswith("-OUT:")]
    if len(outputs) != 1 or outputs[0][5:] != original:
        raise RuntimeError("Unexpected driver output filename")
    direct = sorted(pathlib.Path(a).name for a in args if a.lower().endswith(".obj") and not a.startswith("-"))
    if direct != ["crt2.obj", "manyan-std.obj", "manyan.obj"]:
        raise RuntimeError(f"Unexpected direct object inputs: {sorted(direct)}")
    return ["/verbose", "/map:" + str(map_path), "/lldmap:" + str(pathlib.Path(map_path).with_suffix(".lldmap")), *[
        "-OUT:" + replay_output if arg == outputs[0] else arg for arg in args
    ]]



RUNTIME_OBJECTS = ("crt2.obj", "zigc:zigc_zcu.obj", "compiler_rt:compiler_rt_zcu.obj")


def runtime_map_records(text):
    """Parse all runtime map records, including aliases and addresses."""
    records = {name: [] for name in RUNTIME_OBJECTS}
    for line in text.splitlines():
        parts = line.split()
        if parts and parts[-1] in records:
            if (len(parts) != 4 or
                    not re.fullmatch(r"[0-9a-fA-F]{4}:[0-9a-fA-F]{8}", parts[0]) or
                    not re.fullmatch(r"[0-9a-fA-F]{16}", parts[2])):
                raise RuntimeError("Unrecognized runtime map record")
            records[parts[-1]].append(parts[:3])
    return records


def runtime_map_symbols(text):
    """Retain the raw names for diagnostic evidence, not a byte attribution."""
    return {name: sorted(row[1] for row in rows)
            for name, rows in runtime_map_records(text).items()}


def zig_map_sources(text):
    groups = {}
    for obj, rows in runtime_map_records(text).items():
        if obj == "crt2.obj":
            continue
        for offset, name, address in rows:
            groups.setdefault((obj, offset, address), []).append(name)
    sources = set()
    for (obj, offset, address), names in groups.items():
        compiler = obj == "compiler_rt:compiler_rt_zcu.obj"
        if compiler and len(names) == 1 and re.fullmatch(r"__anon_[0-9]+", names[0]):
            continue
        labels = []
        for name in names:
            if name.startswith("__anon_"):
                raise RuntimeError(f"Unexpected anonymous Zig alias: {name}")
            if re.fullmatch(r"\w+|\.weak\.\w+\.default", name, re.ASCII):
                continue
            if compiler and re.fullmatch(r"math\.ldexp\.ldexp__func_[0-9]+", name):
                labels.append("std/math/ldexp.zig")
            elif re.fullmatch(r"compiler_rt(?:\.\w+)?\.\w+" if compiler else r"c\.\w+\.\w+", name, re.ASCII):
                labels.append(name.rsplit(".", 1)[0].replace(".", "/") + ".zig")
            else:
                raise RuntimeError(f"Unrecognized Zig map label: {obj} {name}")
        if len(labels) != 1:
            raise RuntimeError(f"Expected one qualified Zig label at {obj} {offset} {address}: {names}")
        sources.add(labels[0])
    return sources


def runtime_map_fingerprint(text):
    records = runtime_map_records(text)
    namespaces = set()
    for row in records["compiler_rt:compiler_rt_zcu.obj"]:
        # Exact-byte CI and independent local maps observed a uniform namespace
        # shift of 2**28 or 3 * 2**26 across every anonymous runtime identifier.
        # Preserve the low 26 bits and reject nonuniform namespace changes.
        # Both addresses, object identity, multiplicity and other names remain exact.
        match = re.fullmatch(r"__anon_([0-9]+)", row[1])
        if match:
            value = int(match.group(1))
            if not 0 <= value < 2**32 or str(value) != match.group(1):
                raise RuntimeError("Unexpected anonymous runtime symbol identifier")
            namespace, ordinal = divmod(value, 2**26)
            namespaces.add(namespace)
            row[1] = "__anon_" + str(ordinal)
    if len(namespaces) > 1:
        raise RuntimeError("Nonuniform anonymous runtime symbol namespace")
    canonical = json.dumps({name: sorted(rows) for name, rows in records.items()},
                           sort_keys=True, separators=(",", ":")).encode()
    return {"counts": {name: len(rows) for name, rows in records.items()},
            "sha256": hashlib.sha256(canonical).hexdigest()}


def runtime_header_notice(root):
    crt = (root / "libc/mingw/crt/crtexe.c").read_text()
    stdarg = (root / "libc/include/any-windows-any/stdarg.h").read_text()
    crt_notice = re.match(r"/\*.*?\*/", crt, re.S)
    stdarg_notice = re.match(r"/\*.*?\*/\s*/\*.*?\*/", stdarg, re.S)
    if not crt_notice or not stdarg_notice:
        raise RuntimeError("Expected exact runtime source notice blocks")
    return ("Observed direct CRT and GCC-derived header notices from pinned Zig 0.17.1\n"
            "These are the exact source notices, not a legal conclusion. The header exception\n"
            "explicitly refers to GCC; the observed driver is Clang. Cache membership does\n"
            "not establish whether copyrightable header code survives in an executable.\n\n"
            "lib/libc/mingw/crt/crtexe.c\n" + crt_notice[0] + "\n\n"
            "lib/libc/include/any-windows-any/stdarg.h\n" + stdarg_notice[0] + "\n")


def check_runtime_evidence(root, arch, map_text, notices):
    """Check exact observed names and pinned runtime sources; preserve notices."""
    runtime = INVENTORY["runtime"]
    fingerprint = runtime_map_fingerprint(map_text)
    if fingerprint != runtime["mapSymbols"][arch]:
        raise RuntimeError(f"Direct CRT or Zig runtime map symbols changed: expected={runtime['mapSymbols'][arch]}, actual={fingerprint}")
    missing = zig_map_sources(map_text) - runtime["sourceSha256"].keys()
    if missing:
        raise RuntimeError(f"Unpinned Zig runtime sources: {sorted(missing)}")
    for source, expected in runtime["sourceSha256"].items():
        if hashlib.sha256((root / source).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Audited runtime source changed: {source}")
    if hashlib.sha256((root.parent / "LICENSE").read_bytes()).hexdigest() != runtime["zigLicenseSha256"]:
        raise RuntimeError("Pinned Zig license changed")
    if (notices / "zig-0.17.1-manyan-musl.txt").read_bytes() != (root / "libc/musl/COPYRIGHT").read_bytes():
        raise RuntimeError("Pinned musl copyright notice changed")
    if (notices / "zig-0.17.1-manyan-crt-stdarg.txt").read_bytes() != runtime_header_notice(root).encode():
        raise RuntimeError("Pinned direct CRT/header notices changed")
    math_notice = notices / "zig-0.17.1-manyan-musl-math.txt"
    if hashlib.sha256(math_notice.read_bytes()).hexdigest() != "b807e01b3b40be47c9f4905ecbc54399bc6846c8bbc53b87e799ecde13a6f122":
        raise RuntimeError("Pinned musl math notices changed")
    llvm = notices / "zig-0.17.1-manyan-llvm.txt"
    if hashlib.sha256(llvm.read_bytes()).hexdigest() != "603bdbcb07f347f9c3efca0e92239729531de30be5d7e1bf74cbf5596165df47":
        raise RuntimeError("Pinned LLVM compiler-rt notices changed")
    return fingerprint

def math_tables(root):
    tables = {}
    for module, name, prefix, fmt, count in (
        ("rem_pio2_large", "init_jk", "[_]i32{", "i", 4),
        ("rem_pio2_large", "ipio2", "[_]i32{", "i", 690),
        ("rem_pio2_large", "PIo2", "[_]f64{", "d", 8),
        ("sqrt", "rsqrt_tab", "[128]u16 = .{", "H", 128),
        ("log", "tab", "[128]struct { invc: f64, logc: f64 }{", "d", 256),
        ("log", "tab2", "[128]struct { chi: f64, clo: f64 }{", "d", 256),
        ("exp", "half", "[_]f64{", "d", 2),
    ):
        path = f"compiler_rt/{module}.zig"
        data = (root / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != INVENTORY["runtime"]["sourceSha256"][path]:
            raise RuntimeError(f"Changed math source: {path}")
        decl = "const " + name + (": " if name == "rsqrt_tab" else " = ") + prefix
        source = re.sub(r"//[^\n]*", "", data.decode())
        if source.count(decl) != 1:
            raise RuntimeError(f"Expected one math table: {name}")
        body = source.split(decl)[1].split("};", 1)[0]
        if module == "log":
            values = re.findall(r"=\s*(-?0x[0-9a-f.]+p[+-][0-9]+)", body)
            numbers = list(map(float.fromhex, values))
        else:
            values = body.strip().rstrip(",").split(",")
            numbers = [float(v) if fmt == "d" else int(v, 0) for v in values]
        if len(numbers) != count:
            raise RuntimeError(f"Wrong math table size: {name} {len(numbers)}")
        tables[name] = struct.pack(f"<{count}{fmt}", *numbers)
    return tables


def verify_comparison_data(binary, rows, labels, locate):
    values = ((0, 0), (0, 1), (-1, 1), (1, 1))
    if len(labels) != len(values):
        raise RuntimeError("Unexpected comparison data count")
    for index, (rva, offset, section) in enumerate(labels):
        if (section != ".rdata" or rva != 0x18f898 + index * 16 or offset != locate(rva, 9)
                or struct.unpack_from("<qB", binary, offset) != values[index]):
            raise RuntimeError("Unexpected x64 comparison data")

    sites = {
        "__getf2": (0x14e6a0, (0x52, 0x79, 0x82, 0x9f, 0xa6)),
        "__cmptf2": (0x14e770, (0x52, 0x84, 0x98, 0xc5, 0xcc)),
    }
    for name, (start, offsets) in sites.items():
        entries = [row for row in rows if row[1] == "compiler_rt.comparef." + name]
        if (len(entries) != 1 or entries[0][3] != ".text" or entries[0][5] != start
                or entries[0][6] != locate(start, offsets[-1] + 7, True)):
            raise RuntimeError(f"Unexpected comparison function: {name}")
        for delta, slot, modrm in zip(offsets, (0, 2, 1, 1, 3), (13, 13, 13, 5, 13), strict=True):
            address = start + delta
            opcode, displacement = struct.unpack_from("<3si", binary, locate(address, 7, True))
            if opcode != bytes((0x48, 0x8d, modrm)) or address + 7 + displacement != labels[slot][0]:
                raise RuntimeError(f"Unexpected comparison reference: {name}+{delta:#x}")
    print(f"x64: verified 10 comparison references to {json.dumps([row[0] for row in labels])}")


def match_math_tables(arch, binary, map_text, tables):
    marker = re.compile(r"\scompiler_rt:compiler_rt_zcu\.obj\s*$")
    rows = pe_runtime.map_rows(binary, arch, map_text, marker, {"compiler_rt:compiler_rt_zcu.obj"})
    anonymous = sorted((row[5], row[6], row[3]) for row in rows if re.fullmatch(r"__anon_[0-9]+", row[1]))
    if len(anonymous) != {"arm64": 7, "x64": 11}[arch] or len(tables) != 7:
        raise RuntimeError("Unexpected anonymous runtime data count")
    locate = pe_runtime.interval_locator(binary)
    result = []
    for (name, data), (rva, offset, section) in zip(tables.items(), anonymous):
        if (section != ".rdata" or offset != locate(rva, len(data))
                or binary[offset:offset + len(data)] != data):
            raise RuntimeError(f"Unmatched compiler runtime table: {name}")
        result.append([name, rva, len(data), hashlib.sha256(data).hexdigest()])
    if any(rva + size > following[0] for (_, rva, size, _), following in zip(result, anonymous[1:])):
        raise RuntimeError("Overlapping compiler runtime data")
    if arch == "x64":
        verify_comparison_data(binary, rows, anonymous[len(tables):], locate)
    return result


ATAN_SHA256 = "092c689cd1bd8f648fd7535947dd8bff3785dea4ee73bbec2cb20cc5be24e45b"


def atan_coefficient(literal):
    value = Fraction(literal)
    magnitude = abs(value)
    exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    if magnitude < Fraction(2) ** exponent:
        exponent -= 1
    significand = round(magnitude * Fraction(2) ** (63 - exponent))
    if not 2**63 <= significand < 2**64:
        raise RuntimeError("Unexpected atan coefficient magnitude")
    return struct.pack("<QH", significand, (0x8000 if value < 0 else 0) + 16383 + exponent)


def verify_atan(root, binary):
    source = (root / "std/math/atan.zig").read_bytes()
    if hashlib.sha256(source).hexdigest() != ATAN_SHA256:
        raise RuntimeError("Unexpected atan source")
    body = source.decode().split("const aT: []const f80 = &.{", 1)[1].split("};", 1)[0]
    values = [atan_coefficient(v.strip()) for v in body.split(",") if v.strip()]
    if len(values) != 13:
        raise RuntimeError("Unexpected atan coefficient count")
    locate = pe_runtime.interval_locator(binary)
    for slot, index in enumerate((12, 10, 8, 6, 4, 2, 0, 11, 9, 7, 5, 3, 1)):
        rva = 0x18b090 + 16 * slot
        offset = locate(rva, 10)
        if binary[offset:offset + 10] != values[index] or binary.count(values[index]) != 1:
            raise RuntimeError(f"Unexpected atan coefficient {index} at {rva:#x}")
    print("x64: verified 13 extended precision atan coefficients")


def replay_rel32(data, base, records, targets):
    result = bytearray(data)
    end = 0
    for offset, symbol, kind in records:
        if kind != 4 or symbol not in targets or offset < end or offset + 4 > len(result):
            raise ValueError("Unexpected AMD64 REL32 record")
        end = offset + 4
        addend, = struct.unpack_from("<i", result, offset)
        struct.pack_into("<i", result, offset, targets[symbol] + addend - (base + end))
    return bytes(result)


def runtime_text_targets(obj, records, labels):
    start, count = struct.unpack_from("<II", obj, 8)
    strings = start + count * 18
    required = {symbol for _, symbol, _ in records}
    definitions = {}
    functions = {}
    index = 0
    while index < count:
        raw, value, section, kind, storage, aux = struct.unpack_from("<8sIhHBB", obj, start + index * 18)
        if index in required:
            if (raw != b".text\0\0\0" or value or kind or storage != 3 or aux != 1 or section <= 0
                    or obj[20 + 40 * (section - 1):28 + 40 * (section - 1)] != raw):
                raise ValueError("Invalid runtime relocation target")
            definitions[index] = section
        if section > 0 and kind == 0x20 and storage == 3 and not value:
            if raw[:4] == bytes(4):
                offset = int.from_bytes(raw[4:], "little")
                if offset < 4 or strings + offset >= len(obj):
                    raise ValueError("Invalid runtime symbol offset")
                raw = obj[strings + offset:obj.index(b"\0", strings + offset)]
            name = raw.rstrip(b"\0").decode("ascii")
            if name in labels:
                functions.setdefault(section, []).append(labels[name])
        index += 1 + aux
    if (len(definitions) != 32 or len(set(definitions.values())) != 32
            or any(len(functions.get(section, [])) != 1 for section in definitions.values())):
        raise ValueError("Expected 32 unambiguous compiler runtime targets")
    targets = {symbol: functions[section][0] for symbol, section in definitions.items()}
    if len(set(targets.values())) != 32:
        raise ValueError("Aliased compiler runtime targets")
    return targets


def verify_x64_runtime_data(args, binary, link_map, rows):
    member = "compiler_rt:compiler_rt_zcu.obj"
    obj = manyan_zig_text.single_member(manyan_zig_text.archive(args, "compiler_rt"), "compiler_rt_zcu.obj")
    mapped = pe_runtime.map_rows(binary, "x64", link_map, re.compile(re.escape(member)), {member})
    labels = {row[1]: row[5] for row in mapped if row[3] == ".text"}
    if len(labels) != sum(row[3] == ".text" for row in mapped):
        raise ValueError("Duplicate runtime text label")

    pair = struct.pack("<dd", 0.5, -0.5)
    if binary.count(pair) != 2:
        raise ValueError("Unexpected runtime constant count")
    sections, = struct.unpack_from("<H", obj, 2)
    candidates = []
    for index in range(sections):
        name, size, pointer, reloc, count, flags = struct.unpack_from("<8s8xIII4xH2xI", obj, 20 + 40 * index)
        if name == b".rdata\0\0" and size in (10880, 16) and pair in obj[pointer:pointer + size]:
            candidates.append((size, pointer, reloc, count, flags))
    if sorted(item[0] for item in candidates) != [16, 10880]:
        raise ValueError("Unexpected compiler runtime data sections")
    for size, pointer, reloc, count, flags in candidates:
        rva, position, expected = (0x18f888, 0, 0) if size == 16 else (0x18b1f0, 0x1300, 148)
        data = obj[pointer:pointer + size]
        if (data[position:position + 16] != pair or count != expected or flags & 0x01000000
                or (count and reloc != pointer + size)):
            raise ValueError("Unexpected runtime constant layout")
        if count:
            records = list(struct.iter_unpack("<IIH", obj[reloc:reloc + count * 10]))
            if len(records) != count:
                raise ValueError("Truncated runtime relocation records")
            data = replay_rel32(data, rva, records, runtime_text_targets(obj, records, labels))
        hits = [row[4] for row in rows if row[:4] == ["compiler_rt_zcu.obj", ".rdata", rva, size]]
        if len(hits) != 1 or binary[hits[0]:hits[0] + size] != data:
            raise ValueError("Relocated runtime data differs from the executable")

    lea = labels["compiler_rt.exp.exp"] + 0xc7
    at = pe_runtime.interval_locator(binary)(lea, 7, code=True)
    if binary[at:at + 3] != b"\x48\x8d\x0d" or lea + 7 + struct.unpack_from("<i", binary, at + 3)[0] != 0x18f888:
        raise ValueError("Unexpected exp table reference")


def verify_math_tables(root, arch, binary, map_text):
    expected = {
        "x64": "8e989bef0b42ba5e893f148db8859da97015c487a2035e3406704887e33320a4",
        "arm64": "bcddd06701b13607ec73f246617d50b55c6581f5396f2e4f191c5af788cd0f61",
    }
    if arch == "x64":
        verify_atan(root, binary)
    records = match_math_tables(arch, binary, map_text, math_tables(root))
    if pe_runtime.canonical_sha256(records) != expected[arch]:
        raise RuntimeError("Unexpected compiler runtime table evidence")
    print(f"{arch}: compiler runtime data {json.dumps(records)}")


MATH_HEADER_SHA256 = "78c02aba46623338ff401fc63bf7f9a0473e3dd7e204b43e0a8104d1b1957e9c"


def verify_initenv(binary, arch, link_map):
    accessor = "libmingw32:__p___initenv.obj"
    storage = "libmingw32:__initenv.obj"
    marker = re.compile(r"\s+libmingw32:(?:__p_)?__initenv\.obj\b")
    rows = pe_runtime.map_rows(binary, arch, link_map, marker, {accessor, storage})
    locate = pe_runtime.interval_locator(binary)
    optional = struct.unpack_from("<I", binary, 60)[0] + 24
    base = struct.unpack_from("<Q", binary, optional + 24)[0]

    def label(member, symbol, section):
        matches = [r for r in rows if r[0] == member and r[1] == symbol and r[3] == section]
        if len(matches) != 1:
            raise RuntimeError("Missing or ambiguous MinGW environment label: " + symbol)
        return matches[0]

    start = label(accessor, "__p___initenv", ".text")[5]
    ref = label(accessor, ".refptr.__imp___initenv", ".rdata")[5]
    slot = label(storage, "__imp___initenv", ".data")[5]
    _, _, index, _, delta, local, offset = label(storage, "local__initenv", ".data")
    size, _, raw_size = struct.unpack_from("<III", binary, optional + 240 + 40*(index-1) + 8)
    if offset is not None or delta < raw_size or delta + 8 > size or (ref | slot | local) & 7:
        raise RuntimeError("Invalid MinGW environment storage")
    for source, target in ((ref, slot), (slot, local)):
        if struct.unpack_from("<Q", binary, locate(source, 8))[0] != base + target:
            raise RuntimeError("MinGW environment pointer differs from its mapped destination")
    if arch == "x64":
        displacement = ref - (start + 11)
        if not -(1 << 31) <= displacement < (1 << 31):
            raise RuntimeError("MinGW environment displacement out of range")
        code = bytes.fromhex("554889e5488b05") + struct.pack("<i", displacement) + bytes.fromhex("488b005dc3")
    else:
        pages = (ref >> 12) - (start >> 12)
        if start % 4 or not -(1 << 20) <= pages < (1 << 20):
            raise RuntimeError("Invalid ARM64 environment reference")
        page = 0x90000008 | ((pages & 3) << 29) | (((pages >> 2) & 0x7ffff) << 5)
        code = struct.pack("<IIII", page, 0xf9400108 | ((ref & 0xfff) << 7), 0xf9400100, 0xd65f03c0)
    position = locate(start, len(code), True)
    if binary[position:position + len(code)] != code:
        raise RuntimeError("Unexpected MinGW environment accessor")


def verify_source_data(root, arch, rows, binary):
    def source(member, path):
        item = INVENTORY["targets"][arch][f"libmingw32.lib({member})"]
        if item.get("source") != "libc/mingw/" + path:
            raise RuntimeError(f"Unexpected source for {member}")
        return (root / item["source"]).read_text()

    hd = source("hd_init.obj", "gdtoa/hd_init.c")
    table, = re.findall(r"#else\s+unsigned char hexdig\[256\] = \{([\d,\s]+)\};\s*#endif", hd)
    values = bytes(int(value) for value in table.split(","))
    if len(values) != 256:
        raise RuntimeError("Incomplete gdtoa hexdig table")
    merr = source("merr.obj", "crt/merr.c")
    literals = re.findall(r'"([^"\n]+)"', merr)
    if len(literals) != 8:
        raise RuntimeError("Unexpected math error strings")
    messages = [s.replace("\\n", "\n").encode("ascii") + b"\0" for s in literals]

    def observed(member, section):
        return [(size, digest) for obj, name, _, size, _, digest in rows if (obj, name) == (member, section)]

    if observed("hd_init.obj", ".data$__hexdig_D2A") != [(256, hashlib.sha256(values).hexdigest())]:
        raise RuntimeError("gdtoa hexdig table differs from the executable")
    data = observed("merr.obj", ".rdata")
    if (len(data) != 9 or data[-1][0] != 24
            or data[:-1] != [(len(chunk), hashlib.sha256(chunk).hexdigest()) for chunk in messages]):
        raise RuntimeError("Math error strings differ from the executable")

    raw = (root / "libc/include/any-windows-any/math.h").read_bytes()
    if hashlib.sha256(raw).hexdigest() != MATH_HEADER_SHA256:
        raise RuntimeError("Unreviewed MinGW math header")
    header = raw.decode("ascii")
    cases = re.findall(r'case\s+(_\w+):\s*type\s*=\s*"([^"]+)";', merr)
    addresses = [rva for obj, name, rva, *_ in rows if (obj, name) == ("merr.obj", ".rdata")]
    if len(cases) != 6:
        raise RuntimeError("Unexpected math error cases")
    offsets = {}
    for i, (case, text) in enumerate(cases):
        numbers = re.findall(rf"^#define[ \t]+{case}[ \t]+(\d+)\b", header, re.M)
        if len(numbers) != 1 or messages[i] != text.encode("ascii") + b"\0":
            raise RuntimeError("Unexpected math error definition: " + case)
        offsets[int(numbers[0])] = addresses[i] - addresses[-1]
    if sorted(offsets) != list(range(1, 7)):
        raise RuntimeError("Unexpected math error numbers")
    relative = struct.pack("<6i", *(offsets[i] for i in range(1, 7)))
    if data[-1][1] != hashlib.sha256(relative).hexdigest():
        raise RuntimeError("Math error offsets differ from the executable")

    strtodg = source("strtodg.obj", "gdtoa/strtodg.c")
    tokens = re.findall(r'match\(&s,\s*"([^"]+)"\)', strtodg)
    strings = [s.encode("ascii") + b"\0" for s in tokens]
    chunks = observed("strtodg.obj", ".rdata")
    if (len(strings) != 3 or len(chunks) != (5 if arch == "x64" else 4)
            or chunks[1:4] != [(len(chunk), hashlib.sha256(chunk).hexdigest()) for chunk in strings]):
        raise RuntimeError("gdtoa special value strings differ from the executable")

    misc = source("misc.obj", "gdtoa/misc.c")

    def check_table(member, text, label, pattern, fmt, parse):
        matches = re.findall(pattern, text)
        if len(matches) != 1:
            raise RuntimeError("Missing or ambiguous gdtoa initializer: " + label)
        try:
            content = struct.pack(fmt, *map(parse, matches[0].split(",")))
        except (ValueError, struct.error) as error:
            raise RuntimeError("Invalid gdtoa initializer: " + label) from error
        expected = (len(content), hashlib.sha256(content).hexdigest())
        if observed(member, ".rdata$" + label) != [expected]:
            raise RuntimeError("gdtoa initializer differs from the executable: " + label)

    check_table("strtodg.obj", strtodg, "fivesbits",
                r"static const int\s+fivesbits\[\]\s*=\s*\{([\d,\s]+)\};", "<23i", int)
    optional = struct.unpack_from("<I", binary, 60)[0] + 24
    if struct.unpack_from("<H", binary, optional)[0] != 0x20b:
        raise RuntimeError("Expected PE32+ for gdtoa references")
    image_base = struct.unpack_from("<Q", binary, optional + 24)[0]
    check_table("misc.obj", misc, "__pow5mult_D2A.p05", r"static int p05\[3\]\s*=\s*\{([\d,\s]+)\};", "<3i", int)
    for name, count in (("bigtens", 5), ("tinytens", 5), ("tens", 23)):
        pattern = r"const double\s+" + name + r"\[\]\s*=\s*\{([\de,\s-]+)\};"
        label = "__" + name + "_D2A"
        check_table("misc.obj", misc, label, pattern, f"<{count}d", float)
        address, = [rva for obj, section, rva, *_ in rows
                    if (obj, section) == ("misc.obj", ".rdata$" + label)]
        pointer = struct.pack("<Q", image_base + address)
        if observed("strtodg.obj", ".rdata$.refptr." + label) != [(8, hashlib.sha256(pointer).hexdigest())]:
            raise RuntimeError("gdtoa table reference differs from the executable: " + label)


DIRECT_INPUTS = {
    "x64": {
        "crt2.obj": "a02ff18fcb00f5c1f31371ffecc84ee750c9430e85880578e7ae6b954a8198cc",
        "manyan-std.obj": "bdd9539c77589c5309c75b5ba3463837d7954d0353c7ceb0ff004e5d95f6cd93",
        "manyan.obj": "5f6eee1f91477cde0bd9e8aa4b8ca2ae340468542a1c8ab50bc4004baea1ac55"
    },
    "arm64": {
        "crt2.obj": "4239f02ff30a6ab87c0e73f3bb58b1fb2d0e682fb5725666006fd05a796b3960",
        "manyan-std.obj": "0277e30ed281be82b70baf84840d2897076f1fc63caaf38ac84f72a498beee03",
        "manyan.obj": "64ede7c9e9f9e579d7da9ada1595a7fa4e6b012fb5f8b2b38910fa3cde644a46"
    }
}


def compare_direct_code(arch, raw, linked, fields):
    allowed = {"x64": {4}, "arm64": {3, 4, 6, 7}}[arch]
    if len(raw) != len(linked):
        raise ValueError("Direct code size mismatch")
    cursor = 0
    for offset, kind in fields:
        if (kind not in allowed or not cursor <= offset <= len(raw) - 4
                or (arch == "arm64" and offset % 4)):
            raise ValueError("Invalid direct code relocation")
        if raw[cursor:offset] != linked[cursor:offset]:
            raise ValueError("Direct code mismatch")
        if arch == "arm64" and not pe_runtime.arm64_relocation_matches(raw, linked, offset, kind):
            raise ValueError("Direct code relocation changed an ARM64 opcode or register")
        cursor = offset + 4
    if raw[cursor:] != linked[cursor:]:
        raise ValueError("Direct code mismatch")


def direct_digest(binary, arch, table, rows, path, body):
    name = pathlib.Path(path).name
    locate = pe_runtime.interval_locator(binary)
    pattern = r"^([0-9a-fA-F]{8}) ([0-9a-fA-F]{8}) +[0-9]+ +" + re.escape(path) + r":\((\.text[^)]*)\)$"
    matches = [m.groups() for line in table.decode().splitlines() if (m := re.fullmatch(pattern, line))]
    if len(matches) != 1 or matches[0][2] != ".text":
        raise ValueError(f"Expected a single .text section for {name}")
    address, length, _ = matches[0]
    contributions = [(".text", int(address, 16), int(length, 16))]
    contributions.extend((section, rva, size) for obj, section, rva, size, _, _ in rows if obj == name)
    code = pe_runtime.coff_sections(body, arch, initialized=False)
    data = pe_runtime.coff_sections(body, arch, initialized=True)
    used = set()
    records = []
    for section, rva, size in contributions:
        executable = section == ".text"
        sections = code if executable else data
        (index, raw, fields), = sections.get((section, size), ())
        if index in used:
            raise ValueError("Repeated direct input section")
        used.add(index)
        offset = locate(rva, size, code=executable)
        linked = binary[offset:offset + size]
        if executable:
            compare_direct_code(arch, raw, linked, fields)
        elif manyan_zig_text.data_match(name, section, linked, raw, fields, arch) is None:
            raise ValueError("Direct data mismatch")
        records.append([index, section, rva, size, fields, hashlib.sha256(raw).hexdigest(),
                        hashlib.sha256(linked).hexdigest()])
    return pe_runtime.canonical_sha256(records)


CRT_SHA256 = {
    "x64": "eafe232fffe1ecde6dd51decf1be2f4e8a2af6050697ed2457abe790e0e9319f",
    "arm64": "d998eb0e3662496302b1a427d1a651d04f11bb6e39f59e9d95d0cac94428ca42",
}
CRT_CODE_FIXUPS = {
    "x64": "59f0bdaa1bf35b7d252ac4d64f24d96ceae8e62a10a4e46efbc1c18432956363",
    "arm64": "021002e5f8a77a4452f1f3136fbf908ecb7ba4af20190f74441f9488813e5aa4",
}
CRT_TARGETS = {
    "_MINGW_INSTALL_DEBUG_MATHERR": "mingw_matherr",
    "__dyn_tls_init_callback": "tlssup",
    "__globallocalestatus": "xthdloc",
    "__mingw_app_type": "mingw_helpers",
    "__mingw_initltsdrot_force": "tlssup",
    "__mingw_initltsdyn_force": "tlssup",
    "__mingw_initltssuo_force": "tlssup",
    "__native_startup_lock": "natstart",
    "__native_startup_state": "natstart",
    "__xc_a": "cinitexe",
    "__xc_z": "cinitexe",
    "__xi_a": "cinitexe",
    "__xi_z": "cinitexe",
    "_commode": "xncommod",
    "_dowildcard": "wildcard",
    "_fmode": "xtxtmode",
    "_newmode": "_newmode",
}


def crt_symbol(body, symbol):
    symbols, count = struct.unpack_from("<II", body, 8)
    name, value, section, kind, storage, aux = struct.unpack_from("<8sIhHBB", body, symbols + symbol * 18)
    if name[:4] == bytes(4):
        offset = int.from_bytes(name[4:], "little")
        if offset < 4:
            raise ValueError("Invalid startup symbol name")
        start = symbols + count * 18 + offset
        name = body[start:body.index(b"\0", start)]
    return name.rstrip(b"\0").decode("ascii"), value, section, kind, storage, aux


def crt_relocations(body, arch):
    if hashlib.sha256(body).hexdigest() != CRT_SHA256[arch]:
        raise ValueError("Review the MinGW startup object")
    sections = pe_runtime.coff_sections(body, arch, initialized=True)
    targets = {}
    for (section, size), entries in sections.items():
        if not section.startswith(".rdata$.refptr."):
            continue
        (index, raw, fields), = entries
        if size != 8 or raw != bytes(8) or fields != [[0, {"x64": 1, "arm64": 14}[arch]]]:
            raise ValueError("Unexpected startup pointer relocation")
        reloc = struct.unpack_from("<I", body, 20 + (index - 1) * 40 + 24)[0]
        symbol = struct.unpack_from("<I", body, reloc + 4)[0]
        label, value, number, kind, storage, aux = crt_symbol(body, symbol)
        if (value, number, kind, storage, aux) != (0, 0, 0, 2, 0):
            raise ValueError("Expected an undefined external startup symbol")
        if section != ".rdata$.refptr." + label:
            raise ValueError("Redirected startup pointer")
        targets[section] = label
    if set(targets.values()) != CRT_TARGETS.keys() | {"__ImageBase"}:
        raise ValueError("Review the startup pointer inventory")
    return targets


def verify_crt_pointers(binary, arch, body, rows, link_map):
    targets = crt_relocations(body, arch)
    owners = {label: f"libmingw32:{member}.obj" for label, member in CRT_TARGETS.items()}
    owners.update({".refptr." + label: "crt2.obj" for label in targets.values()})
    marker = re.compile(r"^\s*\S+\s+(?:" + "|".join(map(re.escape, owners)) + r")(?:\s|$)")
    labels = {}
    for member, label, _, section, _, rva, _ in pe_runtime.map_rows(binary, arch, link_map, marker, set(owners.values())):
        if member != owners[label] or label in labels or section not in (".data", ".rdata"):
            raise ValueError("Unexpected startup pointer label: " + label)
        labels[label] = rva
    if labels.keys() != owners.keys():
        raise ValueError("Missing startup pointer label")
    pe = struct.unpack_from("<I", binary, 60)[0]
    base = struct.unpack_from("<Q", binary, pe + 48)[0]
    image = [line.split() for line in link_map.splitlines() if line.split()[1:2] == ["__ImageBase"]]
    if image != [["0000:00000000", "__ImageBase", f"{base:016x}", "<linker-defined>"]]:
        raise ValueError("Unexpected image base label")
    labels["__ImageBase"] = 0
    locate = pe_runtime.interval_locator(binary)
    for name, section, rva, size, _, _ in rows:
        if name != "crt2.obj":
            continue
        label = targets.pop(section, None)
        if not label or size != 8 or rva != labels[".refptr." + label]:
            raise ValueError("Unexpected startup pointer slot")
        if struct.unpack_from("<Q", binary, locate(rva, 8))[0] != base + labels[label]:
            raise ValueError("Incorrect startup pointer destination: " + label)
    if targets:
        raise ValueError("Missing startup pointer slot")


def crt_code_addend(arch, kind, raw, linked, source, target):
    if arch == "x64" and kind == 4:
        addend = int.from_bytes(raw, "little", signed=True)
        valid = int.from_bytes(linked, "little", signed=True) == target + addend - source - 4
    else:
        before = int.from_bytes(raw, "little")
        after = int.from_bytes(linked, "little")
        if kind == 3:
            addend = before & 0x03ffffff
            displacement = ((after & 0x01ffffff) - (after & 0x02000000)) * 4
            valid = addend == 0 and target - source == displacement
        elif kind == 4:
            addend = before & 0x60ffffe0
            high = ((after >> 5) & 0x3ffff) - ((after >> 5) & 0x40000)
            pages = high * 4 + ((after >> 29) & 3)
            valid = addend == 0 and (target >> 12) - (source >> 12) == pages
        elif kind in (6, 7):
            addend = (before >> 10) & 0xfff
            # The pinned object uses scalar loads and stores for these fixups.
            scale = 1 if kind == 6 else 1 << (before >> 30)
            valid = (kind == 6 or before & 0x04000000 == 0) and (
                (target & 0xfff) == (((after >> 10) & 0xfff) - addend) * scale)
        else:
            raise ValueError("Unexpected startup code relocation kind")
    if not valid:
        raise ValueError("Incorrect startup code relocation destination")
    return addend


def verify_crt_code(binary, arch, table, path, body, link_map):
    if hashlib.sha256(body).hexdigest() != CRT_SHA256[arch]:
        raise ValueError("Review the MinGW startup object")
    pattern = r"^([a-fA-F0-9]{8}) ([a-fA-F0-9]{8}) +[0-9]+ +" + re.escape(path) + r":\(\.text\)$"
    (address, length), = re.findall(pattern, table.decode(), re.M)
    rva, size = int(address, 16), int(length, 16)
    (index, raw, fields), = pe_runtime.coff_sections(body, arch, initialized=False)[".text", size]
    start = pe_runtime.interval_locator(binary)(rva, size, code=True)
    linked = binary[start:start + size]
    compare_direct_code(arch, raw, linked, fields)

    reloc = struct.unpack_from("<I", body, 20 + (index - 1) * 40 + 24)[0]
    fixups = sorted(struct.unpack_from("<IIH", body, reloc + i * 10) for i in range(len(fields)))
    symbols = {symbol: crt_symbol(body, symbol) for _, symbol, _ in fixups}
    names = sorted({entry[0] for entry in symbols.values()})
    marker = re.compile(r"^\s*\S+\s+(?:" + "|".join(map(re.escape, names)) + r")(?:\s|$)")
    labels = {}
    for owner, label, _, _, _, target, _ in pe_runtime.map_rows(binary, arch, link_map, marker, None):
        labels.setdefault(label, []).append((owner, target))

    records = []
    for offset, symbol, kind in fixups:
        name, value, section, _, _, _ = symbols[symbol]
        (owner, target), = [(owner, target) for owner, target in labels.get(name, ())
                            if section == 0 or owner == "crt2.obj"]
        if section == index and target != rva + value:
            raise ValueError("Incorrect startup local code symbol address")
        addend = crt_code_addend(arch, kind, raw[offset:offset + 4], linked[offset:offset + 4], rva + offset, target)
        records.append([offset, kind, name, owner, target, addend])
    if pe_runtime.canonical_sha256(records) != CRT_CODE_FIXUPS[arch]:
        raise ValueError("Review the Windows Manyan startup code relocation inventory")


def verify_direct_inputs(binary, arch, table, rows, paths, work, link_map):
    for name, expected in DIRECT_INPUTS[arch].items():
        path = paths[name]
        body = (work / path).read_bytes()
        if direct_digest(binary, arch, table, rows, path, body) != expected:
            raise ValueError(f"Review the Windows Manyan direct input {name}")
        if name == "crt2.obj":
            verify_crt_pointers(binary, arch, body, rows, link_map)
            verify_crt_code(binary, arch, table, path, body, link_map)


def evidence_directory(target, output_dir):
    arch = {"x86_64": "x64", "aarch64": "arm64"}[target["arch"]]
    return output_dir / arch


def capture_original_driver(command, work, target, output_dir):
    directory = evidence_directory(target, output_dir)
    directory.mkdir(parents=True, exist_ok=False)
    try:
        result = subprocess.run([*command, "-v"], cwd=work, check=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.CalledProcessError as error:
        (directory / "driver.log").write_bytes(error.stdout or b"")
        raise
    (directory / "driver.log").write_bytes(result.stdout)
    return result.stdout.decode("utf-8")


def audit_link(driver_log, work, original, target, output_dir, verify, *, build_identity=None):
    arch = {"x86_64": "x64", "aarch64": "arm64"}[target["arch"]]
    version = subprocess.check_output([sys.executable, "-m", "ziglang", "version"], text=True).strip()
    if version != INVENTORY["zigVersion"]:
        raise RuntimeError(f"Audit is pinned to Zig {INVENTORY['zigVersion']}, got {version}")
    directory = evidence_directory(target, output_dir)
    if (directory / "driver.log").read_bytes() != driver_log.encode("utf-8"):
        raise RuntimeError("Original driver evidence changed")
    map_path = directory / "link.map"
    replay = "audit-relink.exe"
    args = relink_arguments(driver_log, original, replay, map_path)
    try:
        result = subprocess.run([sys.executable, "-m", "ziglang", "lld-link", *args],
                                cwd=work, check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.CalledProcessError as error:
        (directory / "link.trace").write_bytes(error.stdout or b"")
        raise
    trace = result.stdout.decode("utf-8")
    (directory / "link.trace").write_bytes(result.stdout)
    verify(work / replay, target)
    if (work / original).read_bytes() != (work / replay).read_bytes():
        raise RuntimeError("Audited relink differs from original build")
    spec = importlib.util.find_spec("ziglang")
    if not spec or not spec.submodule_search_locations:
        raise RuntimeError("Cannot locate pinned Zig wheel")
    root = pathlib.Path(next(iter(spec.submodule_search_locations))) / "lib"
    actual = check_inventory(trace, arch, root)
    notice_path = pathlib.Path(__file__).resolve().parents[1] / "licenses/zig-0.17.1-manyan-mingw-selected.txt"
    if notice_path.read_bytes() != selected_source_notices(root).encode("utf-8"):
        raise RuntimeError("Selected-source notice file does not match pinned source blocks")
    if not map_path.is_file() or not map_path.stat().st_size:
        raise RuntimeError("Missing link map evidence")
    map_text = map_path.read_text()
    (directory / "runtime-symbols.json").write_text(json.dumps(runtime_map_symbols(map_text), sort_keys=True, indent=2) + "\n")
    runtime_symbols = check_runtime_evidence(root, arch, map_text, notice_path.parent)
    binary = (work / original).read_bytes()
    verify_math_tables(root, arch, binary, map_text)
    verify_initenv(binary, arch, map_text)
    gdtoa = INVENTORY["gdtoa"][arch]
    mingw_text = manyan_zig_text.observe_mingw(args, binary, arch, map_text, actual, gdtoa)
    if mingw_text != INVENTORY["mingwText"][arch]:
        raise RuntimeError("MinGW sections differ from the reviewed executable")
    zig_text = manyan_zig_text.observe(args, binary, arch, map_text)
    if zig_text != INVENTORY["zigText"][arch]:
        raise RuntimeError("Zig runtime sections differ from the reviewed executable")
    table = (directory / "link.lldmap").read_bytes()
    objects = {}
    paths = manyan_zig_text.data_inputs(args, actual, gdtoa, objects=objects)
    manyan_zig_text.verify_archive_code(binary, arch, table, paths, objects)
    rows = manyan_zig_text.initialized_rows(binary, table, paths)
    manyan_zig_text.verify_archive_data(binary, arch, rows, objects)
    verify_direct_inputs(binary, arch, table, rows, paths, work, map_text)
    verify_source_data(root, arch, rows, binary)
    if arch == "x64":
        verify_x64_runtime_data(args, binary, map_text, rows)
    initialized = manyan_zig_text.summarize_data(rows)
    if initialized != INVENTORY["initializedData"][arch]:
        raise RuntimeError("Initialized data differs from the reviewed input sections")
    evidence = {
        "initializedData": initialized,
        "lldMapSha256": hashlib.sha256(table).hexdigest(),
        "gdtoa": gdtoa,
        "mingwText": mingw_text,
        "zigText": zig_text,
        "binarySha256": target["sha256"],
        "mapSha256": hashlib.sha256(map_path.read_bytes()).hexdigest(),
        "traceSha256": hashlib.sha256(result.stdout).hexdigest(),
        "selectedStaticMembers": actual,
        "runtimeMapSymbols": runtime_symbols,
    }
    if build_identity is not None:
        evidence["buildIdentity"] = build_identity
    (directory / "selected.json").write_text(json.dumps(evidence, sort_keys=True, indent=2) + "\n")
    print(f"{arch}: audited {len(actual)} selected static archive members; exact executable and source pins verified")

def selected_source_notices(root):
    """Conservative full comment blocks from the pinned selected C/asm sources."""
    sources = {}
    for entries in INVENTORY["targets"].values():
        for item in entries.values():
            if "source" in item:
                previous = sources.setdefault(item["source"], item["sha256"])
                if previous != item["sha256"]:
                    raise RuntimeError(f"Conflicting source pin: {item['source']}")
    blocks = {}
    for source, expected in sorted(sources.items()):
        content = (root / source).read_bytes()
        if hashlib.sha256(content).hexdigest() != expected:
            raise RuntimeError(f"Audited source changed: {source}")
        comments = re.findall(r"/\*.*?\*/|(?:^[ \t]*//[^\n]*(?:\n|$))+", content.decode("utf-8"), re.S | re.M)
        for comment in comments:
            if re.search(r"copyright|licen[cs]e|permission to|redistribut|public domain|no warranty", comment, re.I):
                blocks.setdefault(comment.strip(), []).append(source)
    if not blocks:
        raise RuntimeError("No selected-source notice blocks found")
    return (
        "Supplemental source notices from selected Zig 0.17.1 MinGW archive members\n"
        "This is a subset of the redistribution audit. It does not cover all headers,\n"
        "direct CRT objects or Zig c/compiler_rt code, and is not release authorization.\n"
        "The complete Zig LICENSE and MinGW COPYING accompany applicable distributions.\n"
        "Identical full comment blocks are grouped with their source paths.\n\n"
        + "\n\n".join("\n".join(f"lib/{path}" for path in sorted(set(paths))) + "\n\n" + block for block, paths in blocks.items())
        + "\n"
    )
