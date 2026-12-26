"""Compare the pinned Manyan module's initial memory with mapped SDK data."""

import hashlib
import io
import re


PREFIX = b"/emsdk/upstream/emscripten/cache/sysroot/lib/wasm32-emscripten/"
MAP_SHA256 = "7322d5ba6fd59b4608d7de3b2f4d7ac3c31ba838e324a9ba4b112e8bb9f3bb27"
ROW = re.compile(
    rb"\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+("
    + re.escape(PREFIX) + rb"([\w.-]+\.a)\(([\w.-]+)\):\((\.(?:rodata|data|bss)\.[\w.-]+)\))"
)


class Reader(io.BytesIO):
    def take(self, size):
        data = self.read(size)
        if len(data) != size:
            raise ValueError("Truncated WASM data")
        return data

    def number(self, signed=False):
        value = 0
        for shift in range(0, 35, 7):
            byte = self.take(1)[0]
            value |= (byte & 127) << shift
            if byte < 128:
                if value >= 1 << 32 or (signed and (byte & 64 or value >= 1 << 31)):
                    raise ValueError("Unsupported WASM integer")
                return value
        raise ValueError("Invalid WASM integer")

    def blob(self):
        return self.take(self.number())

    def finish(self):
        if self.read(1):
            raise ValueError("Trailing WASM data")


def sections(data):
    module = Reader(data)
    if module.take(8) != b"\0asm\1\0\0\0":
        raise ValueError("Expected WASM version 1")
    result = {}
    index = 0
    while code := module.read(1):
        part = Reader(module.blob())
        name = part.blob() if code == b"\0" else code
        if name in result:
            raise ValueError("Duplicate WASM section")
        result[name] = (index, part)
        index += 1
    if b"\x0b" not in result:
        raise ValueError("Missing WASM data section")
    return result


def segments(part):
    for _ in range(part.number()):
        if part.number() != 0 or part.take(1) != b"A":
            raise ValueError("Expected active data at i32.const")
        address = part.number(signed=True)
        if part.take(1) != b"\x0b":
            raise ValueError("Unexpected WASM address expression")
        size = part.number()
        yield address, part.tell(), part.take(size)
    part.finish()


def initial_image(data):
    image = bytearray(0x90000)
    for address, _, raw in segments(sections(data)[b"\x0b"][1]):
        if address + len(raw) > len(image):
            raise ValueError("Data outside reviewed memory")
        image[address:address + len(raw)] = raw
    return image


def names(linking):
    if linking.number() != 2:
        raise ValueError("Expected WASM linking version 2")
    result = []
    while code := linking.read(1):
        part = Reader(linking.blob())
        if code != b"\x05":
            continue
        if result:
            raise ValueError("Duplicate WASM segment info")
        for _ in range(part.number()):
            result.append(part.blob().decode())
            part.number()
            part.number()
        part.finish()
    return result


def relocations(part, index):
    if part.number() != index:
        raise ValueError("Relocations target the wrong section")
    result = {}
    for _ in range(part.number()):
        kind, offset = part.number(), part.number()
        if kind not in (2, 5) or offset in result:
            raise ValueError("Expected distinct 32-bit table or memory relocations")
        symbol = part.number()
        result[offset] = kind, symbol, part.number(signed=True) if kind == 5 else 0
    part.finish()
    return result


def object_data(obj):
    parts = sections(obj)
    index, data = parts[b"\x0b"]
    labels = names(parts[b"linking"][1])
    pending = relocations(parts[b"reloc.DATA"][1], index) if b"reloc.DATA" in parts else {}
    entries = list(segments(data))
    if len(set(labels)) != len(labels) or len(labels) != len(entries):
        raise ValueError("Ambiguous object data names")
    result = {}
    for label, (_, start, raw) in zip(labels, entries):
        slots = []
        for offset in sorted(pending):
            if start <= offset < start + len(raw):
                if offset + 4 > start + len(raw) or (slots and offset - start < slots[-1][0] + 4):
                    raise ValueError("Invalid relocation range")
                slots.append((offset - start, *pending.pop(offset)))
        result[label] = raw, slots
    if pending:
        raise ValueError("Relocation outside object data")
    return result


def compare(raw, final, slots, resolved):
    if slots != [row[:4] for row in resolved]:
        raise ValueError("Unexpected WASM relocation records")
    expected = bytearray(raw)
    for offset, _, _, addend, target in resolved:
        expected[offset:offset + 4] = (target + addend).to_bytes(4, "little")
    if expected != final:
        raise ValueError("WASM data mismatch after relocation")


def verify_table(part):
    if part.take(5) != b"\x01\x00A\x01\x0b" or part.number() != 324:
        raise ValueError("Expected one WASM element segment starting at slot one")
    entries = [None] + [part.number() for _ in range(324)]
    part.finish()
    for slot, function in ((311, 1680), (312, 1679), (313, 1681), (314, 1682),
                           (320, 1131), (321, 1609), (324, 1577)):
        if entries[slot] != function:
            raise ValueError("Unexpected WASM function table entry")


def heap_base(part, end):
    address = ((end + 15) & ~15) + 64 * 1024 * 1024
    if (part.take(4) != b"\x01\x7f\x01A" or part.number(signed=True) != address
            or part.take(1) != b"\x0b"):
        raise ValueError("Unexpected WASM initial stack pointer")
    part.finish()
    return address


def reviewed_slots(parts, addresses, image, strings):
    verify_table(parts[b"\x09"][1])
    heap = heap_base(parts[b"\x06"][1], addresses["atexit.o", ".bss.finished_atexit"] + 1)
    result = {
        ("sbrk.o", ".data.sbrk_val"): [(0, 5, 8, 0, heap)],
        ("uselocale.o", ".data.__tls_locale"): [(0, 5, 2, 32, addresses["libc.o", ".bss.__libc"])],
        ("vsnprintf.o", ".rodata..L__const.__small_vsnprintf.f"): [(36, 2, 2, 0, 324)],
    }
    for stream, file_symbol, buffer_symbol, functions in (
        ("stdin", 1, 0, ((12, 2, 314), (32, 3, 313), (40, 4, 311))),
        ("stdout", 3, 2, ((12, 0, 320), (36, 4, 312), (40, 1, 321))),
        ("stderr", 1, 0, ((12, 2, 314), (36, 3, 312), (40, 4, 311))),
    ):
        member = stream + ".o"
        file = ".data.__" + stream + "_FILE"
        pointer = [(0, 5, file_symbol, 0, addresses[member, file])]
        result[member, ".rodata." + stream] = pointer
        if stream != "stdin":
            result[member, ".data.__" + stream + "_used"] = pointer
        slots = [(offset, 2, symbol, 0, index) for offset, symbol, index in functions]
        slots.append((44, 5, buffer_symbol, 8, addresses[member, ".bss.buf"]))
        result[member, file] = slots

    macros = []
    for i, target in enumerate((0x1C348, 0x1C33D, 0x11D3C, 0x11D9D, 0x1C34A, 0x11D3A,
                                0x7209, 0x71FB, 0x723C, 0x722F, 0x7223, 0x7216)):
        value, slots = strings[".rodata..L.str" + (f".{i}" if i else "")]
        if slots or not value.endswith(b"\0") or image[target:target + len(value)] != value:
            raise ValueError("Unexpected WASM regular expression string")
        macros.append((4 + i * 8, 5, 58 + i, 0, target))
    result["regcomp.o", ".rodata.tre_macros"] = macros
    return result


def verify_data(wasm, link_map, archives):
    image = initial_image(wasm)
    rows = []
    for line in link_map.splitlines():
        if PREFIX in line and b"):(." in line:
            match = ROW.fullmatch(line)
            if not match:
                raise ValueError("Malformed WASM runtime data map row")
            rows.append(match.groups())
    evidence = b"".join(b" ".join(row[:3]) + b"\n" for row in rows)
    if len(rows) != 74 or hashlib.sha256(evidence).hexdigest() != MAP_SHA256:
        raise ValueError("Unexpected WASM runtime data map")
    addresses = {(member.decode(), name.decode()): int(address, 16)
                 for address, _, _, _, member, name in rows}
    if len(addresses) != len(rows):
        raise ValueError("Ambiguous WASM data map keys")
    targets = reviewed_slots(sections(wasm), addresses, image, object_data(archives["libc.a"]["regcomp.o"]))
    checked = zeros = memory = table = 0
    for address, size, _, archive, member, name in rows:
        start, length = int(address, 16), int(size, 16)
        obj = archives[archive.decode()][member.decode()]
        raw, slots = object_data(obj)[name.decode()]
        compare(raw, image[start:start + length], slots, targets.pop((member.decode(), name.decode()), []))
        if name.startswith(b".bss."):
            if any(raw) or slots:
                raise ValueError("Expected zero-filled storage")
            zeros += length
        else:
            checked += length
            memory += sum(kind == 5 for _, kind, _, _ in slots)
            table += sum(kind == 2 for _, kind, _, _ in slots)
    if targets or (checked, zeros, memory, table) != (26722, 4203, 22, 10):
        raise ValueError("Unexpected WASM data comparison coverage")
    print("Verified 26722 initialized bytes and 4203 zero-fill bytes across 74 WASM ranges, including 22 addresses and 10 table indices")
