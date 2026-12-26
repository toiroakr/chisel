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
        result[offset] = kind
        part.number()
        if kind == 5:
            part.number(signed=True)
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
                slots.append((offset - start, pending.pop(offset)))
        result[label] = raw, slots
    if pending:
        raise ValueError("Relocation outside object data")
    return result


def compare(raw, final, slots):
    expected = bytearray(raw)
    for offset, _ in slots:
        expected[offset:offset + 4] = final[offset:offset + 4]
    if len(raw) != len(final) or expected != final:
        raise ValueError("WASM data mismatch outside relocation slots")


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
    checked = zeros = memory = table = 0
    for address, size, _, archive, member, name in rows:
        start, length = int(address, 16), int(size, 16)
        obj = archives[archive.decode()][member.decode()]
        raw, slots = object_data(obj)[name.decode()]
        compare(raw, image[start:start + length], slots)
        if name.startswith(b".bss."):
            if any(raw) or slots:
                raise ValueError("Expected zero-filled storage")
            zeros += length
        else:
            checked += length - 4 * len(slots)
            memory += sum(kind == 5 for _, kind in slots)
            table += sum(kind == 2 for _, kind in slots)
    if (checked, zeros, memory, table) != (26594, 4203, 22, 10):
        raise ValueError("Unexpected WASM data comparison coverage")
    print("Verified 26594 initialized bytes and 4203 zero-fill bytes across 74 WASM ranges, excluding 32 relocation words")
