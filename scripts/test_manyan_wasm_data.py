import unittest

import manyan_wasm_data as audit


def blob(data):
    return bytes([len(data)]) + data


def section(code, data):
    return bytes([code]) + blob(data)


def custom(name, data):
    return section(0, blob(name) + data)


def module(*segments):
    data = bytes([len(segments)])
    for address, payload in segments:
        data += b"\0A" + bytes([address, 11]) + blob(payload)
    return b"\0asm\1\0\0\0" + section(11, data)


def fixture(offset=8, kind=5):
    name = blob(b".rodata.x") + b"\0\0"
    info = custom(b"linking", b"\2" + section(5, b"\1" + name))
    relocs = custom(b"reloc.DATA", bytes([0, 1, kind, offset, 0, 0]))
    return module((0, b"AB0000C")) + info + relocs


class RuntimeDataTests(unittest.TestCase):
    def test_initial_image_includes_gaps_and_honors_segment_order(self):
        self.assertEqual(audit.initial_image(module((2, b"abc"), (3, b"x")))[:6], b"\0\0axc\0")

    def test_malformed_or_unsupported_data(self):
        simple = module((0, b"x"))
        for value in (simple[:-1], simple + simple[8:], simple[:8],
                      simple.replace(b"\0A", b"\1A"), simple.replace(b"\0A\0", b"\0A\x7f"),
                      simple[:9] + b"\x80" * 5 + b"\x00"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                audit.initial_image(value)

    def test_changes_inside_one_relocation_only(self):
        raw, slots = audit.object_data(fixture())[".rodata.x"]
        self.assertEqual(slots, [(2, 5)])
        audit.compare(raw, b"ABxyz!C", slots)
        for changed in (b"AXxyz!C", b"ABxyz!X", b"ABxyz!"):
            with self.assertRaises(ValueError):
                audit.compare(raw, changed, slots)

    def test_relocation_must_fit_a_single_segment(self):
        for obj in (fixture(5), fixture(10), fixture(kind=6)):
            with self.assertRaises(ValueError):
                audit.object_data(obj)

    def test_map_cannot_relocate_drop_or_duplicate_data(self):
        line = b"  10  cc  7  " + audit.PREFIX + b"libc.a(t.o):(.rodata.x)\n"
        for bad in (b"", line, line * 74, line * 73 + line.replace(b"10", b"11"),
                    line.replace(b"10", b"??")):
            with self.assertRaises(ValueError):
                audit.verify_data(module((16, b"AB0000C")), bad, {"libc.a": {"t.o": fixture()}})
