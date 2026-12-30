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

    def test_relocation_requires_the_reviewed_record_and_final_word(self):
        raw, slots = audit.object_data(fixture())[".rodata.x"]
        self.assertEqual(slots, [(2, 5, 0, 0)])
        resolved = [(2, 5, 0, 0, 0x217A7978)]
        audit.compare(raw, b"ABxyz!C", slots, resolved)
        for changed in (b"AXxyz!C", b"ABxyz!X", b"ABxyz!", b"AB0000C", b"ABxyZ!C"):
            with self.assertRaises(ValueError):
                audit.compare(raw, changed, slots, resolved)
        for record in ([], [(2, 2, 0, 0)], [(2, 5, 1, 0)], [(2, 5, 0, 1)], [(1, 5, 0, 0)]):
            with self.assertRaises(ValueError):
                audit.compare(raw, b"ABxyz!C", record, resolved)

    def test_relocation_addend_contributes_to_address(self):
        slots = [(0, 5, 2, 32)]
        targets = [(0, 5, 2, 32, 0x88438)]
        audit.compare(bytes(4), bytes.fromhex("58840800"), slots, targets)
        with self.assertRaises(ValueError):
            audit.compare(bytes(4), bytes.fromhex("38840800"), slots, targets)

    def test_heap_base_follows_aligned_data_and_stack(self):
        global_section = bytes.fromhex("017f0141c0a9a2200b")
        self.assertEqual(audit.heap_base(audit.Reader(global_section), 0x894BD), 0x40894C0)
        for part in (global_section[:-1], global_section + b"x", global_section.replace(b"\xc0", b"\xc1")):
            with self.assertRaises(ValueError):
                audit.heap_base(audit.Reader(part), 0x894BD)
        with self.assertRaises(ValueError):
            audit.heap_base(audit.Reader(global_section), 0x894C1)

    def test_table_checks_final_function_indices_and_slot_base(self):
        data = bytearray.fromhex("010041010bdd02") + bytes(334)
        data.extend(bytes.fromhex("870f 860f 880f 8a0f 0000000000 f909 bf0e 0000 a30e 00"))
        audit.verify_table(audit.Reader(data))
        for offset in (3, 5, 341, -3):
            changed = data.copy()
            changed[offset] ^= 1
            with self.assertRaises(ValueError):
                audit.verify_table(audit.Reader(changed))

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
