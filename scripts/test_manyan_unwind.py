import unittest
from unittest.mock import MagicMock

from manyan_unwind import arm_word, check_anchors, check_frame_bytes, frame_entries, plt_slot, resolve, x64_fixup


class UnwindTests(unittest.TestCase):
    def test_x64_jump_table_entries_use_the_field_address_and_signed_addend(self):
        data = bytearray(8)
        x64_fixup(data, 4, 2, 0x3004, 0x2004)
        self.assertEqual(data, bytes.fromhex("00000000 00f0ffff"))

    def test_zero_target_and_relaxed_high_register(self):
        code = bytearray.fromhex("e8 00000000 4c8b0d 00000000")
        x64_fixup(code, 1, 4, 0x1001, -4)
        x64_fixup(code, 8, 42, 0x1008, 0x557550)
        self.assertEqual(code, bytes.fromhex("e8 fbefffff 49c7c1 50755500"))

    def test_rejects_unsupported_x64_relocations_and_dirty_fields(self):
        for data, pos, kind in [("90 00000000", 1, 4), ("e8 00000001", 1, 4),
                                ("488b05 00000000", 3, 42), ("00000000", 0, 7)]:
            with self.assertRaises(ValueError):
                x64_fixup(bytearray.fromhex(data), pos, kind, 0x1000, 0)

    def test_relaxation_rejects_a_store_at_a_valid_address(self):
        with self.assertRaisesRegex(ValueError, "relaxed load"):
            x64_fixup(bytearray.fromhex("488905 00000000"), 3, 42, 0x1000, 0x557550)

    def test_arm_page_and_scaled_loads(self):
        self.assertEqual(arm_word(0x90000010, 311, 0x5004, 0x4ff8), 0xf0fffff0)
        self.assertEqual(arm_word(0xf9400211, 312, 0x5008, 0x4ff8), 0xf947fe11)
        self.assertEqual(arm_word(0x3dc00020, 299, 0x5008, 0x4ff0), 0x3dc3fc20)
        self.assertEqual(arm_word(0x94000000, 283, 0x4004, 0x4000), 0x97ffffff)

    def test_rejects_bad_opcodes_alignment_and_range(self):
        for word, kind, addr in [(0x14000000, 283, 0), (0x94000000, 283, 2),
                                 (0x94000000, 283, 1 << 27), (0xf9400000, 312, 7),
                                 (0x91000400, 277, 0), (0x90000000, 275, 1 << 32),
                                 (0x3dc00000, 299, 8), (0, 0, 0)]:
            with self.assertRaises(ValueError):
                arm_word(word, kind, 0, addr)

    def test_plt_uses_a_single_slot(self):
        self.assertEqual(plt_slot(False, 0x4000, bytes.fromhex("f30f1efaff25 f6ffffff 660f1f440000")), 0x4000)
        self.assertEqual(plt_slot(True, 0x4000, bytes.fromhex("10000090 110640f9 10220091 20021fd6")), 0x4008)
        with self.assertRaises(ValueError):
            plt_slot(True, 0x4000, bytes.fromhex("10000090 110640f9 10020091 20021fd6"))

    def test_only_the_two_missing_weak_condition_functions_are_special(self):
        symbols = MagicMock()
        symbols.get_symbol_by_name.return_value = None
        ref = {"st_info": {"bind": "STB_WEAK"}, "st_shndx": "SHN_UNDEF"}
        symbol = MagicMock()
        symbol.name = "pthread_cond_wait"
        symbol.__getitem__.side_effect = ref.__getitem__
        self.assertIsNone(resolve(None, {}, symbol, 283, 0, symbols, {}, 0))
        self.assertEqual(resolve(None, {}, symbol, 4, -4, symbols, {}, 0), -4)
        ref["st_info"]["bind"] = "STB_GLOBAL"
        with self.assertRaises(ValueError):
            resolve(None, {}, symbol, 283, 0, symbols, {}, 0)
        ref["st_info"]["bind"] = "STB_WEAK"
        symbols.get_symbol_by_name.return_value = [object()]
        with self.assertRaises(ValueError):
            resolve(None, {}, symbol, 283, 0, symbols, {}, 0)

    def test_section_needs_one_unambiguous_anchor_and_all_offsets_must_match(self):
        obj, symbols = MagicMock(), MagicMock()

        def definition(pos):
            return {"st_info": {"type": "STT_FUNC"}, "st_size": 16, "st_value": pos, "st_shndx": 2}

        ref = MagicMock()
        ref.name = "example"
        ref.__getitem__.side_effect = definition(32).__getitem__
        obj.get_section_by_name.return_value.iter_symbols.return_value = [ref]
        symbols.get_symbol_by_name.return_value = [definition(160)]
        check_anchors(obj, 2, symbols, 128, "STT_FUNC")
        for addresses in [[], [161], [160, 320], [160, 160]]:
            symbols.get_symbol_by_name.return_value = [definition(a) for a in addresses]
            with self.assertRaises(ValueError):
                check_anchors(obj, 2, symbols, 128, "STT_FUNC")

    def test_frame_padding_is_specific_to_four_addresses(self):
        body = bytes.fromhex("4400000040a0")
        self.assertIsNone(check_frame_bytes(0x625010, body, body + bytes(4)))
        for pc in [0x405785, 0x627630, 0x6281e4]:
            self.assertIsNone(check_frame_bytes(pc, body + bytes(4), body))
        for pc, original, linked in [(0, body, body + bytes(4)), (0x405785, body, body),
                                     (0x625010, body, body + bytes(3) + b"x"),
                                     (0x405785, body + bytes(4), body[::-1])]:
            with self.assertRaises(ValueError):
                check_frame_bytes(pc, original, linked)

    def test_frame_lengths_and_terminator(self):
        entry = bytes.fromhex("04000000 00000000")
        self.assertEqual(list(frame_entries(entry * 2 + bytes(4))), [(0, entry), (8, entry)])
        for data in (entry[:-1], entry + bytes(4) + entry, bytes.fromhex("03000000 000000")):
            with self.assertRaises(ValueError):
                list(frame_entries(data))
