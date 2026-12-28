import struct
import unittest
from unittest.mock import MagicMock, patch

from elftools.elf.relocation import RelocationSection

from manyan_calls import (branches, branch_summary, check_system_code, relax_tls, relocate,
                          system_relocations, thread_offsets)


class SystemCodeTests(unittest.TestCase):
    def test_executable_reference_requires_an_exact_section_mapping(self):
        obj = MagicMock()
        obj.__getitem__.return_value = "EM_X86_64"
        section = MagicMock(spec=RelocationSection)
        section.__getitem__.side_effect = {"sh_info": 1, "sh_link": 2}.__getitem__
        section.is_RELA.return_value = True
        section.iter_relocations.return_value = [{"r_info_type": 2, "r_info_sym": 4, "r_addend": -4, "r_offset": 1}]
        obj.iter_sections.return_value = [section]
        table, cold = MagicMock(), MagicMock()
        table.name, cold.name = ".symtab", ".text.unlikely"
        cold.__getitem__.side_effect = {"sh_flags": 6, "sh_size": 8}.__getitem__
        obj.get_section.side_effect = {2: table, 3: cold}.__getitem__
        ref = table.get_symbol.return_value
        ref.name = ""
        ref.__getitem__.side_effect = {"st_shndx": 3, "st_value": 0, "st_info": {"type": "STT_SECTION"}}.__getitem__
        self.assertEqual(list(system_relocations(obj, 1, {}, {}, {cold.name: (0x800, 8)})),
                         [(1, 2, -4, 0x800, "")])
        for layout in ({}, {cold.name: (0x800, 9)}):
            with self.assertRaisesRegex(ValueError, "Unknown Linux system code reference"):
                list(system_relocations(obj, 1, {}, {}, layout))

    def test_cross_section_branches_use_the_cold_section_address(self):
        for opcode in (b"\xe9", b"\x0f\x84"):
            original = opcode + bytes(4)
            linked = opcode + struct.pack("<i", 0x800 - 0x1000 - len(original))
            relocs = [(len(opcode), 2, -4, 0x800, "")]
            check_system_code("EM_X86_64", original, linked, 0x1000, relocs)
            with self.assertRaises(ValueError):
                check_system_code("EM_X86_64", original, linked, 0x1001, relocs)

    def test_arm_local_code_pointer_uses_the_mapped_text(self):
        original = struct.pack("<II", 0x90000002, 0x91000042)
        linked = struct.pack("<II", 0x90000002, 0x91000042 | (932 << 10))
        relocs = [(0, 275, 932, 0x1000, ""), (4, 277, 932, 0x1000, "")]
        check_system_code("EM_AARCH64", original, linked, 0x1000, relocs)
        with self.assertRaises(ValueError):
            check_system_code("EM_AARCH64", original, original, 0x1000, relocs)

    def test_x64_branch_beside_pc_relative_data(self):
        original = bytes.fromhex("e800000000488d0500000000")
        linked = bytes.fromhex("e8fb000000488d05aabbccdd")
        relocs = [(8, 2, -4, None, "data"), (1, 4, -4, 0x1100, "callee")]
        check_system_code("EM_X86_64", original, linked, 0x1000, relocs)
        for index in (0, 1, 7):
            changed = bytearray(linked)
            changed[index] ^= 1
            with self.assertRaises(ValueError):
                check_system_code("EM_X86_64", original, changed, 0x1000, relocs)

    def test_arm_address_immediates_preserve_opcodes_and_registers(self):
        for kind, word, mask in ((275, 0x90000002, 0x60ffffe0), (311, 0x90000002, 0x60ffffe0),
                                 (277, 0x91000042, 0x3ffc00), (286, 0xf9000040, 0x3ffc00),
                                 (312, 0xf9400001, 0x3ffc00)):
            original = struct.pack("<II", word, 0x94000000)
            relocs = [(0, kind, 0, None, "data"), (4, 283, 0, 0x1100, "callee")]
            linked = struct.pack("<II", word | mask, 0x9400003f)
            check_system_code("EM_AARCH64", original, linked, 0x1000, relocs)
            for bit in (0, 31, 32):
                altered = (int.from_bytes(linked, "little") ^ (1 << bit)).to_bytes(8, "little")
                with self.assertRaises(ValueError):
                    check_system_code("EM_AARCH64", original, altered, 0x1000, relocs)

    def test_tls_relaxation_is_checked_alongside_other_relocations(self):
        original = bytes.fromhex("488b1500000000488d0500000000")
        linked = bytes.fromhex("48c7c2b0ffffff488d0512345678")
        relocs = [(3, 22, -4, -80, "tls"), (10, 2, -4, None, "data")]
        check_system_code("EM_X86_64", original, linked, 0x1000, relocs)
        with self.assertRaises(ValueError):
            check_system_code("EM_X86_64", original, linked, 0x1000, [(3, 22, -4, -72, "tls"), relocs[1]])

    def test_invalid_fields_cannot_hide_linked_bytes(self):
        for machine, sites in (("EM_X86_64", [(0, 2), (3, 2)]), ("EM_X86_64", [(0, 4)]),
                               ("EM_X86_64", [(5, 2)]), ("EM_AARCH64", [(2, 311)]),
                               ("EM_AARCH64", [(0, 275), (0, 277)]), ("EM_AARCH64", [(0, 999)])):
            with self.assertRaises(ValueError):
                check_system_code(machine, bytes(8), bytes(8), 0, [(i, k, 0, None, "") for i, k in sites])

    def test_ambiguous_branch_and_tls_targets_are_rejected(self):
        obj = MagicMock()
        obj.__getitem__.return_value = "EM_X86_64"
        section = MagicMock(spec=RelocationSection)
        section.__getitem__.side_effect = {"sh_info": 1, "sh_link": 2}.__getitem__
        section.is_RELA.return_value = True
        table = obj.get_section.return_value
        table.name = ".symtab"
        ref = table.get_symbol.return_value
        ref.name = "symbol"
        ref.__getitem__.return_value = {"bind": "STB_GLOBAL", "type": "STT_TLS"}
        obj.iter_sections.return_value = [section]
        for kind in (4, 22):
            section.iter_relocations.return_value = [{"r_info_type": kind, "r_info_sym": 2}]
            with self.assertRaisesRegex(ValueError, "Ambiguous"):
                list(system_relocations(obj, 1, {"symbol": None}, {"symbol": [-4, -8]}, {}))


class CallTests(unittest.TestCase):
    def test_aliases_share_function_starts_and_branch_sites(self):
        rows = [{"address": 100, "name": name, "relocs": [[8, 4, "f", 200]]}
                for name in ("a", "alias")]
        rows.append({"address": 120, "name": "b", "relocs": [[8, 4, "f", 200]]})
        result = branch_summary(rows)
        self.assertEqual(result["symbolMatches"], 3)
        self.assertEqual(result["functionStarts"], 2)
        self.assertEqual(result["branchSites"], 2)
        rows[0]["relocs"][0][3] = 201
        self.assertNotEqual(result["recordsSha256"], branch_summary(rows)["recordsSha256"])

    def test_preceding_fields_must_end_before_the_function(self):
        obj = MagicMock()
        symbol = {"st_shndx": 1, "st_value": 16, "st_size": 32}
        section = MagicMock(spec=RelocationSection)
        section.__getitem__.side_effect = {"sh_info": 1, "sh_link": 2}.__getitem__
        section.is_RELA.return_value = True
        obj.get_section.return_value.name = ".symtab"
        obj.iter_sections.return_value = [section]
        ref = obj.get_section_by_name.return_value.get_symbol.return_value
        ref.name = "destination"
        ref.__getitem__.return_value = {"bind": "STB_GLOBAL"}
        for machine, kind in (("EM_X86_64", 4), ("EM_AARCH64", 282), ("EM_AARCH64", 283)):
            obj.__getitem__.return_value = machine
            current = {"r_offset": 20, "r_info_type": kind, "r_info_sym": 1, "r_addend": 0}
            for distance, previous, allowed in ((4, kind, True), (7, kind, True), (3, kind, False),
                                                (4, 1, False), (7, 1, False), (8, 1, True)):
                with self.subTest(machine=machine, distance=distance, previous=previous):
                    prior = dict(current, r_offset=16-distance, r_info_type=previous)
                    section.iter_relocations.return_value = [prior, current]
                    result = branches(obj, symbol, {"destination": [256]})
                    self.assertEqual(result, [(4, kind, 0, 256, "destination")] if allowed else None)

    def test_thread_offsets_require_the_pinned_segment_and_global_definitions(self):
        elf = MagicMock()
        segment = dict(p_type="PT_TLS", p_vaddr=0x4000, p_filesz=40, p_align=8, p_memsz=120)
        elf.iter_segments.return_value = [segment]
        section = dict(sh_addr=0x4028, sh_size=80, sh_flags=0x403, sh_type="SHT_NOBITS")
        elf.get_section.return_value = section
        sym = MagicMock()
        sym.name = "errno"
        fields = dict(st_shndx=1, st_value=40, st_size=4, st_info=dict(type="STT_TLS", bind="STB_GLOBAL"))
        sym.__getitem__.side_effect = fields.__getitem__
        table = elf.get_section_by_name.return_value
        table.iter_symbols.return_value = [sym]
        for machine, expected in [("EM_X86_64", -80), ("EM_AARCH64", 56)]:
            elf.__getitem__.return_value = machine
            self.assertEqual(thread_offsets(elf)["errno"], [expected])
        for item, key, bad in [(section, "sh_flags", 3), (section, "sh_addr", 0x4029),
                               (fields, "st_size", 0), (fields, "st_value", 117),
                               (segment, "p_align", 16), (segment, "p_memsz", 128)]:
            with self.subTest(key=key), patch.dict(item, {key: bad}), self.assertRaises(ValueError):
                thread_offsets(elf)
        elf.iter_segments.return_value = [segment, segment]
        with self.assertRaises(ValueError):
            thread_offsets(elf)

    def test_tls_references_do_not_fall_back_to_functions_or_ambiguous_definitions(self):
        obj = MagicMock()
        obj.__getitem__.return_value = "EM_X86_64"
        section = MagicMock(spec=RelocationSection)
        section.__getitem__.side_effect = {"sh_info": 1, "sh_link": 2}.__getitem__
        section.is_RELA.return_value = True
        section.iter_relocations.return_value = [dict(r_offset=3, r_info_type=22, r_info_sym=1, r_addend=-4)]
        obj.get_section.return_value.name = ".symtab"
        obj.iter_sections.return_value = [section]
        symbol = dict(st_shndx=1, st_value=0, st_size=7)
        ref = obj.get_section_by_name.return_value.get_symbol.return_value
        ref.name = "errno"
        ref.__getitem__.return_value = dict(bind="STB_GLOBAL", type="STT_TLS")
        self.assertEqual(branches(obj, symbol, {}, {"errno": [-80]}), [(3, 22, -4, -80, "errno")])
        for tls in [None, {}, {"errno": [None]}, {"errno": [-80, -80]}]:
            self.assertIsNone(branches(obj, symbol, {"errno": [32]}, tls))
        ref.__getitem__.return_value = dict(bind="STB_GLOBAL", type="STT_FUNC")
        self.assertIsNone(branches(obj, symbol, {}, {"errno": [-80]}))

    def test_x64_thread_offsets_keep_the_destination_and_adjacent_call(self):
        raw = bytes.fromhex("4c8b3500000000e800000000")
        load = (3, 22, -4, -80, "errno")
        call = (8, 4, -4, 512, "fail")
        self.assertEqual(relax_tls("EM_X86_64", raw, 256, [call, load]),
                         bytes.fromhex("49c7c6b0ffffffe8f4000000"))
        for bad in [(3, 22, 0, -80, "errno"), (3, 22, -4, 0, "errno"), (2, 22, -4, -80, "errno"),
                    (3, 23, -4, -80, "errno"), (3, 22, -4, -2**32, "errno")]:
            self.assertIsNone(relax_tls("EM_X86_64", raw, 256, [bad]))
        for i in range(7):
            changed = bytearray(raw)
            changed[i] ^= 1
            self.assertIsNone(relax_tls("EM_X86_64", changed, 256, [load]))
        self.assertIsNone(relax_tls("EM_X86_64", raw, 256, [load, load]))

    def test_arm64_requires_a_complete_pair_for_the_same_thread_variable(self):
        raw = bytes.fromhex("02000090420040f9")
        hi, lo = (0, 541, 0, 56, "errno"), (4, 542, 0, 56, "errno")
        self.assertEqual(relax_tls("EM_AARCH64", raw, 256, [hi, lo]), bytes.fromhex("0200a0d2020780f2"))
        for bad in [[hi], [lo], [hi, hi, lo], [hi, (4, 542, 0, 56, "alias")],
                    [hi, (4, 542, 0, 60, "errno")], [hi, (4, 542, 1, 56, "errno")],
                    [hi, (8, 542, 0, 56, "errno")], [(0, 541, 1, 56, "errno"), lo]]:
            self.assertIsNone(relax_tls("EM_AARCH64", raw, 256, bad))
        for i in range(8):
            changed = bytearray(raw)
            changed[i] ^= 1
            self.assertIsNone(relax_tls("EM_AARCH64", changed, 256, [hi, lo]))
        self.assertIsNone(relax_tls("EM_AARCH64", raw, 258, [hi, lo]))

    def test_x64_call_and_backward_tail_jump(self):
        code = bytes.fromhex("e800000000e900000000")
        self.assertEqual(relocate("EM_X86_64", code, 256, [(1, 4, -4, 300), (6, 4, -4, 200)]),
                         b"\xe8" + struct.pack("<i", 39) + b"\xe9" + struct.pack("<i", -66))

    def test_arm64_call_and_backward_tail_jump(self):
        code = struct.pack("<II", 0x94000000, 0x14000000)
        self.assertEqual(relocate("EM_AARCH64", code, 256, [(0, 283, 0, 300), (4, 282, 0, 200)]),
                         struct.pack("<II", 0x9400000b, 0x17fffff1))

    def test_no_partial_or_unsupported_rewrites(self):
        code = bytes.fromhex("e800000000e900000000")
        call = (1, 4, -4, 300)
        for changes in [[], [call, call], [call, (6, 2, -4, 200)], [(0, 4, -4, 300)],
                        [(1, 4, 0, 300)], [(1, 4, -4, 2**32)], [(7, 4, -4, 200)], [(-1, 4, -4, 300)]]:
            with self.subTest(changes=changes):
                self.assertIsNone(relocate("EM_X86_64", code, 256, changes))
        for changed in (b"\x90" + code[1:], b"\xe8\x01" + code[2:]):
            self.assertIsNone(relocate("EM_X86_64", changed, 256, [call]))

    def test_arm64_alignment_range_and_opcode(self):
        code = struct.pack("<II", 0x94000000, 0x14000000)
        for change in [(0, 282, 0, 300), (0, 283, 0, 302), (0, 283, 0, 256 + 2**27),
                       (0, 283, 4, 300), (1, 283, 0, 301), (4, 283, 0, 300)]:
            with self.subTest(change=change):
                self.assertIsNone(relocate("EM_AARCH64", code, 256, [change]))
