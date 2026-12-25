import struct
import unittest
from unittest.mock import MagicMock

from elftools.elf.relocation import RelocationSection

from manyan_calls import branches, branch_summary, relocate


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
