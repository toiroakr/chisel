import struct
import unittest

from manyan_calls import relocate


class CallTests(unittest.TestCase):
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
