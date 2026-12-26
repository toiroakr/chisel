import unittest

from manyan_lse import FLAG, HELPERS, link_helper, link_init, verify_inventory


class AtomicTests(unittest.TestCase):
    def test_matches_the_complete_operation_width_and_memory_order(self):
        self.assertEqual(len(HELPERS), 20)
        self.assertEqual(HELPERS["cas_8_4.o"], "__aarch64_cas8_acq_rel")
        self.assertEqual(HELPERS["ldclr_4_2.o"], "__aarch64_ldclr4_acq")
        self.assertEqual(HELPERS["swp_4_3.o"], "__aarch64_swp4_rel")
        self.assertEqual(HELPERS["ldadd_8_1.o"], "__aarch64_ldadd8_relax")
        names = list(HELPERS.values())
        members = [*HELPERS, "lse-init.o"]
        verify_inventory(members, names)
        for wrong in (members[1:], members[:-1], members + members[:1]):
            with self.assertRaises(ValueError):
                verify_inventory(wrong, names)
        for wrong in (names[1:], names + names[:1], names + ["__aarch64_ldset8_rel"]):
            with self.assertRaises(ValueError):
                verify_inventory(members, wrong)

    def test_reconstructs_the_linked_compare_and_swap(self):
        code = bytes.fromhex("5f2403d5100000901002403970000034417ca088c0035fd6f003002a"
                             "407c5f881f00106b61000054417c118891ffff35c0035fd6")
        relocs = [(4, 275, FLAG, 0), (8, 278, FLAG, 0)]
        expected = code[:4] + bytes.fromhex("b00900b010024e39") + code[12:]
        self.assertEqual(link_helper(code, relocs, 0x6200c0, 0x755380), expected)
        for invalid in ([], relocs[1:], relocs + relocs[:1], [(4, 275, FLAG, 1), relocs[1]],
                        [relocs[0], (8, 278, "other", 0)], [relocs[0], (8, 277, FLAG, 0)]):
            with self.assertRaises(ValueError):
                link_helper(code, invalid, 0x6200c0, 0x755380)
        for offset in (4, 8):
            altered = bytearray(code)
            altered[offset] ^= 1
            with self.assertRaises(ValueError):
                link_helper(altered, relocs, 0x6200c0, 0x755380)

    def test_constructor_reads_auxv_and_sets_the_same_flag(self):
        code = bytes.fromhex("3f2303d5fd7bbfa9000280d2fd030091000000940020085301000090"
                             "fd7bc1a8bf2303d520000039c0035fd6")
        expected = bytes.fromhex("3f2303d5fd7bbfa9000280d2fd03009114f1069400200853811a00f0"
                                 "fd7bc1a8bf2303d520000e39c0035fd6")
        rows = [(16, 283, "__getauxval", 0), (24, 275, ".bss", 0), (36, 278, ".bss", 0)]
        self.assertEqual(link_init(code, rows, 0x402ce0, 0x755380, 0x5bf140), expected)
        for wrong in (rows[1:], rows + rows[:1], [(16, 283, "other", 0), *rows[1:]],
                      [*rows[:2], (36, 278, ".bss", 1)]):
            with self.assertRaises(ValueError):
                link_init(code, wrong, 0x402ce0, 0x755380, 0x5bf140)
