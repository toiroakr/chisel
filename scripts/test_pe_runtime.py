import struct
import unittest

import pe_runtime


class ArchiveTests(unittest.TestCase):
    def test_members_need_a_complete_archive_with_known_object_names(self):
        def entry(name, data):
            header = name.ljust(16) + bytes(32) + str(len(data)).encode().ljust(10) + b"`\n"
            return header + data + b"\n" * (len(data) % 2)

        names = b"/cache/a.obj\0/cache/b.obj\0"
        head = b"!<arch>\n" + entry(b"/", b"") * 2 + entry(b"//", names)
        a, b = entry(b"/0", b"odd"), entry(b"/13", b"even")
        self.assertEqual(list(pe_runtime.archive_members(head + a + b)), [("a.obj", b"odd"), ("b.obj", b"even")])
        self.assertEqual([name for name, _ in pe_runtime.archive_members(head + a + b, full_paths=True)],
                         ["/cache/a.obj", "/cache/b.obj"])
        for bad in (b"", (head + a + b)[:-3], head + a, head + a + b + entry(b"/5", b""),
                    (head + a + b).replace(b"b.obj", b"b.lib"), (head + a + b).replace(b"odd\n", b"odd!"),
                    b"!<arch>\n" + entry(b"//", names) + a + b):
            with self.subTest(bad=bad[-20:]), self.assertRaises(ValueError):
                list(pe_runtime.archive_members(bad))


class CodeTests(unittest.TestCase):
    def test_direct_code_limits_exclusions_to_disjoint_target_relocations(self):
        raw = b"abcd....efgh"
        linked = b"abcd1234efgh"
        pe_runtime.compare_direct_code("x64", raw, linked, [[4, 4]])
        for arch, fields in (("x64", [[4, 7]]), ("arm64", [[4, 14]]), ("arm64", [[3, 4]]),
                             ("x64", [[4, 4], [7, 4]]), ("x64", [[4, 4], [9, 4]]), ("x64", [])):
            with self.assertRaises(ValueError):
                pe_runtime.compare_direct_code(arch, raw, linked, fields)
        for bad in (b"X" + linked[1:], linked[:-1] + b"X", linked[:-1]):
            with self.assertRaises(ValueError):
                pe_runtime.compare_direct_code("x64", raw, bad, [[4, 4]])

    def test_arm64_direct_code_compares_every_bit_outside_its_relocation_field(self):
        examples = {
            3: (0x03ffffff, (0x14000000, 0x94000000)),
            4: (0x60ffffe0, (0x90000005, 0x9000001e)),
            6: (0x003ffc00, (0x910000a6, 0x110000a6, 0x310000a6)),
            7: (0x003ffc00, (0xf94000a6, 0x394000a6, 0x3d8000a6, 0x3dc000a6)),
        }
        for kind, (immediate, instructions) in examples.items():
            fields = [[0, kind]]
            for word in instructions:
                raw = struct.pack("<I", word)
                for bit in range(32):
                    linked = struct.pack("<I", word ^ (1 << bit))
                    with self.subTest(kind=kind, word=hex(word), bit=bit):
                        if (1 << bit) & immediate:
                            pe_runtime.compare_direct_code("arm64", raw, linked, fields)
                        else:
                            with self.assertRaisesRegex(ValueError, "opcode or register"):
                                pe_runtime.compare_direct_code("arm64", raw, linked, fields)
            with self.assertRaisesRegex(ValueError, "opcode or register"):
                pe_runtime.compare_direct_code("arm64", b"\0" * 4, b"\0" * 4, fields)

    def test_startup_code_requires_every_relocated_immediate_to_match_its_target(self):
        for arch, kind, raw, linked, source, target, addend, mask in (
            ("x64", 4, 0xfffffffc, 0xffffffd8, 0x1020, 0x1000, -4, 0xffffffff),
            ("arm64", 3, 0x94000000, 0x97ffffff, 0x1004, 0x1000, 0, 0x03ffffff),
            ("arm64", 4, 0x90000000, 0xd0ffffe0, 0x3000, 0x1010, 0, 0x60ffffe0),
            ("arm64", 6, 0x91000800, 0x91006800, 0x1000, 0x2018, 2, 0x003ffc00),
            ("arm64", 7, 0xf9400000, 0xf9401000, 0x1000, 0x2020, 0, 0x003ffc00),
        ):
            with self.subTest(arch=arch, kind=kind):
                raw = raw.to_bytes(4, "little")
                self.assertEqual(pe_runtime.crt_code_addend(arch, kind, raw, linked.to_bytes(4, "little"), source, target),
                                 addend)
                for bit in range(32):
                    if mask & (1 << bit):
                        changed = (linked ^ (1 << bit)).to_bytes(4, "little")
                        with self.assertRaisesRegex(ValueError, "relocation destination"):
                            pe_runtime.crt_code_addend(arch, kind, raw, changed, source, target)


if __name__ == "__main__":
    unittest.main()
