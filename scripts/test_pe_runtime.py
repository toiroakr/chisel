import hashlib
import struct
import unittest

import pe_runtime


class UnwindTests(unittest.TestCase):
    def unwind_image(self, arch, records):
        data = bytearray(1536)
        data[:2] = b"MZ"
        struct.pack_into("<I", data, 60, 64)
        machine = 0x8664 if arch == "x64" else 0xaa64
        struct.pack_into("<4sHH12xH", data, 64, b"PE\0\0", machine, 2, 240)
        struct.pack_into("<H22xQ", data, 88, 0x20b, 0x140000000)
        struct.pack_into("<I", data, 196, 16)
        struct.pack_into("<II", data, 224, 8192, len(records) * 4)
        struct.pack_into("<8sIIII12xI", data, 328, b".text", 768, 4096, 512, 512, 0x60000020)
        struct.pack_into("<8sIIII12xI", data, 368, b".pdata", 512, 8192, 512, 1024, 0x40000040)
        struct.pack_into("<" + "I"*len(records), data, 1024, *records)
        struct.pack_into("<I", data, 1280, 5)
        return data

    def test_unwind_intervals_match_exact_starts_and_hash_aliases_once(self):
        image = self.unwind_image("x64", [4096, 4112, 8448, 4112, 4116, 8448])
        rows = [["crt2.obj", name, 1, ".text", n, 4096+n, 512+n]
                for name, n in [("a", 0), ("b", 0), ("inside", 4), ("other", 20)]]
        summary, ranges = pe_runtime.runtime_ranges(image, "x64", rows)
        self.assertEqual(ranges, [[4096, 4112, 512, hashlib.sha256(bytes(16)).hexdigest(),
                                   [["crt2.obj", "a"], ["crt2.obj", "b"]]]])
        self.assertEqual((summary["textStarts"], summary["matchedStarts"], summary["bytes"]), (3, 1, 16))
        self.assertEqual(summary["sha256"], pe_runtime.canonical_sha256(ranges))
        image[527] = 1
        self.assertNotEqual(summary, pe_runtime.runtime_ranges(image, "x64", rows)[0])

    def test_arm64_lengths_use_words_in_both_encodings(self):
        image = self.unwind_image("arm64", [4096, 13, 4108, 8448])
        self.assertEqual(pe_runtime.unwind_ends(image, "arm64"), {4096: 4108, 4108: 4128})

    def test_reject_bad_unwind_tables_and_non_file_backed_text(self):
        for arch, records in [
            ("arm64", [4096, 3]), ("arm64", [4096, 2]), ("arm64", [4096, 1]),
            ("arm64", [4097, 5]), ("arm64", [4096, 8704]), ("arm64", [4096, 0]),
            ("x64", [4096, 4100]), ("x64", [4096, 4096, 8448]), ("x64", [4096, 4609, 8448]),
            ("x64", [4096, 4112, 8448, 4111, 4113, 8448]), ("x64", [8192, 8200, 8448]),
        ]:
            with self.subTest(records=records), self.assertRaises(RuntimeError):
                pe_runtime.unwind_ends(self.unwind_image(arch, records), arch)
        for offset, value in [(196, 3), (224, 8700), (228, 0), (364, 0), (1280, 1 << 18)]:
            image = self.unwind_image("arm64", [4096, 8448])
            struct.pack_into("<I", image, offset, value)
            with self.subTest(offset=offset), self.assertRaises(RuntimeError):
                pe_runtime.unwind_ends(image, "arm64")


if __name__ == "__main__":
    unittest.main()
