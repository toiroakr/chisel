import hashlib
import struct
import unittest
from unittest import mock

import windows_guid_exclusion as guid


class GuidExclusionTests(unittest.TestCase):
    def test_zero_raw_size_requires_empty_section_definition(self):
        # Two sections: one 16-byte GUID and an empty BSS.
        header_size = 20 + 2 * 40
        symptr = header_size + 16
        header = struct.pack("<HHIIIHH", 0x8664, 2, 0, symptr, 4, 0, 0)
        def section(name, size, ptr, flags):
            return struct.pack("<8sIIIIIIHHI", name, 0, 0, size, ptr, 0, 0, 0, 0, flags)
        def symbol(name, number, length):
            return (struct.pack("<8sIhHBB", name, 0, number, 0, 3, 1)
                    + struct.pack("<I", length) + bytes(14))
        value = bytes(range(1, 17))
        def obj(bss_length):
            return (header + section(b".rdata$g", 16, header_size, 0x40)
                    + section(b".bss", 0, 0, 0x80) + value
                    + symbol(b".rdata$g", 1, 16) + symbol(b".bss", 2, bss_length)
                    + struct.pack("<I", 4))
        self.assertEqual(guid.coff_constants(obj(0), 0x8664), {value})
        with self.assertRaisesRegex(RuntimeError, "uninitialized"):
            guid.coff_constants(obj(8), 0x8664)

    def test_only_manyan_accepts_the_reviewed_discardable_codeview_record(self):
        def obj(flags=0x42300040, name=b".debug$S", relocations=0, constant_flags=0x40301040):
            def section(label, size, ptr, attributes, count=0):
                return struct.pack("<8sIIIIIIHHI", label, 0, 0, size, ptr, 0, 0, count, 0, attributes)

            def symbol(label, number, length):
                return struct.pack("<8sIhHBBI14x", label, 0, number, 0, 3, 1, length)

            return (struct.pack("<HHIIIHH", 0x8664, 2, 0, 188, 4, 0, 0)
                    + section(b".rdata$g", 16, 100, constant_flags)
                    + section(name, 72, 116, flags, relocations) + value + debug
                    + symbol(b".rdata$g", 1, 16) + symbol(name, 2, 72) + struct.pack("<I", 4))

        value = bytes(range(16))
        debug = bytes(range(72))
        pin = hashlib.sha256(debug).hexdigest()
        self.assertEqual(guid.coff_constants(obj(), 0x8664, manyan_debug=pin), {value})
        with self.assertRaises(RuntimeError):
            guid.coff_constants(obj(), 0x8664)
        with self.assertRaises(RuntimeError):
            guid.coff_constants(obj(), 0x8664, manyan_debug="0"*64)
        for change in ({"flags": 0x40300040}, {"flags": 0x62300040}, {"relocations": 1},
                       {"constant_flags": 0x60301040}, {"name": b".debug$T"}):
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                guid.coff_constants(obj(**change), 0x8664, manyan_debug=pin)

    def test_no_match(self):
        guid.verify_excluded(b"\0" * 128, {bytes(range(1, 17)), bytes(range(1, 21))})

    def test_property_format_id_is_checked_without_its_numeric_id(self):
        fmtid = bytes(range(1, 17))
        keys = {fmtid + struct.pack("<I", n) for n in (2, 3)}
        for tail in (b"", struct.pack("<I", 99)):
            with self.subTest(tail=tail), self.assertRaisesRegex(RuntimeError, "offset 3"):
                guid.verify_excluded(b"abc" + fmtid + tail, keys)

    def test_null_format_id_does_not_hide_the_complete_property_key(self):
        key = bytes(16) + struct.pack("<I", 3)
        guid.verify_excluded(bytes(48), {key})
        with self.assertRaisesRegex(RuntimeError, "offset 1"):
            guid.verify_excluded(b"X" + key, {key})

    def test_format_ids_are_distinct_sorted_and_bound_to_the_reviewed_set(self):
        a, b = b"a" * 16, b"b" * 16
        keys = {a, b + b"1234", a + b"5678", a + b"4321"}
        with mock.patch.object(guid, "FORMAT_IDS_SHA256", hashlib.sha256(a + b).hexdigest()):
            self.assertEqual(guid.verify_reviewed_exclusions(b"", keys), 2)
            with self.assertRaisesRegex(RuntimeError, "format IDs"):
                guid.verify_reviewed_exclusions(b"", keys - {b + b"1234"})
            with self.assertRaisesRegex(RuntimeError, "offset 0"):
                guid.verify_reviewed_exclusions(b, keys)

    def test_unaligned_match_fails(self):
        for constant in (bytes(range(1, 17)), bytes(range(1, 21))):
            with self.subTest(size=len(constant)), self.assertRaisesRegex(RuntimeError, "offset 3"):
                guid.verify_excluded(b"abc" + constant + b"def", {constant})


if __name__ == "__main__":
    unittest.main()
