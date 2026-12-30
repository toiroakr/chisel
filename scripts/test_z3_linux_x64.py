import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from elftools.elf.elffile import ELFFile

import z3_linux_x64 as audit


class SourceNotices(unittest.TestCase):
    def test_added_wrapper_requires_one_complete_hunk_and_the_included_source(self):
        marker = b"--- " + audit.WRAPPER.encode() + b".jj\told\n+++ " + audit.WRAPPER.encode() + b"\tnew\n"
        hunk = b"@@ -0,0 +1,23 @@\n" + b"+// text\n" * 22 + b'+#include "../../libsupc++/eh_call.cc"\n'
        patch = marker + hunk
        self.assertEqual(audit.wrapper(patch), b"// text\n" * 22 + b'#include "../../libsupc++/eh_call.cc"\n')
        for invalid in (patch + patch, patch.replace(b"+1,23", b"+1,22"), patch.replace(b"libsupc++", b"other"),
                        patch.replace(b"+//", b"-//"), patch + b"+extra\n", patch.replace(b".jj", b".other")):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                audit.wrapper(invalid)

    def test_keeps_full_licenses_and_stops_at_source_boundaries(self):
        self.assertEqual(audit.comment("COPYING.RUNTIME", b"license\n\n"), b"license\n\n")
        self.assertEqual(audit.comment("file.cc", b"// first\n\n// second\n\n#include <x>\n"), b"// first\n\n// second\n")
        self.assertEqual(audit.comment("file.S", b"/* credit */\n/* other */"), b"/* credit */\n")
        for name, bad in (("a.cc", b"// missing"), ("a.c", b"/* no end"), ("a.c", b"x /* header */")):
            with self.subTest(name=name), self.assertRaises(ValueError):
                audit.comment(name, bad)

    @unittest.skipUnless("Z3_AUDIT_INPUTS" in os.environ, "requires both source RPMs")
    def test_source_rpms_reproduce_all_sections_and_reject_tampering(self):
        notice = (audit.ROOT / "licenses/z3-linux-x64-runtime.txt").read_bytes()
        sections = audit.source_sections(Path(os.environ["Z3_AUDIT_INPUTS"]), False)
        self.assertEqual(len(sections), 13)
        audit.verify_sections(notice, sections)
        for name in sections:
            with self.subTest(name=name), self.assertRaises(ValueError):
                audit.verify_sections(notice, {**sections, name: sections[name][:-1]})
        with self.assertRaises(ValueError):
            audit.verify_sections(notice, dict(list(sections.items())[1:]))


class Relocations(unittest.TestCase):
    def test_rejects_unknown_and_partial_relocations(self):
        for offset, kind in [(0, 999), (1, 2), (-1, 2)]:
            with self.subTest(offset=offset, kind=kind), self.assertRaises(ValueError):
                audit.relocate(None, bytearray(4), offset, 0, kind, "main", -4)

    def test_relaxation_requires_expected_instruction_and_addend(self):
        for instruction, addend in [("488305", -4), ("488b00", -4), ("4c8b05", -5)]:
            with self.subTest(instruction=instruction, addend=addend):
                body = bytearray.fromhex(instruction) + bytes(4)
                with self.assertRaisesRegex(ValueError, "relaxed load"):
                    audit.relocate(None, body, 3, 0, 42, "main", addend)

    def test_rejects_mismatched_wheel_before_opening_it(self):
        with tempfile.TemporaryDirectory() as directory:
            (Path(directory) / "z3.whl").write_bytes(b"wrong wheel")
            with self.assertRaisesRegex(ValueError, "digest for z3.whl"):
                audit.read_inputs(Path(directory), False)


@unittest.skipUnless("Z3_AUDIT_INPUTS" in os.environ, "requires the pinned CLI and three RPMs")
class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.binary, cls.objects = audit.read_inputs(Path(os.environ["Z3_AUDIT_INPUTS"]), False)

    def test_exact_observation(self):
        result = audit.report(self.binary, self.objects)
        canonical = json.dumps(result, indent=2, sort_keys=True) + "\n"
        self.assertEqual(audit.sha(canonical.encode()), "9404deb7dc3ef1936150e8b6fc86df5b21d4bec47b11653db99d778e58aff346")

    def test_rejects_modified_function_and_relocation_fields(self):
        obj = self.objects["crt1.o"]
        elf = ELFFile(io.BytesIO(obj))
        start = audit.symbol(elf, "_start")
        offset = elf.get_section(start["st_shndx"])["sh_offset"] + start["st_value"]
        for index, reason in [(0, "Different executable bytes"), (22, "Invalid relocation field")]:
            with self.subTest(index=index):
                data = bytearray(obj)
                data[offset + index] ^= 1
                with self.assertRaisesRegex(ValueError, reason):
                    audit.compare(self.binary, self.objects | {"crt1.o": bytes(data)})

    def test_rejects_a_different_notice(self):
        with patch.object(audit, "NOTICE", "0" * 64), self.assertRaisesRegex(ValueError, "notice"):
            audit.report(self.binary, self.objects)


if __name__ == "__main__":
    unittest.main()
