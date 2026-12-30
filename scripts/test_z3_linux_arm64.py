import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from elftools.elf.elffile import ELFFile

import z3_linux_arm64 as audit


@unittest.skipUnless(os.getenv("Z3_AUDIT_INPUTS"), "pinned Linux ARM64 inputs required")
class SourceNotices(unittest.TestCase):
    def setUp(self):
        self.folder = Path(os.environ["Z3_AUDIT_INPUTS"])
        self.notice = (audit.ROOT / "licenses/z3-linux-arm64-runtime.txt").read_bytes()

    def test_reproduces_all_eleven_sections(self):
        self.assertEqual(self.notice.count(b"\n===== "), 11)
        audit.check_sources(self.folder, False, self.notice)

    def test_rejects_missing_reordered_and_changed_text(self):
        a = self.notice.index(b"===== glibc sysdeps/aarch64/crti.S")
        b = self.notice.index(b"===== glibc sysdeps/aarch64/crtn.S")
        c = self.notice.index(b"===== glibc COPYING.LIB")
        for change in (self.notice[:a] + self.notice[b:],
                       self.notice[:a] + self.notice[b:c] + self.notice[a:b] + self.notice[c:],
                       self.notice.replace(b"GENERAL PUBLIC LICENSE", b"GENERAL PUBLIC LICENCE"),
                       self.notice.replace(b"Copyright", b"copyright", 1)):
            with self.subTest(length=len(change)), self.assertRaisesRegex(ValueError, "notice"):
                audit.check_sources(self.folder, False, change)

    def test_corrupted_input_is_rejected_even_outside_the_notice(self):
        with tempfile.TemporaryDirectory() as folder:
            source = "static-reloc.c"
            (Path(folder) / source).write_bytes((self.folder / source).read_bytes() + b" ")
            with self.assertRaisesRegex(ValueError, "digest"):
                audit.check_sources(Path(folder), False, self.notice)


class Downloads(unittest.TestCase):
    def test_invalid_download_does_not_poison_next_fetch(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            def fetch(command, check):
                Path(command[command.index("-o") + 1]).write_bytes(payload)

            with patch("z3_linux_runtime.subprocess.run", side_effect=fetch):
                payload = b"incomplete"
                args = (root, "archive", "https://example.org", audit.sha(b"complete"), True)
                with self.assertRaisesRegex(ValueError, "digest"):
                    audit.read(*args)
                self.assertEqual(list(root.iterdir()), [])
                payload = b"complete"
                self.assertEqual(audit.read(*args), payload)
                self.assertEqual((root / "archive").read_bytes(), payload)


class Relocations(unittest.TestCase):
    def test_rejects_partial_unaligned_and_unknown_relocations(self):
        for offset in [-4, 1, 4]:
            with self.subTest(offset=offset), self.assertRaisesRegex(ValueError, "offset"):
                audit.relocate(None, bytearray(7), offset, 0, 282, "main", 0)
        with self.assertRaisesRegex(ValueError, "Unknown"):
            audit.patch_instruction(0, 0, 0, 0)

    def test_rejects_nonempty_fields_even_if_the_patch_is_zero(self):
        for kind, bit in [(275, 29), (311, 5), (277, 10), (278, 10), (286, 10),
                          (312, 10), (282, 0), (283, 0)]:
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "Nonempty"):
                audit.patch_instruction(1 << bit, kind, 0, 0)

    def test_rejects_truncation(self):
        for kind, target in [(275, 1 << 32), (311, -(1 << 32) - 1), (282, 1 << 27),
                             (283, -(1 << 27) - 4), (283, 2), (286, 4), (312, 1)]:
            with self.subTest(kind=kind, target=target), self.assertRaises(ValueError):
                audit.patch_instruction(0, kind, 0, target)

    def test_negative_call_and_page_offsets(self):
        self.assertEqual(audit.patch_instruction(0x94000000, 283, 4, 0), 0x97ffffff)
        self.assertEqual(audit.patch_instruction(0x90000000, 275, 4096, 0), 0xf0ffffe0)


@unittest.skipUnless(os.getenv("Z3_AUDIT_INPUTS"), "pinned Linux ARM64 inputs required")
class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.binary, cls.objects = audit.read_inputs(Path(os.environ["Z3_AUDIT_INPUTS"]), False)

    def test_reproduces_all_reviewed_ranges_and_inputs(self):
        result = audit.report(self.binary, self.objects)
        canonical = json.dumps(result, indent=2, sort_keys=True) + "\n"
        self.assertEqual(audit.sha(canonical.encode()), "6d938fd1239bc0c63d69cf7a61a5f4f638bee11dd02712c6fa64f342b16ae3a0")

    def test_rejects_modified_code_and_relocation_fields(self):
        data = self.objects["crt1.o"]
        obj = ELFFile(io.BytesIO(data))
        start = audit.symbol(obj, "_start")
        offset = obj.get_section(start["st_shndx"])["sh_offset"] + start["st_value"]
        for index, reason in [(0, "Different executable bytes"), (30, "Nonempty")]:
            with self.subTest(index=index):
                changed = bytearray(data)
                changed[offset + index] ^= 1
                with self.assertRaisesRegex(ValueError, reason):
                    audit.compare(self.binary, self.objects | {"crt1.o": bytes(changed)})

    def test_rejects_different_notice(self):
        with patch.object(audit, "NOTICE", "0" * 64), self.assertRaisesRegex(ValueError, "notice"):
            audit.report(self.binary, self.objects)


if __name__ == "__main__":
    unittest.main()
