import importlib.util
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location("audit", Path(__file__).with_name("observe-manyan-linux-runtime.py"))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class DataTests(unittest.TestCase):
    def test_glibc_table_notices_preserve_the_first_complete_block(self):
        credit = b"Copyright (C) Free Software Foundation"
        terms = b"GNU Lesser General Public License <https://www.gnu.org/licenses/>."
        c = b"/* IBM Accurate Mathematical Library\n * " + credit + b"\n * " + terms + b"\n */"
        script = b"#!/usr/bin/python3\n# " + credit + b"\n# " + terms
        self.assertEqual(audit.glibc_notice(c + b"\n/* module */"), c)
        self.assertEqual(audit.glibc_notice(script + b"\n\nimport re"), script)
        for broken in (c[:-2], c.replace(credit, b""), b"/* */" + c,
                       script + b"\nimport re\n\n", script.replace(b"Lesser", b""),
                       script.replace(b"licenses/", b""), b"int x;" + c):
            with self.assertRaisesRegex(ValueError, "glibc"):
                audit.glibc_notice(broken)

    def test_libgcc_notice_keeps_the_whole_comment_and_its_credit(self):
        notice = (b"/* Copyright (C) Free Software Foundation\n"
                  b"   Contributed by Example\n"
                  b"   GCC Runtime Library Exception, version 3.1. */")
        source = b"/* File */\n/* Another description */\n" + notice + b"\nint f();"
        self.assertEqual(audit.libgcc_notice(source), notice)
        for broken in (source.replace(b"Copyright", b"Missing"),
                       source.replace(b"Exception", b"Missing"),
                       source.replace(b"3.1. */", b"3.1."),
                       source.replace(b"Contributed", b"*/ /* Contributed"),
                       source.replace(b"/* File */", b"int f;")):
            with self.subTest(data=broken), self.assertRaises(ValueError):
                audit.libgcc_notice(broken)

    def test_only_file_backed_readonly_data(self):
        header = {"sh_type": "SHT_PROGBITS", "sh_flags": 2, "sh_offset": 64, "sh_addr": 4160, "sh_size": 32}
        segment = {"p_type": "PT_LOAD", "p_offset": 0, "p_vaddr": 4096, "p_filesz": 96, "p_memsz": 96, "p_flags": 4}
        self.assertTrue(audit.readonly(header, None))
        self.assertTrue(audit.readonly(header, [segment]))
        for kind in ("SHT_NOBITS", "SHT_NOTE"):
            self.assertFalse(audit.readonly(dict(header, sh_type=kind), None))
        for flags in (0, 3, 6, 1026, 2050, 0x80000002):
            self.assertFalse(audit.readonly(dict(header, sh_flags=flags), None))
        for change in ({"p_memsz": 95}, {"p_filesz": 95}, {"p_offset": 1}, {"p_flags": 6}, {"p_type": "PT_NOTE"}):
            self.assertFalse(audit.readonly(header, [dict(segment, **change)]))
        self.assertFalse(audit.readonly(header, []))

    def test_ambiguous_relocated_or_unmatched_data_is_excluded(self):
        data = bytes(range(32))
        row = ("libc.a", "a.o", "a.c", data, False)
        linked = ("a.c", data)
        def match(rows, symbols):
            key = ("STT_OBJECT", "value", len(data))
            return audit.correlations({key: rows}, {key: symbols}, {"a.c"})["STT_OBJECT"]
        self.assertEqual(match([row], [linked])[0]["sha256"], audit.digest(data))
        self.assertFalse(match([row, row], [linked]))
        self.assertFalse(match([row], [linked, linked]))
        self.assertFalse(match([(*row[:-1], True)], [linked]))
        self.assertFalse(match([row], [("b.c", data)]))
        self.assertFalse(match([row], [("a.c", data[::-1])]))
        self.assertFalse(match([(*row[:3], bytes(32), False)], [("a.c", bytes(32))]))
