import importlib.util
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location("audit", Path(__file__).with_name("observe-manyan-linux-runtime.py"))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class DataTests(unittest.TestCase):
    def test_generated_plural_tables_must_match_each_libc_object_once(self):
        names = ("yytranslate", "yypact", "yydefact", "yytable", "yycheck")
        rows = [dict(archive="libc.a", member="plural.o", symbol=name, length=2,
                     sha256=audit.digest(bytes([i, 255])), localFileContext=True)
                for i, name in enumerate(names)]
        definitions = [f"static const yytype_int8 {name}[] =\n{{ {i}, -1 }};\n".encode()
                       for i, name in enumerate(names)]
        output = b"".join(definitions)
        audit.check_plural_tables(output, rows[::-1])
        for changed in (rows[1:], [*rows, rows[0]], [dict(rows[0], member="other.o"), *rows[1:]],
                        [dict(rows[0], archive="other.a"), *rows[1:]],
                        [dict(rows[0], localFileContext=False), *rows[1:]]):
            with self.assertRaises(ValueError):
                audit.check_plural_tables(output, changed)
        for altered in (output + definitions[0], b"".join(definitions[1:]),
                        output.replace(b"-1", b"255"), output.replace(b"-1", b"-2"),
                        output.replace(b"-1", b"-1, 0"), output.replace(b"-1", b"0xFF")):
            with self.assertRaises(ValueError):
                audit.check_plural_tables(altered, rows)

    def test_unreviewed_grammar_never_reaches_bison(self):
        from unittest.mock import patch
        with patch.object(audit.subprocess, "run") as generate:
            with self.assertRaisesRegex(ValueError, "grammar"):
                audit.plural_parser(b"%{\n/* untrusted */", [])
            generate.assert_not_called()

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
