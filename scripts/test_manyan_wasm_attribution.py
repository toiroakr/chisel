"""Unit regressions for the selected-object attribution audit."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("audit", Path(__file__).with_name("verify-manyan-wasm-attribution.py"))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

def ar_entry(name, data):
    fields = [name.encode().ljust(16), b"0".ljust(12), b"0".ljust(6),
              b"0".ljust(6), b"644".ljust(8), str(len(data)).encode().ljust(10)]
    return b"".join(fields) + b"`\n" + data + (b"\n" if len(data) % 2 else b"")

class AuditTests(unittest.TestCase):
    def test_ar_names_and_exact_member_bytes(self):
        data = b"!<arch>\n" + ar_entry("//", b"long_member_name.o/\n") + ar_entry("/0", b"abc") + ar_entry("b.o/", b"xyz0")
        self.assertEqual(audit.ar_members(data), {"long_member_name.o": b"abc", "b.o": b"xyz0"})

    def test_ar_rejects_duplicate_truncated_and_mid_name(self):
        for body in (
            ar_entry("a.o/", b"one") + ar_entry("a.o/", b"two"),
            ar_entry("a.o/", b"x")[:-1],
            ar_entry("//", b"long_member_name.o/\n") + ar_entry("/1", b"abc"),
            ar_entry("../a.o/", b"123"),
        ):
            with self.subTest(body=body), self.assertRaises(ValueError):
                audit.ar_members(b"!<arch>\n" + body)

    def test_trace_requires_exact_archive_origin_and_valid_member(self):
        prefix = b"/emsdk/upstream/emscripten/cache/sysroot/lib/wasm32-emscripten/"
        good = prefix + b"libc.a(a.o)"
        self.assertEqual(audit.traced_members(good + b"\n" + good), {("libc.a", "a.o")})
        for wrong in (b"/tmp/libc.a(a.o)", prefix+b"unknown.a(a.o)", prefix+b"libc.a(../a.o)", prefix+b"libc.a(a.o"):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                audit.traced_members(wrong)

    def test_exact_inventory_selected_member_mutation(self):
        rows, _, _, _ = audit.checked_inventory(Path(__file__).parents[1]/"docs/audit")
        prefix = b"/emsdk/upstream/emscripten/cache/sysroot/lib/wasm32-emscripten/"
        def entry(r):
            return prefix+r["archive"].encode()+b"("+r["member"].encode()+b")"
        trace=b"\n".join(entry(r) for r in rows)
        mapped=b"\n".join(entry(r) for r in rows if r["mapObserved"])
        self.assertEqual(len(audit.verify_members(rows,trace,mapped)),231)
        first=entry(rows[0])
        with self.assertRaises(ValueError):
            audit.verify_members(rows,trace.replace(first,first.replace(rows[0]["member"].encode(),b"forged.o"),1),mapped)

    def test_dwarf_compile_unit_and_nonzero_line_reference(self):
        fixture = '''0x0000000b: DW_TAG_compile_unit
              DW_AT_producer ("clang")
              DW_AT_name ("/emsdk/emscripten/system/lib/a.c")
              DW_AT_comp_dir ("/emsdk/emscripten")

0x00000026:   DW_TAG_subprogram
                DW_AT_name ("not a compile unit")

debug_line[0x00000000]
include_directories[  1] = "system/lib"
file_names[  1]:
           name: "a.c"
      dir_index: 1
file_names[  2]:
           name: "b.h"
      dir_index: 1
file_names[  3]:
           name: "decl.h"
      dir_index: 1
0x0000000000000003      2      1      1   0             0       0  is_stmt
0x0000000000000004      5      1      2   0             0       0  is_stmt
0x0000000000000005      0      0      3   0             0       0
'''
        units, files = audit.parse_dwarf(fixture)
        self.assertEqual(units,["system/lib/a.c"])
        self.assertEqual(files,[["system/lib/a.c",True],["system/lib/b.h", True],["system/lib/decl.h",False]])
        with self.assertRaises(ValueError):
            audit.parse_dwarf(fixture.replace("dir_index: 1","dir_index: 9",1))

    def test_pinned_bytes_and_strict_json(self):
        for data in (b'{"x":1,"x":2}', b'{"x":NaN}'):
            with self.assertRaises(ValueError):
                audit.strict_json(data)
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/"x"
            p.write_bytes(b"original")
            self.assertEqual(audit.checked_file(p,audit.fingerprint(b"original")),b"original")
            with self.assertRaises(ValueError):
                audit.checked_file(p,audit.fingerprint(b"mutated!"))
            (Path(d)/"alias").symlink_to(p)
            with self.assertRaises(ValueError):
                audit.safe_path(Path(d),"alias")
            with self.assertRaises(ValueError):
                audit.safe_path(Path(d),"../x")

if __name__=="__main__":
    unittest.main()
