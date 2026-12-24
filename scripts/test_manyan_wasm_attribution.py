"""Unit regressions for the selected-object attribution audit."""
import importlib.util
import json
from pathlib import Path
import tempfile
import subprocess
import sys
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("audit", Path(__file__).with_name("verify-manyan-wasm-attribution.py"))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

observe_spec = importlib.util.spec_from_file_location("observe", Path(__file__).with_name("observe-manyan-wasm.py"))
observe = importlib.util.module_from_spec(observe_spec)
observe_spec.loader.exec_module(observe)

def ar_entry(name, data):
    fields = [name.encode().ljust(16), b"0".ljust(12), b"0".ljust(6),
              b"0".ljust(6), b"644".ljust(8), str(len(data)).encode().ljust(10)]
    return b"".join(fields) + b"`\n" + data + (b"\n" if len(data) % 2 else b"")

class AuditTests(unittest.TestCase):
    def test_attribution_command_and_failure_diagnostics(self):
        repo = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work, evidence = root / "work", root / "evidence"
            work.mkdir()
            evidence.mkdir()
            expected = [sys.executable, str(repo / "scripts/verify-manyan-wasm-attribution.py"),
                        "--emsdk", "/emsdk", "--manyan", str(work),
                        "--inventory", str(repo / "docs/audit"),
                        "--notice", str(repo / "licenses/emscripten-7.0.0-manyan-wasm.txt"),
                        "--trace", str(evidence / "compiler.log"),
                        "--link-map", str(evidence / "link.map"),
                        "--glue", str(work / "javascript/manyan.mjs")]
            def fake(args, *, stdout, stderr, timeout, check):
                self.assertEqual(args, expected)
                self.assertEqual(stderr, subprocess.STDOUT)
                self.assertEqual(timeout, 300)
                self.assertTrue(check)
                stdout.write(b"diagnostic")
            with patch.object(observe.subprocess, "run", side_effect=fake):
                observe.verify_attribution(work, evidence)
            self.assertEqual((evidence / "attribution.log").read_bytes(), b"diagnostic")
            def failed(*args, **kwargs):
                fake(*args, **kwargs)
                raise subprocess.CalledProcessError(1, args[0])
            with patch.object(observe.subprocess, "run", side_effect=failed):
                with self.assertRaises(subprocess.CalledProcessError):
                    observe.verify_attribution(work, evidence)
            self.assertEqual((evidence / "attribution.log").read_bytes(), b"diagnostic")

    def test_link_map_success_requires_attribution_and_preserves_failure(self):
        # Exercise the orchestration, using synthetic compiled bytes and the
        # full reviewed member lists. No compiler or generated code is run.
        repo = Path(__file__).resolve().parents[1]
        rows, _, _, _ = audit.checked_inventory(repo / "docs/audit")
        def entry(row):
            return (audit.TRACE_PREFIX + row["archive"] + "(" + row["member"] + ")").encode()
        trace = b"\n".join(entry(row) for row in rows)
        link_map = b"\n".join(entry(row) for row in rows if row["mapObserved"])
        products = {"manyan.wasm": b"synthetic WASM", "manyan.mjs": b"synthetic glue"}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for variant, fail in (("baseline", False), ("link-map", False), ("link-map", True)):
                evidence = root / (variant + str(fail))
                def compile_fixture(args, *, cwd, stdout, stderr, timeout):
                    for product, data in products.items():
                        (cwd / "javascript" / product).write_bytes(data)
                    if variant == "link-map":
                        stdout.write(trace)
                        (evidence / "link.map").write_bytes(link_map)
                    return subprocess.CompletedProcess(args, 0)
                def attribution_fixture(work, target):
                    self.assertTrue((work / "javascript/manyan.mjs").is_file())
                    self.assertEqual(target, evidence)
                    (evidence / "attribution.log").write_bytes(b"fixture diagnostic")
                    if fail:
                        raise subprocess.CalledProcessError(1, "fixture")
                with (patch.object(observe, "sdk_notices", return_value={}),
                      patch.object(observe, "download"),
                      patch.object(observe, "verify_tarball", return_value={}),
                      patch.object(observe, "PRODUCT", {k: audit.fingerprint(v) for k,v in products.items()}),
                      patch.object(observe.subprocess, "run", side_effect=compile_fixture),
                      patch.object(observe, "verify_attribution", side_effect=attribution_fixture) as verifier):
                    if fail:
                        with self.assertRaises(subprocess.CalledProcessError):
                            observe.observe(variant, evidence)
                    else:
                        observe.observe(variant, evidence)
                    self.assertEqual(verifier.call_count, int(variant == "link-map"))
                report = json.loads((evidence / "observation.json").read_text())
                self.assertEqual(report["result"], "failed" if fail else "exact-match")
                if variant == "link-map" and not fail:
                    self.assertEqual(report["attribution"], "exact-observed-attribution")
                else:
                    self.assertNotIn("attribution", report)
                if fail:
                    self.assertEqual((evidence / "attribution.log").read_bytes(), b"fixture diagnostic")

    def test_packaged_notice_exact_bytes_and_negative_cases(self):
        self.assertEqual(audit.NOTICE_PIN, (
            151454, "166bc9646ff20bd20c957aa507eb4a06f4bae4e8cd8c936ae279dcc8d55b1788"))
        repo = Path(__file__).resolve().parents[1]
        inventory = repo / "docs/audit"
        notice = repo / "licenses/emscripten-7.0.0-manyan-wasm.txt"
        raw = notice.read_bytes()
        self.assertEqual(audit.checked_inventory(inventory, notice)[3], raw)
        with tempfile.TemporaryDirectory() as d:
            fixture = Path(d) / "notice.txt"
            with self.assertRaises(ValueError):
                audit.checked_inventory(inventory, fixture)
            fixture.write_bytes(bytes([raw[0] ^ 1]) + raw[1:])
            with self.assertRaises(ValueError):
                audit.checked_inventory(inventory, fixture)
            fixture.unlink()
            fixture.symlink_to(notice)
            with self.assertRaises(ValueError):
                audit.checked_inventory(inventory, fixture)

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
