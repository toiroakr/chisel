import hashlib
import json
import pathlib
import tempfile
import unittest
from unittest.mock import patch

import manyan_link_audit as audit


# Expected selected sources reviewed against the x64 and ARM64 link evidence.
# Keep this literal independent of the JSON under test; these paths also
# disambiguate gdtoa/misc.c from the winpthreads source with the same basename.
SHARED_MINGW_SOURCES = """crt/_newmode.c
crt/cinitexe.c
crt/crt_handler.c
crt/dllargv.c
crt/gccmain.c
crt/merr.c
crt/mingw_helpers.c
crt/natstart.c
crt/pesect.c
crt/pseudo-reloc-list.c
crt/pseudo-reloc.c
crt/tlsmcrt.c
crt/tlssup.c
crt/tlsthrd.c
crt/usermatherr.c
crt/wildcard.c
crt/xncommod.c
crt/xthdloc.c
crt/xtxtmode.c
gdtoa/dmisc.c
gdtoa/gdtoa.c
gdtoa/gethex.c
gdtoa/gmisc.c
gdtoa/hd_init.c
gdtoa/hexnan.c
gdtoa/misc.c
gdtoa/smisc.c
gdtoa/strtodg.c
gdtoa/strtodnrp.c
gdtoa/strtof.c
gdtoa/sum.c
math/fpclassify.c
math/lgamma.c
math/signgam.c
misc/__initenv.c
misc/__p___initenv.c
misc/mingw-access.c
misc/mingw_matherr.c
misc/ucrt-access.c
misc/ucrt__getmainargs.c
misc/ucrt_amsg_exit.c
stdio/mingw_fprintf.c
stdio/mingw_fscanf.c
stdio/mingw_pformat.c
stdio/mingw_printf.c
stdio/mingw_sformat.c
stdio/mingw_snprintf.c
stdio/mingw_sprintf.c
stdio/mingw_vfscanf.c
stdio/mingw_vprintf.c
stdio/mingw_vsnprintf.c
stdio/truncate.c
stdio/ucrt___local_stdio_printf_options.c
stdio/ucrt_fprintf.c
stdio/ucrt_vfprintf.c""".splitlines()
ARCH_MINGW_SOURCES = {
    "x64": ["crt/CRT_fp10.c", "math/fmal.c", "gdtoa/g__fmt.c", "gdtoa/strtopx.c"],
    "arm64": ["misc/mingw_longjmp.S"],
}
RUNTIME_MEMBERS = {"compiler_rt.lib(compiler_rt_zcu.obj)": None, "zigc.lib(zigc_zcu.obj)": None}


class LinkAuditTests(unittest.TestCase):
    def test_production_inventory_preserves_both_reviewed_source_sets(self):
        self.assertEqual(set(audit.INVENTORY["targets"]), {"x64", "arm64"})
        for arch, arch_sources in ARCH_MINGW_SOURCES.items():
            with self.subTest(arch=arch):
                expected = {f"libmingw32.lib({pathlib.PurePosixPath(src).stem}.obj)": f"libc/mingw/{src}"
                            for src in SHARED_MINGW_SOURCES + arch_sources}
                expected.update(RUNTIME_MEMBERS)
                self.assertEqual(len(expected), {"x64": 61, "arm64": 58}[arch])
                actual = audit.INVENTORY["targets"][arch]
                self.assertEqual({key: item.get("source") for key, item in actual.items()}, expected)
                self.assertEqual(actual["libmingw32.lib(misc.obj)"]["trigger"], "__Balloc_D2A")
                for key, item in actual.items():
                    self.assertIsInstance(item.get("trigger"), str, key)
                    self.assertTrue(item["trigger"], key)
                    if expected[key] is not None:
                        self.assertRegex(item.get("sha256", ""), r"^[0-9a-f]{64}$", key)
                        self.assertEqual(set(item), {"source", "trigger", "sha256"}, key)
                    else:
                        self.assertEqual(set(item), {"trigger"}, key)
                # A semantic pin of the full reviewed mapping, including EVERY
                # trigger and source hash, not just the ambiguous basename.
                # Whitespace and JSON key order do not affect this pin.
                canonical = json.dumps(actual, sort_keys=True, separators=(",", ":")).encode()
                self.assertEqual(hashlib.sha256(canonical).hexdigest(), {
                    "arm64": "5fb382507d3fa45026bc27b7df9bf83003c25ff556cd91b9077cd69c35de1140",
                    "x64": "90111f40b702071fc6c93735f3afc118fc61e596f977737c5486f6f087526581",
                }[arch])


    def test_runtime_production_pins(self):
        runtime = audit.INVENTORY["runtime"]
        actual = runtime["sourceSha256"]
        expected = {
            "c.zig", "c/math.zig", "c/string.zig", "c/wchar.zig", "compiler_rt.zig",
            "libc/mingw/crt/crtexe.c", "libc/include/any-windows-any/stdarg.h",
            "libc/musl/COPYRIGHT", "libc/mingw/COPYING",
        } | {f"compiler_rt/{name}.zig" for name in (
            "cos", "exp", "exp2", "floor_ceil", "fma", "log", "log10", "log2", "rem_pio2",
            "rem_pio2_large", "rem_pio2f", "rem_pio2l", "round", "sin", "sqrt", "tan", "trig", "trunc",
        )}
        self.assertEqual(set(actual), expected)
        canonical = json.dumps(actual, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(hashlib.sha256(canonical).hexdigest(),
                         "9fcf03d8f30dc50c8576b0b2244da20e02d0577114f1a73b2e04c98d41475a4f")
        self.assertEqual(runtime["zigLicenseSha256"],
                         "5c537d6853e005298a285d508cff9ac7192cea23576c840d485b2b586a7ff177")
        self.assertEqual(runtime["mapSymbols"], {
            "x64": {"counts": {"crt2.obj": 30, "zigc:zigc_zcu.obj": 11, "compiler_rt:compiler_rt_zcu.obj": 264},
                    "sha256": "87e1a2d45cb0336710ce8458a95f8312a28e18fbb8ed3fa9ce8f10bd2d9f67bb"},
            "arm64": {"counts": {"crt2.obj": 30, "zigc:zigc_zcu.obj": 15, "compiler_rt:compiler_rt_zcu.obj": 73},
                      "sha256": "8b6050ac0467b9152698d0dd9d94bef7034aa57313bb06f444ef29222a687868"},
        })

    def test_runtime_maps_and_notices_fail_closed(self):
        map_text = "\n".join([
            "0001:00000001 mainCRTStartup 0000000000000001 crt2.obj",
            "0001:00000002 strnlen 0000000000000002 zigc:zigc_zcu.obj",
            "0001:00000003 sqrt 0000000000000003 compiler_rt:compiler_rt_zcu.obj",
        ])
        self.assertEqual(audit.runtime_map_symbols(map_text), {
            "crt2.obj": ["mainCRTStartup"], "zigc:zigc_zcu.obj": ["strnlen"],
            "compiler_rt:compiler_rt_zcu.obj": ["sqrt"],
        })
        with self.assertRaises(RuntimeError):
            audit.runtime_map_symbols("malformed crt2.obj")
        source_blobs = {
            "libc/mingw/crt/crtexe.c": b"/* PD notice */\nint x;",
            "libc/include/any-windows-any/stdarg.h": b"/* copyright */\n/* exception */\n#define m 1",
            "libc/musl/COPYRIGHT": b"musl notice\n",
        }
        content = b"Zig license"
        inventory = {"runtime": {
            "sourceSha256": {name: hashlib.sha256(blob).hexdigest() for name, blob in source_blobs.items()},
            "zigLicenseSha256": hashlib.sha256(content).hexdigest(),
            "mapSymbols": {"x64": audit.runtime_map_fingerprint(map_text)},
        }}
        with tempfile.TemporaryDirectory() as tmp, patch.object(audit, "INVENTORY", inventory):
            root = pathlib.Path(tmp) / "lib"
            notices = pathlib.Path(tmp) / "notices"
            notices.mkdir()
            for name, blob in source_blobs.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(blob)
            (root.parent / "LICENSE").write_bytes(content)
            musl = notices / "zig-0.17.1-manyan-musl.txt"
            musl.write_bytes(source_blobs["libc/musl/COPYRIGHT"])
            header = notices / "zig-0.17.1-manyan-crt-stdarg.txt"
            header.write_text(audit.runtime_header_notice(root))
            self.assertEqual(audit.check_runtime_evidence(root, "x64", map_text, notices),
                             inventory["runtime"]["mapSymbols"]["x64"])
            with self.assertRaisesRegex(RuntimeError, "map symbols changed"):
                audit.check_runtime_evidence(root, "x64", map_text.replace("sqrt", "other"), notices)
            musl.write_bytes(b"wrong")
            with self.assertRaisesRegex(RuntimeError, "musl copyright"):
                audit.check_runtime_evidence(root, "x64", map_text, notices)
            musl.write_bytes(source_blobs["libc/musl/COPYRIGHT"])
            header.write_bytes(b"wrong")
            with self.assertRaisesRegex(RuntimeError, "CRT/header"):
                audit.check_runtime_evidence(root, "x64", map_text, notices)
            (root / "libc/mingw/crt/crtexe.c").write_bytes(b"changed")
            with self.assertRaisesRegex(RuntimeError, "runtime source changed"):
                audit.check_runtime_evidence(root, "x64", map_text, notices)

    def test_distinguishes_imports_and_static_members(self):
        trace = "\n".join([
            "lld-link: Loaded libmingw32.lib(misc.obj) for __Balloc_D2A",
            "lld-link: Loaded kernel32.lib(kernel32.dll) for __imp_GetLastError",
        ])
        self.assertEqual(audit.parse_static_members(trace), {"libmingw32.lib(misc.obj)": "__Balloc_D2A"})
        for invalid in ["lld-link: Loaded wrong", "lld-link: Loaded other.lib(member.bc) for name", "", trace + "\n" + trace]:
            with self.subTest(invalid=invalid), self.assertRaises(RuntimeError):
                audit.parse_static_members(invalid)

    def test_refuses_missing_extra_misidentified_and_changed_source(self):
        path = "libc/mingw/gdtoa/misc.c"
        blob = b"fixture source"
        name = "libmingw32.lib(misc.obj)"
        trace = f"lld-link: Loaded {name} for __Balloc_D2A"
        inventory = {"targets": {"x64": {name: {
            "trigger": "__Balloc_D2A", "source": path, "sha256": hashlib.sha256(blob).hexdigest(),
        }}}}
        with tempfile.TemporaryDirectory() as tmp, patch.object(audit, "INVENTORY", inventory):
            root = pathlib.Path(tmp)
            file = root / path
            file.parent.mkdir(parents=True)
            file.write_bytes(blob)
            self.assertEqual(audit.check_inventory(trace, "x64", root), {name: "__Balloc_D2A"})
            for wrong in [trace.replace("__Balloc_D2A", "_pthread_time_in_ms"),
                          trace + "\nlld-link: Loaded other.lib(extra.obj) for x", ""]:
                with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                    audit.check_inventory(wrong, "x64", root)
            file.write_bytes(b"different")
            with self.assertRaisesRegex(RuntimeError, "Audited source changed"):
                audit.check_inventory(trace, "x64", root)

    def test_full_notice_blocks_are_reproducible_and_deduplicated(self):
        content = b"/* Copyright Example. Permission to copy. */\nint value;\n"
        digest = hashlib.sha256(content).hexdigest()
        inventory = {"targets": {"x64": {
            "one": {"source": "a.c", "sha256": digest},
            "two": {"source": "b.c", "sha256": digest},
        }}}
        with tempfile.TemporaryDirectory() as tmp, patch.object(audit, "INVENTORY", inventory):
            root = pathlib.Path(tmp)
            for path in ["a.c", "b.c"]:
                (root / path).write_bytes(content)
            notice = audit.selected_source_notices(root)
            self.assertIn("lib/a.c\nlib/b.c", notice)
            self.assertEqual(notice.count("/* Copyright Example. Permission to copy. */"), 1)
            self.assertNotIn("int value;", notice)
            (root / "b.c").write_bytes(b"changed")
            with self.assertRaisesRegex(RuntimeError, "Audited source changed"):
                audit.selected_source_notices(root)

    def test_replay_preserves_original_args_except_output_and_audit_flags(self):
        driver = 'lld-link -BREPRO -OUT:manyan.exe "cache path/manyan.obj" cache/manyan-std.obj cache/crt2.obj libmingw32.lib'
        self.assertEqual(audit.relink_arguments(driver, "manyan.exe", "relink.exe", "/tmp/map"), [
            "/verbose", "/map:/tmp/map", "-BREPRO", "-OUT:relink.exe", "cache path/manyan.obj",
            "cache/manyan-std.obj", "cache/crt2.obj", "libmingw32.lib",
        ])
        for wrong in [driver + "\n" + driver, driver.replace("manyan.exe", "wrong.exe"),
                      driver + " -OUT:other.exe", driver + " cache/extra.obj", driver + " cache/crt2.obj"]:
            with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                audit.relink_arguments(wrong, "manyan.exe", "relink.exe", "/tmp/map")


if __name__ == "__main__":
    unittest.main()
