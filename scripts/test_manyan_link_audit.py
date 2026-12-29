import hashlib
import io
import urllib.error
import importlib.util
import json
import pathlib
import struct
import tempfile
import subprocess
import unittest
from types import SimpleNamespace
from unittest.mock import Mock, patch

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


class ArchiveCodeTests(unittest.TestCase):
    def test_relocations_use_the_expected_architecture_and_disjoint_fields(self):
        def read(rows, arch="x64", size=12):
            data = bytes(12) + struct.pack("<I", 2) + b"".join(struct.pack("<IIH", *row) for row in rows)
            return audit.manyan_zig_text.relocation_fields(data, arch, 16, len(rows), 16, len(data), size)

        self.assertEqual(read([(8, 1, 4), (0, 0, 4)]), [(0, 4), (8, 4)])
        self.assertEqual(read([(4, 0, 7)], "arm64"), [(4, 7)])
        for rows in ([(0, 0, 7)], [(9, 0, 4)], [(0, 2, 4)], [(2, 0, 4), (5, 1, 4)]):
            with self.assertRaises(ValueError):
                read(rows)

    def test_direct_code_limits_exclusions_to_disjoint_target_relocations(self):
        raw = b"abcd....efgh"
        linked = b"abcd1234efgh"
        audit.pe_runtime.compare_direct_code("x64", raw, linked, [[4, 4]])
        for arch, fields in (("x64", [[4, 7]]), ("arm64", [[4, 14]]), ("arm64", [[3, 4]]),
                             ("x64", [[4, 4], [7, 4]]), ("x64", [[4, 4], [9, 4]]), ("x64", [])):
            with self.assertRaises(ValueError):
                audit.pe_runtime.compare_direct_code(arch, raw, linked, fields)
        for bad in (b"X" + linked[1:], linked[:-1] + b"X", linked[:-1]):
            with self.assertRaises(ValueError):
                audit.pe_runtime.compare_direct_code("x64", raw, bad, [[4, 4]])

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
                            audit.pe_runtime.compare_direct_code("arm64", raw, linked, fields)
                        else:
                            with self.assertRaisesRegex(ValueError, "opcode or register"):
                                audit.pe_runtime.compare_direct_code("arm64", raw, linked, fields)
            with self.assertRaisesRegex(ValueError, "opcode or register"):
                audit.pe_runtime.compare_direct_code("arm64", b"\0" * 4, b"\0" * 4, fields)

    def test_direct_input_binds_text_data_and_relocations(self):
        name = "manyan.obj"
        table = b"00001000 00000004    4    /build/manyan.obj:(.text)\n"
        executable = b"head1234tail"
        data = [name, ".rdata", 0x2000, 8, 4, hashlib.sha256(executable[4:]).hexdigest()]
        text = (1, b"head", [])
        value = (2, b"....tail", [[0, 4]])

        def compare(link=table, code=(text,), values=(value,), binary=executable, rows=(data,)):
            with (patch.object(audit.pe_runtime, "interval_locator",
                               return_value=lambda rva, *args, **kwargs: {4096: 0, 8192: 4}[rva]),
                  patch.object(audit.pe_runtime, "coff_sections",
                               side_effect=[{(".text", 4): code}, {(".rdata", 8): values}])):
                return audit.direct_digest(binary, "x64", link, rows, "/build/manyan.obj", b"object")

        digest = compare()
        self.assertNotEqual(digest, compare(values=((2, b"1234tail", []),)))
        self.assertNotEqual(digest, compare(values=((2, b"zzzztail", [[0, 4]]),)))
        extra = b"00001004 00000004    4    /build/manyan.obj:(.text$extra)\n"
        for args in (dict(link=table + table), dict(link=table + extra), dict(link=extra),
                     dict(link=table + extra.replace(b"\n", b"\r\n")), dict(link=table.replace(b"/build", b"/wrong")),
                     dict(code=()), dict(values=(value, value)), dict(binary=b"Head1234tail"),
                     dict(values=((1, *value[1:]),)), dict(rows=(data, data)),
                     dict(values=((2, b"....fail", [[0, 4]]),))):
            with self.assertRaises(ValueError):
                compare(**args)

    def test_direct_inputs_reject_a_changed_digest_before_publication(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            paths = {name: "cache/" + name for name in audit.DIRECT_INPUTS["arm64"]}
            (root / "cache").mkdir()
            for name, path in paths.items():
                (root / path).write_bytes(name.encode())

            def digest(binary, arch, table, rows, path, body):
                return audit.DIRECT_INPUTS[arch].get(body.decode())

            with (patch.object(audit, "direct_digest", side_effect=digest),
                  patch.object(audit, "verify_crt_pointers") as crt,
                  patch.object(audit, "verify_crt_code") as code):
                audit.verify_direct_inputs(b"pe", "arm64", b"table", [], paths, root, "link")
                crt.assert_called_once_with(b"pe", "arm64", b"crt2.obj", [], "link")
                code.assert_called_once_with(b"pe", "arm64", b"table", paths["crt2.obj"], b"crt2.obj", "link")
                (root / paths["manyan.obj"]).write_bytes(b"changed")
                with self.assertRaisesRegex(ValueError, "manyan.obj"):
                    audit.verify_direct_inputs(b"pe", "arm64", b"table", [], paths, root, "link")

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
                self.assertEqual(audit.pe_runtime.crt_code_addend(arch, kind, raw, linked.to_bytes(4, "little"), source, target),
                                 addend)
                for bit in range(32):
                    if mask & (1 << bit):
                        changed = (linked ^ (1 << bit)).to_bytes(4, "little")
                        with self.assertRaisesRegex(ValueError, "relocation destination"):
                            audit.pe_runtime.crt_code_addend(arch, kind, raw, changed, source, target)

    def test_function_labels_disambiguate_sections_with_equal_nonrelocated_bytes(self):
        table = (b"00001000 0000000c    4    /cache/a.obj:(.text)\n"
                 b"00001000 00000000    0      label\n")
        binary = b"abcd1234efgh"
        first = (1, ".text", b"abcd....efgh", [(4, 4)])
        other = (2, *first[1:])

        def compare(data=binary, text=table, record=first):
            with patch.object(audit.manyan_zig_text.pe_runtime, "interval_locator", return_value=lambda *a, **kw: 0):
                return audit.manyan_zig_text.code_rows(
                    data, text, {"a.obj": "/cache/a.obj"}, {"a.obj": {"label": record, "other": other}})

        row, = compare()
        self.assertEqual(row[:5], ["a.obj", 1, ".text", 4096, 12])
        for bad in (table.replace(b"/cache", b"/else"), table.replace(b"label", b"unknown"),
                    table + b"00001000 00000000    0      other\n", table + table,
                    table.replace(b"0000000c", b"00000008")):
            with self.assertRaises(ValueError):
                compare(text=bad)
        for wrong in (b"abcX1234efgh", b"abcd1234Xfgh"):
            with self.assertRaises(ValueError):
                compare(wrong)


class StartupPointerTests(unittest.TestCase):
    def fixture(self, arch):
        machine, relocation = {"x64": (0x8664, 1), "arm64": (0xaa64, 14)}[arch]
        base = 0x140000000
        binary = bytearray(1024)
        binary[:2] = b"MZ"
        struct.pack_into("<I", binary, 60, 64)
        struct.pack_into("<4sHH12xH", binary, 64, b"PE\0\0", machine, 2, 240)
        struct.pack_into("<H22xQ", binary, 88, 0x20b, base)
        struct.pack_into("<8sIIII", binary, 328, b".rdata", 16, 4096, 16, 512)
        struct.pack_into("<8sIIII", binary, 368, b".data", 16, 8192, 0, 0)
        struct.pack_into("<QQ", binary, 512, base, base + 8192)
        link = ("0000:00000000 __ImageBase 0000000140000000 <linker-defined>\n"
                "0001:00000000 .refptr.__ImageBase 0000000140001000 crt2.obj\n"
                "0001:00000008 .refptr._fmode 0000000140001008 crt2.obj\n"
                "0002:00000000 _fmode 0000000140002000 libmingw32:xtxtmode.obj\n")
        rows = []
        strings = bytearray(4)
        obj = bytearray(172)
        struct.pack_into("<HH4xII", obj, 0, machine, 2, 136, 2)
        for i, name in enumerate(("__ImageBase", "_fmode")):
            section = ".rdata$.refptr." + name
            rows.append(["crt2.obj", section, 4096 + 8*i, 8, 512 + 8*i, ""])
            struct.pack_into("<8s8xIII4xH2xI", obj, 20 + 40*i, f"/{len(strings)}".encode(),
                             8, 100 + i*8, 116 + i*10, 1, 0x40401040)
            strings.extend(section.encode() + b"\0")
            struct.pack_into("<IIH", obj, 116 + i*10, 0, i, relocation)
            raw = name.encode()
            if len(raw) > 8:
                raw = struct.pack("<II", 0, len(strings))
                strings.extend(name.encode() + b"\0")
            struct.pack_into("<8s8xB", obj, 136 + i*18, raw, 2)
        struct.pack_into("<I", strings, 0, len(strings))
        return binary, obj + strings, rows, link

    def test_image_base_and_zero_fill_targets_on_both_machines(self):
        for arch in ("x64", "arm64"):
            binary, obj, rows, link = self.fixture(arch)
            with (patch.object(audit, "CRT_TARGETS", {"_fmode": "xtxtmode"}),
                  patch.object(audit, "CRT_SHA256", {arch: hashlib.sha256(obj).hexdigest()})):
                audit.verify_crt_pointers(binary, arch, obj, rows, link)
                for wrong in (rows[:-1], rows + rows[:1], [rows[0], [*rows[1][:2], 4096, *rows[1][3:]]]):
                    with self.assertRaises(ValueError):
                        audit.verify_crt_pointers(binary, arch, obj, wrong, link)
                for bad in (link + link, link.replace("xtxtmode", "other"), link.replace("140002000", "140002008"),
                            link.replace(".refptr._fmode", ".refptr._other"), link.replace("<linker-defined>", "other")):
                    with self.assertRaises((ValueError, RuntimeError)):
                        audit.verify_crt_pointers(binary, arch, obj, rows, bad)
                binary[520] ^= 1
                with self.assertRaisesRegex(ValueError, "destination"):
                    audit.verify_crt_pointers(binary, arch, obj, rows, link)

    def test_changed_input_and_redirected_relocations_fail(self):
        binary, obj, rows, link = self.fixture("x64")
        with patch.object(audit, "CRT_TARGETS", {"_fmode": "xtxtmode"}):
            with self.assertRaisesRegex(ValueError, "startup object"):
                audit.verify_crt_pointers(binary, "x64", obj, rows, link)
            cases = {
                108: "Unexpected startup pointer relocation",
                126: "Unexpected startup pointer relocation",
                130: "Redirected startup pointer",
                134: "Unexpected startup pointer relocation",
                154: "Redirected startup pointer",
                170: "Expected an undefined external startup symbol",
            }
            for offset, error in cases.items():
                changed = obj.copy()
                changed[offset] ^= 1
                with (patch.object(audit, "CRT_SHA256", {"x64": hashlib.sha256(changed).hexdigest()}),
                      self.subTest(offset=offset), self.assertRaisesRegex(ValueError, error)):
                    audit.verify_crt_pointers(binary, "x64", changed, rows, link)


class ArchiveDataTests(unittest.TestCase):
    def compare(self, parts, values, section=".rdata", name="x.obj", arch="x64"):
        size = len(values[0])
        rows = [[name, section, i * size + 4096, size, i * size, hashlib.sha256(value).hexdigest()]
                for i, value in enumerate(values)]
        with patch.object(audit.manyan_zig_text.pe_runtime, "coff_sections", return_value={(section, size): parts}):
            return audit.manyan_zig_text.archive_data_rows(b"".join(values), arch, rows, {name: b"object"})

    def test_all_contributions_disambiguate_equal_sized_inputs(self):
        fixed = (4, b"abcd", [])
        relocated = (11, bytes(4), [[0, 4]])
        records = self.compare([relocated, fixed], [b"abcd", b"efgh"])
        self.assertEqual([(r["index"], r["compared"]) for r in records], [(4, 4), (11, 0)])
        for parts, values in (([fixed], [b"abce"]), ([fixed], [b"abcd", b"abcd"]),
                              ([fixed, relocated], [b"abcd"]), ([fixed, relocated], [b"abcd", b"abcd"])):
            with self.assertRaises(ValueError):
                self.compare(parts, values)

    def test_compare_data_with_architecture_specific_fields(self):
        for arch, wide, narrow in (("x64", 1, 4), ("arm64", 14, 17)):
            part = (1, b"ab" + bytes(12) + b"cd", [[2, wide], [10, narrow]])
            item, = self.compare([part], [b"ab" + bytes(12) + b"cd"], arch=arch)
            self.assertEqual(item["compared"], 4)
            for rel in ([[2, wide], [9, narrow]], [[9, wide]], [[0, 99]]):
                with self.assertRaises(ValueError):
                    self.compare([(1, bytes(16), rel)], [bytes(16)], arch=arch)

    def test_an_unverifiable_sibling_cannot_be_discarded_as_a_mismatch(self):
        fixed = (1, b"abcd", [])
        unknown = (2, bytes(4), [[0, 99]])
        for parts in ([fixed, unknown], [unknown, fixed]):
            with self.assertRaisesRegex(ValueError, "Invalid Manyan archive data relocation"):
                self.compare(parts, [b"abcd"])

    def test_only_zig_runtime_symbols_vary_between_builds(self):
        fingerprint = audit.manyan_zig_text.archive_fingerprint
        prefix = bytes(8) + struct.pack("<I", 24) + bytes(8)
        first = prefix + b"data" + b"sym1"
        other = prefix + b"data" + b"sym2"
        for name in ("compiler_rt_zcu.obj", "zigc_zcu.obj"):
            self.assertEqual(fingerprint(name, first), fingerprint(name, other))
            self.assertNotEqual(fingerprint(name, first), fingerprint(name, prefix + b"xxxxsym1"))
        self.assertNotEqual(fingerprint("merr.obj", first), fingerprint("merr.obj", other))

    def test_digest_rejects_relocation_only_changes(self):
        zig = audit.manyan_zig_text
        part = (1, bytes(4), [[0, 4]])
        original = self.compare([part], [b"abcd"])
        pin = zig.pe_runtime.canonical_sha256(original)
        with patch.object(zig.pe_runtime, "coff_sections", return_value={(".rdata", 4): [part]}), \
                patch.dict(zig.ARCHIVE_DATA, {"x64": pin}):
            def verify(value):
                row = ["x.obj", ".rdata", 4096, 4, 0, hashlib.sha256(value).hexdigest()]
                zig.verify_archive_data(value, "x64", [row], {"x.obj": b"object"})

            verify(b"abcd")
            with self.assertRaisesRegex(ValueError, "archive data comparison"):
                verify(b"abce")

    def test_tls_difference_is_specific_to_the_directory_characteristics(self):
        section = ".rdata$_tls_used"
        part = (1, bytes(40), [[i, 1] for i in range(0, 32, 8)])
        value = bytes(38) + b"@\0"
        item, = self.compare([part], [value], section, "tlssup.obj")
        self.assertEqual(item["compared"], 7)
        for actual, name in ((bytes(40), "tlssup.obj"), (value, "other.obj"),
                             (bytes(38) + b"@x", "tlssup.obj")):
            with self.assertRaises(ValueError):
                self.compare([part], [actual], section, name)


class SourceDataTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.hd = self.root / "libc/mingw/gdtoa/hd_init.c"
        self.merr = self.root / "libc/mingw/crt/merr.c"
        for path in (self.hd, self.merr):
            path.parent.mkdir(parents=True)
        numbers = ",".join(str(n) for n in range(256))
        self.hd.write_text("#else\n unsigned char hexdig[256] = {" + numbers + "};\n#endif\n")
        names = ["_DOMAIN", "_SING", "_OVERFLOW", "_PLOSS", "_TLOSS", "_UNDERFLOW"]
        self.merr.write_text("\n".join(f'case {name}: type = "{i}";' for i, name in enumerate(names)) +
                             '\ndefault: type = "6";\nfprintf(stderr, "err\\n");')
        self.math = self.root / "libc/include/any-windows-any/math.h"
        self.math.parent.mkdir(parents=True)
        self.math.write_text("\n".join(f"#define {names[i]} {n}" for n, i in enumerate([0, 1, 2, 5, 4, 3], 1)))
        header = patch.object(audit, "MATH_HEADER_SHA256", hashlib.sha256(self.math.read_bytes()).hexdigest())
        header.start()
        self.addCleanup(header.stop)
        self.strtodg = self.hd.with_name("strtodg.c")
        self.strtodg.write_text("static const int\nfivesbits[] = {" + ",".join(map(str, range(23))) +
                                '};\nmatch(&s,"nf"); match(&s,"inity"); match(&s, "an");')
        self.binary = bytearray(256)
        struct.pack_into("<I", self.binary, 60, 64)
        struct.pack_into("<H", self.binary, 88, 0x20b)
        struct.pack_into("<Q", self.binary, 112, 0x140000000)

        def row(member, section, data, rva=0):
            return [member, section, rva, len(data), 0, hashlib.sha256(data).hexdigest()]

        self.rows = [row("hd_init.obj", ".data$__hexdig_D2A", bytes(range(256)))]
        messages = [f"{i}\0".encode() for i in range(7)] + [b"err\n\0", struct.pack("<6i", -20, -18, -16, -10, -12, -14)]
        for addr, data in zip([80, 82, 84, 86, 88, 90, 92, 94, 100], messages):
            self.rows.append(row("merr.obj", ".rdata", data, addr))
        self.rows.extend(row("strtodg.obj", ".rdata", data) for data in (bytes(8), b"nf\0", b"inity\0", b"an\0"))
        self.rows.append(row("strtodg.obj", ".rdata$fivesbits", struct.pack("<23i", *range(23))))
        for name, addr in [("bigtens", 300), ("tens", 400), ("tinytens", 350)]:
            self.rows.append(row("strtodg.obj", f".rdata$.refptr.__{name}_D2A", struct.pack("<Q", 0x140000000 + addr)))
        self.misc = self.hd.with_name("misc.c")
        source = ["static int p05[3] = { 5, 25, 125 };"]
        self.rows.append(row("misc.obj", ".rdata$__pow5mult_D2A.p05", struct.pack("<3i", 5, 25, 125)))
        for name, powers in (("bigtens", [16, 32, 64, 128, 256]), ("tinytens", [-16, -32, -64, -128, -256]),
                             ("tens", range(23))):
            values = ", ".join(f"1e{n}" for n in powers)
            source.append(f"const double\n{name}[] = {{ {values} }};")
            data = b"".join(struct.pack("<d", float(f"1e{n}")) for n in powers)
            address = {"bigtens": 300, "tinytens": 350, "tens": 400}[name]
            self.rows.append(row("misc.obj", f".rdata$__{name}_D2A", data, address))
        self.misc.write_text("\n".join(source))

    def verify(self, arch, rows):
        if arch == "x64":
            rows = rows + [["strtodg.obj", ".rdata", 700, 184, 0, hashlib.sha256(bytes(184)).hexdigest()]]
        audit.verify_source_data(self.root, arch, rows, self.binary)

    def test_rejects_wrong_error_offsets_gdtoa_data_and_table_references(self):
        for index, field in [(1, 2), (9, 2), (9, 5), (11, 5), (13, 5), (14, 5), (15, 5),
                             (16, 1), (17, 0), (-1, 2)]:
            changed = [row.copy() for row in self.rows]
            changed[index][field] = 7 if field == 2 else "bad"
            with self.subTest(index=index, field=field), self.assertRaises(RuntimeError):
                self.verify("x64", changed)
        for index in (11, 14, 15):
            with self.assertRaises(RuntimeError):
                self.verify("arm64", self.rows + [self.rows[index]])
        with patch.object(audit, "MATH_HEADER_SHA256", "0"*64), self.assertRaisesRegex(RuntimeError, "header"):
            self.verify("x64", self.rows)
        self.binary[112] ^= 1
        with self.assertRaises(RuntimeError):
            self.verify("x64", self.rows)

    def test_rejects_changed_case_numbers_and_source_values(self):
        for path, before, after in [(self.math, "_SING 2", "_SING 4"), (self.merr, "_SING", "_DOMAIN"),
                                    (self.strtodg, "21,22", "21"), (self.strtodg, '"nf"', '"nF"')]:
            original = path.read_text()
            path.write_text(original.replace(before, after))
            with patch.object(audit, "MATH_HEADER_SHA256", hashlib.sha256(self.math.read_bytes()).hexdigest()):
                with self.subTest(before=before), self.assertRaises(RuntimeError):
                    self.verify("arm64", self.rows)
            path.write_text(original)

    def test_misc_tables_require_the_selected_member_and_their_own_input_sections(self):
        for index in range(-4, 0):
            for field, value in ((0, "other.obj"), (1, ".rdata"), (3, 0), (5, "bad")):
                changed = [row.copy() for row in self.rows]
                changed[index][field] = value
                with self.subTest(index=index, field=field), self.assertRaises(RuntimeError):
                    self.verify("x64", changed)
            with self.assertRaises(RuntimeError):
                self.verify("arm64", self.rows + [self.rows[index]])

    def test_changed_or_short_misc_initializers_are_rejected(self):
        source = self.misc.read_text()
        for before, after in [("25, 125", "25, 126"), ("1e-256", "1e256"), ("1e64, ", ""), ("1e22", "1e23")]:
            self.misc.write_text(source.replace(before, after))
            with self.subTest(before=before), self.assertRaises(RuntimeError):
                self.verify("arm64", self.rows)

    def test_source_bytes_must_match_their_own_contributions(self):
        self.verify("arm64", self.rows)
        self.verify("x64", self.rows)
        for index, field, value in [(0, 0, "other.obj"), (0, 1, ".data"), (0, 5, "bad"),
                                    (1, 5, "bad"), (8, 3, 4), (9, 3, 25)]:
            changed = [row.copy() for row in self.rows]
            changed[index][field] = value
            with self.subTest(index=index, field=field), self.assertRaises(RuntimeError):
                self.verify("x64", changed)
        for rows in (self.rows[:-1], self.rows + [self.rows[0]], self.rows[:1] + self.rows[2:]):
            with self.assertRaises(RuntimeError):
                self.verify("arm64", rows)

    def test_changed_and_truncated_source_initializers_are_rejected(self):
        for file, original, replacement in [(self.hd, "254,255", "254,0"), (self.hd, "254,255", "254"),
                                             (self.merr, '"0"', '"1"'), (self.merr, '"0"', "")]:
            text = file.read_text()
            file.write_text(text.replace(original, replacement))
            with self.subTest(file=file, replacement=replacement), self.assertRaises(RuntimeError):
                self.verify("x64", self.rows)
            file.write_text(text)


class RuntimeDataTests(unittest.TestCase):
    def test_rel32_uses_signed_addend_and_end_of_field(self):
        data = struct.pack("<iii", 3, 0, -2)
        result = audit.replay_rel32(data, 0x100, [(0, 2, 4), (8, 1, 4)], {1: 0x200, 2: 0x80})
        self.assertEqual(result, struct.pack("<iii", -129, 0, 242))

    def test_invalid_rel32_records_are_rejected(self):
        for records in [[(1, 0, 4), (4, 0, 4)], [(5, 0, 4)], [(0, 1, 4)], [(0, 0, 5)]]:
            with self.subTest(records=records), self.assertRaisesRegex(ValueError, "REL32"):
                audit.replay_rel32(bytes(8), 0x100, records, {0: 0x80})


    def test_both_half_tables_require_coff_linker_and_executable_agreement(self):
        pair = struct.pack("<dd", 0.5, -0.5)
        raw = bytearray(10880)
        raw[0x1300:0x1310] = pair
        binary = bytearray(raw + pair)
        binary.extend(b"\x48\x8d\x0d" + struct.pack("<i", 0x18f888 - (0x1000 + 0xc7 + 7)))
        symbols = bytearray()
        relocations = bytearray()
        mapped = []
        sections = bytearray()
        for index in range(32):
            label = f"f{index}"
            address = 0x2000 + 16 * index
            mapped.append(["member", label, 1, ".text", 0, address, 0])
            sections.extend(b".text" + bytes(35))
            symbols.extend(struct.pack("<8sIhHBB", b".text", 0, index + 1, 0, 3, 1) + bytes(18))
            symbols.extend(struct.pack("<8sIhHBB", label.encode(), 0, index + 1, 32, 3, 0))
        for index in range(148):
            relocations.extend(struct.pack("<IIH", index * 4, 3 * (index % 32), 4))
            struct.pack_into("<i", binary, index * 4, mapped[index % 32][5] - (0x18b1f0 + index * 4 + 4))
        mapped.append(["member", "compiler_rt.exp.exp", 1, ".text", 0, 0x1000, 0])
        start = 20 + 34 * 40
        end = start + len(raw) + len(relocations)
        sections.extend(struct.pack("<8s8xIII4xH2xI", b".rdata", len(raw), start, start + len(raw), 148, 0x40500040))
        sections.extend(struct.pack("<8s8xIII4xH2xI", b".rdata", 16, end, 0, 0, 0x40401040))
        header = struct.pack("<HH4xII4x", 0x8664, 34, end + 16, 96)
        obj = header + sections + raw + relocations + pair + symbols + struct.pack("<I", 4)
        rows = [["compiler_rt_zcu.obj", ".rdata", 0x18b1f0, len(raw), 0],
                ["compiler_rt_zcu.obj", ".rdata", 0x18f888, 16, len(raw)]]
        with (patch.object(audit.manyan_zig_text, "archive"),
              patch.object(audit.manyan_zig_text, "single_member", return_value=obj),
              patch.object(audit.pe_runtime, "map_rows", return_value=mapped),
              patch.object(audit.pe_runtime, "interval_locator", return_value=lambda *a, **kw: len(raw) + 16)):
            audit.verify_x64_runtime_data([], binary, "", rows)
            for offset in (0, 800, len(binary) - 1):
                corrupt = binary.copy()
                corrupt[offset] ^= 1
                with self.subTest(offset=offset), self.assertRaises(ValueError):
                    audit.verify_x64_runtime_data([], corrupt, "", rows)
            mapped[0][5] += 1
            with self.assertRaisesRegex(ValueError, "Relocated"):
                audit.verify_x64_runtime_data([], binary, "", rows)


class AtanTests(unittest.TestCase):
    def test_extended_precision_without_binary64_intermediate(self):
        self.assertEqual(audit.atan_coefficient("3.33333333333333333017e-01").hex(), "9faaaaaaaaaaaaaafd3f")
        self.assertEqual(audit.atan_coefficient("-1.99999999999999632011e-01").hex(), "bc62ccccccccccccfcbf")

    def test_source_pin_and_coefficient_order(self):
        with tempfile.TemporaryDirectory() as folder:
            root = pathlib.Path(folder)
            source = root / "std/math/atan.zig"
            source.parent.mkdir(parents=True)
            values = [f"{i}.0" for i in range(1, 14)]
            source.write_text("const aT: []const f80 = &.{" + ",".join(values) + ",};")
            order = [12, 10, 8, 6, 4, 2, 0, 11, 9, 7, 5, 3, 1]
            binary = b"".join(audit.atan_coefficient(values[i]) + bytes(6) for i in order)
            with self.assertRaisesRegex(RuntimeError, "source"):
                audit.verify_atan(root, binary)
            with patch.object(audit, "ATAN_SHA256", hashlib.sha256(source.read_bytes()).hexdigest()), \
                 patch.object(audit.pe_runtime, "interval_locator", return_value=lambda rva, size: rva - 0x18b090):
                audit.verify_atan(root, binary)
                for changed in (binary[16:] + binary[:16], binary[:201], binary + binary[:10]):
                    with self.assertRaisesRegex(RuntimeError, "coefficient"):
                        audit.verify_atan(root, changed)


class MathTableTests(unittest.TestCase):
    def setUp(self):
        self.tables = {f"table{i}": bytes([i, i]) for i in range(7)}
        self.rows = [["compiler_rt:compiler_rt_zcu.obj", f"__anon_{i}", 2, ".rdata",
                      2*i, 4096 + 2*i, 16 + 2*i] for i in range(7)]
        self.binary = bytes(16) + b"".join(self.tables.values())
        self.enterContext(patch.object(audit.pe_runtime, "map_rows", return_value=self.rows))
        self.enterContext(patch.object(audit.pe_runtime, "interval_locator",
                                       return_value=lambda rva, size: rva - 4096 + 16))

    def match(self):
        return audit.match_math_tables("arm64", self.binary, "map", self.tables)

    def test_compares_whole_tables_in_address_order(self):
        self.rows.reverse()
        records = self.match()
        self.assertEqual(records[-1], ["table6", 4108, 2, hashlib.sha256(b"\x06\x06").hexdigest()])
        self.binary = self.binary[:-1] + b"\x05"
        with self.assertRaisesRegex(RuntimeError, "table6"):
            self.match()

    def test_rejects_an_extra_label_wrong_section_or_non_file_backed_offset(self):
        self.rows.append(self.rows[0])
        with self.assertRaisesRegex(RuntimeError, "count"):
            self.match()
        self.rows.pop()
        self.rows[0][3] = ".data"
        with self.assertRaisesRegex(RuntimeError, "table0"):
            self.match()
        self.rows[0][3] = ".rdata"
        self.rows[0][6] = None
        with self.assertRaisesRegex(RuntimeError, "table0"):
            self.match()

    def test_rejects_overlapping_data_even_if_both_slices_match(self):
        self.tables["table0"] += b"\x01"
        with self.assertRaisesRegex(RuntimeError, "Overlapping"):
            self.match()

    def test_rejects_a_correct_match_at_unreviewed_addresses(self):
        with patch.object(audit, "math_tables", return_value=self.tables):
            with self.assertRaisesRegex(RuntimeError, "evidence"):
                audit.verify_math_tables(None, "arm64", self.binary, "map")

    def test_rejects_unreviewed_source_before_extracting_literals(self):
        root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "compiler_rt").mkdir()
        (root / "compiler_rt/rem_pio2_large.zig").write_text("const init_jk = [_]i32{ 3, 4, 4, 6 };")
        with self.assertRaisesRegex(RuntimeError, "source"):
            audit.math_tables(root)


class ComparisonDataTests(unittest.TestCase):
    def setUp(self):
        self.binary = bytearray(0x44000)
        self.rows = []
        self.labels = []
        self.locate = lambda rva, length, code=False: rva - 0x14e600
        for i, value in enumerate(((0, 0), (0, 1), (-1, 1), (1, 1))):
            rva = 0x18f898 + i * 16
            offset = self.locate(rva, 9)
            self.labels.append((rva, offset, ".rdata"))
            struct.pack_into("<qB", self.binary, offset, *value)
        for name, start, sites in (
            ("__getf2", 0x14e6a0, (0x52, 0x79, 0x82, 0x9f, 0xa6)),
            ("__cmptf2", 0x14e770, (0x52, 0x84, 0x98, 0xc5, 0xcc)),
        ):
            self.rows.append(["obj", "compiler_rt.comparef." + name, 1, ".text", 0,
                              start, self.locate(start, 1)])
            for site, slot, reg in zip(sites, (0, 2, 1, 1, 3), (13, 13, 13, 5, 13)):
                addr = start + site
                struct.pack_into("<BBBi", self.binary, self.locate(addr, 7),
                                 0x48, 0x8d, reg, self.labels[slot][0] - addr - 7)

    def verify(self):
        audit.verify_comparison_data(self.binary, self.rows, self.labels, self.locate)

    def test_checks_nine_bytes_at_each_label_but_excludes_padding(self):
        for _, offset, _ in self.labels:
            self.binary[offset + 9] = 0xff
        self.verify()
        for _, offset, _ in self.labels:
            for index in (0, 8):
                self.binary[offset + index] ^= 1
                with self.assertRaisesRegex(RuntimeError, "comparison data"):
                    self.verify()
                self.binary[offset + index] ^= 1

    def test_rejects_wrong_opcode_register_or_destination_in_either_function(self):
        for addr in (0x14e6f2, 0x14e83c):
            for index in (1, 2, 3):
                offset = self.locate(addr, 7) + index
                self.binary[offset] ^= 1
                with self.assertRaisesRegex(RuntimeError, "comparison reference"):
                    self.verify()
                self.binary[offset] ^= 1

    def test_rejects_duplicate_or_displaced_function_label(self):
        self.rows.append(self.rows[0])
        with self.assertRaisesRegex(RuntimeError, "comparison function"):
            self.verify()
        self.rows.pop()
        self.rows[1][5] += 1
        with self.assertRaisesRegex(RuntimeError, "comparison function"):
            self.verify()

    def test_rejects_missing_or_misplaced_data(self):
        self.labels[0] = (*self.labels[0][:2], ".text")
        with self.assertRaisesRegex(RuntimeError, "comparison data"):
            self.verify()
        self.labels.pop()
        with self.assertRaisesRegex(RuntimeError, "comparison data"):
            self.verify()


class LinkAuditTests(unittest.TestCase):
    def test_gdtoa_sections_cover_the_reviewed_code_and_constants(self):
        for arch, text_bytes in (("x64", 281), ("arm64", 300)):
            rows = audit.INVENTORY["gdtoa"][arch]["ranges"]
            self.assertCountEqual([row[1] for row in rows], [
                "__cmp_D2A", "__b2d_D2A", "__pow5mult_D2A.p05", "__bigtens_D2A",
                "__tinytens_D2A", "__tens_D2A",
            ])
            for section, size in ((".text", text_bytes), (".rdata", 276)):
                self.assertEqual(sum(row[3] for row in rows if row[0] == section), size)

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
            "libc/musl/COPYRIGHT", "libc/mingw/COPYING", "std/math/ldexp.zig",
        } | {f"compiler_rt/{name}.zig" for name in (
            "addf3", "comparef", "mulf3", "sincos", "float_from_int", "int_from_float", "stack_probe", "memcpy", "memmove", "udivmod", "extendf", "truncf",
            "cos", "exp", "exp2", "floor_ceil", "fma", "log", "log10", "log2", "rem_pio2",
            "rem_pio2_large", "rem_pio2f", "rem_pio2l", "round", "sin", "sqrt", "tan", "trig", "trunc",
        )}
        self.assertEqual(set(actual), expected)
        canonical = json.dumps(actual, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(hashlib.sha256(canonical).hexdigest(),
                         "63cbd8a4534484b91d7428cd1034d30a6adb273e579e4bd51d0de3e95bee3f99")
        self.assertEqual(runtime["zigLicenseSha256"],
                         "5c537d6853e005298a285d508cff9ac7192cea23576c840d485b2b586a7ff177")
        self.assertEqual(runtime["mapSymbols"], {
            "x64": {"counts": {"crt2.obj": 30, "zigc:zigc_zcu.obj": 11, "compiler_rt:compiler_rt_zcu.obj": 264},
                    "sha256": "da579cc591e77c1fe8ebafd398edef739101835927d5cb180f0550b9288c8b99"},
            "arm64": {"counts": {"crt2.obj": 30, "zigc:zigc_zcu.obj": 15, "compiler_rt:compiler_rt_zcu.obj": 73},
                      "sha256": "81d865f68876570bdc7ef35ed81016e27f067946a379e7cd8aaf7511e68c4808"},
        })

    def test_widl_notice_paths_and_verbatim_blocks(self):
        path = pathlib.Path(__file__).parents[1] / "licenses/mingw-w64-widl.txt"
        groups, license_text = path.read_bytes().split(
            b"GNU Lesser General Public License, version 2.1 (glibc 2.39 COPYING.LIB)\n")
        self.assertEqual(hashlib.sha256(license_text).hexdigest(),
                         "dc626520dcd53a22f727af3ee42c770e56c97a64fe3adb063799d8ab032fe551")
        pins = {}
        for group in groups.split(b"\n\n"):
            if not group.startswith(b"include/"):
                continue
            names = []
            while group.startswith(b"include/"):
                name, group = group.split(b"\n", 1)
                names.append(name.decode())
            for name in names:
                self.assertNotIn(name, pins)
                pins[name] = hashlib.sha256(group).hexdigest()
        self.assertEqual(len(pins), 130)
        canonical = json.dumps(pins, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(hashlib.sha256(canonical).hexdigest(),
                         "06bffc0fe31e473fff89e617473e45e32173e440478546f270c0b33695576629")

    def test_committed_notice_bytes(self):
        notices = pathlib.Path(__file__).parents[1] / "licenses"
        for filename, expected in {
            "zig-0.17.1-manyan-crt-stdarg.txt": "99b58d0d0e841641ee3bf18529d6f23dfa3137b834c9e82e6bfc04dbc2087104",
            "zig-0.17.1-manyan-mingw-selected.txt": "5f60a2867ae88bf57179e79350a0e611d0d1d9dfd240974b84d5e5d5d3661045",
            "zig-0.17.1-manyan-musl-math.txt": "b807e01b3b40be47c9f4905ecbc54399bc6846c8bbc53b87e799ecde13a6f122",
            "zig-0.17.1-manyan-llvm.txt": "603bdbcb07f347f9c3efca0e92239729531de30be5d7e1bf74cbf5596165df47",
            "zig-0.17.1-manyan-musl.txt": "f9bc4423732350eb0b3f7ed7e91d530298476f8fec0c6c427a1c04ade22655af",
        }.items():
            with self.subTest(filename=filename):
                self.assertEqual(hashlib.sha256((notices / filename).read_bytes()).hexdigest(), expected)

    def test_zig_aliases_require_one_qualified_label_at_the_same_object_and_address(self):
        prefix = "0001:00000002 {} 0000000000000012 compiler_rt:compiler_rt_zcu.obj"
        names = ("sincos", ".weak.sincos.default", "compiler_rt.sincos.sincos")
        text = "\n".join(prefix.format(name) for name in names)
        self.assertEqual(audit.zig_map_sources(text), {"compiler_rt/sincos.zig"})
        for altered in (
            text.replace("12 compiler", "13 compiler", 1),
            text.replace("0001:", "0002:", 1),
            text.replace("compiler_rt:compiler_rt_zcu.obj", "zigc:zigc_zcu.obj", 1),
            text.replace("compiler_rt.sincos.sincos", "c.string.strlen"),
            text.replace("compiler_rt.sincos.sincos", "__anon_1"),
            text + "\n" + prefix.format("compiler_rt.sin.sin"),
            text + "\n" + prefix.format("__anon_7"),
            text + "\n" + prefix.format("bad.default"),
        ):
            with self.subTest(altered=altered), self.assertRaises(RuntimeError):
                audit.zig_map_sources(altered)
        for symbol, expected in (("compiler_rt.strlen", {"compiler_rt.zig"}),
                                 ("math.ldexp.ldexp__func_38", {"std/math/ldexp.zig"}),
                                 ("__anon_42", set())):
            self.assertEqual(audit.zig_map_sources(prefix.format(symbol)), expected)

    def test_runtime_maps_and_notices_fail_closed(self):
        map_text = "\n".join([
            "0001:00000001 mainCRTStartup 0000000000000001 crt2.obj",
            "0001:00000002 c.string.strnlen 0000000000000002 zigc:zigc_zcu.obj",
            "0001:00000003 compiler_rt.sqrt.sqrt 0000000000000003 compiler_rt:compiler_rt_zcu.obj",
        ])
        self.assertEqual(audit.runtime_map_symbols(map_text), {
            "crt2.obj": ["mainCRTStartup"], "zigc:zigc_zcu.obj": ["c.string.strnlen"],
            "compiler_rt:compiler_rt_zcu.obj": ["compiler_rt.sqrt.sqrt"],
        })
        with self.assertRaises(RuntimeError):
            audit.runtime_map_symbols("malformed crt2.obj")
        source_blobs = {
            "c/string.zig": b"string",
            "compiler_rt/sqrt.zig": b"sqrt",
            "libc/mingw/crt/crtexe.c": b"/* PD notice */\nint x;",
            "libc/include/any-windows-any/stdarg.h": b"/* copyright */\n/* exception */\n#define m 1",
            "libc/musl/COPYRIGHT": b"musl notice\n",
        }
        content = b"Zig license"
        arm_map = map_text.replace(".sqrt ", ".sqrt_arm ")
        maps = {"x64": map_text, "arm64": arm_map}
        counts = {"crt2.obj": 1, "zigc:zigc_zcu.obj": 1, "compiler_rt:compiler_rt_zcu.obj": 1}
        inventory = {"runtime": {
            "sourceSha256": {name: hashlib.sha256(blob).hexdigest() for name, blob in source_blobs.items()},
            "zigLicenseSha256": hashlib.sha256(content).hexdigest(),
            "mapSymbols": {
                "x64": {"counts": counts, "sha256": "c91d9ce24bab9211c029dd43c1e5a9df0eee66e9d4c1b3c3302fa8444fa8300e"},
                "arm64": {"counts": counts, "sha256": "38e7be72ec9fd783711c13f9183eb9b6c2cc0f512336a306ec68f4c0bb55a1c5"},
            },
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
            # Independent literal: do not derive the expectation using the
            # extraction implementation, even if it is stable.
            expected_notice = (
                "Observed direct CRT and GCC-derived header notices from pinned Zig 0.17.1\n"
                "These are the exact source notices, not a legal conclusion. The header exception\n"
                "explicitly refers to GCC; the observed driver is Clang. Cache membership does\n"
                "not establish whether copyrightable header code survives in an executable.\n\n"
                "lib/libc/mingw/crt/crtexe.c\n/* PD notice */\n\n"
                "lib/libc/include/any-windows-any/stdarg.h\n/* copyright */\n/* exception */\n"
            )
            self.assertEqual(audit.runtime_header_notice(root), expected_notice)
            header.write_text(expected_notice)
            supplements = {
                "zig-0.17.1-manyan-musl-math.txt": "musl math",
                "zig-0.17.1-manyan-llvm.txt": "LLVM",
            }
            for name in supplements:
                (notices / name).write_bytes((pathlib.Path(__file__).parents[1] / "licenses" / name).read_bytes())
            for name, message in supplements.items():
                path = notices / name
                original = path.read_bytes()
                path.write_bytes(original[:-1])
                with self.assertRaisesRegex(RuntimeError, message):
                    audit.check_runtime_evidence(root, "x64", map_text, notices)
                path.write_bytes(original)
            pins = inventory["runtime"]["sourceSha256"]
            for source in ("c/string.zig", "compiler_rt/sqrt.zig"):
                with self.subTest(removed=source), patch.dict(pins):
                    del pins[source]
                    with self.assertRaisesRegex(RuntimeError, "Unpinned Zig"):
                        audit.check_runtime_evidence(root, "x64", map_text, notices)
            for arch, value in maps.items():
                with self.subTest(arch=arch):
                    self.assertEqual(audit.check_runtime_evidence(root, arch, value, notices),
                                     inventory["runtime"]["mapSymbols"][arch])
                    with self.assertRaisesRegex(RuntimeError, "map symbols changed"):
                        audit.check_runtime_evidence(root, arch, value.replace("sqrt", "other"), notices)
                    (root.parent / "LICENSE").write_bytes(b"wrong")
                    with self.assertRaisesRegex(RuntimeError, "Pinned Zig license changed"):
                        audit.check_runtime_evidence(root, arch, value, notices)
                    (root.parent / "LICENSE").write_bytes(content)
                    musl.write_bytes(b"wrong")
                    with self.assertRaisesRegex(RuntimeError, "musl copyright"):
                        audit.check_runtime_evidence(root, arch, value, notices)
                    musl.write_bytes(source_blobs["libc/musl/COPYRIGHT"])
                    header.write_bytes(b"wrong")
                    with self.assertRaisesRegex(RuntimeError, "CRT/header"):
                        audit.check_runtime_evidence(root, arch, value, notices)
                    header.write_text(expected_notice)
                    crt = root / "libc/mingw/crt/crtexe.c"
                    crt.write_bytes(b"changed")
                    with self.assertRaisesRegex(RuntimeError, "runtime source changed"):
                        audit.check_runtime_evidence(root, arch, value, notices)
                    crt.write_bytes(source_blobs["libc/mingw/crt/crtexe.c"])
            with self.assertRaisesRegex(RuntimeError, "map symbols changed"):
                audit.check_runtime_evidence(root, "arm64", map_text, notices)

    def load_builder(self):
        spec = importlib.util.spec_from_file_location("builder", pathlib.Path(__file__).with_name("build-manyan-windows.py"))
        b = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(b)
        return b

    def test_fetch_reuses_only_verified_source_bytes_within_one_replica(self):
        b = self.load_builder()
        args = ("a" * 40, "manyan.c", b.digest(b"source"))
        limited = urllib.error.HTTPError("url", 429, "busy", {"Retry-After": "12"}, io.BytesIO())
        with patch.object(b.urllib.request, "urlopen", side_effect=[limited, io.BytesIO(b"source")]) as get, \
                patch.object(b.time, "sleep") as wait:
            for _ in range(2):
                self.assertEqual(b.fetch_source(*args), b"source")
            wait.assert_called_once_with(12)
            self.assertEqual(get.call_args_list[0], get.call_args_list[1])
            self.assertEqual(get.call_count, 2)
        with patch.object(b.urllib.request, "urlopen", return_value=io.BytesIO(b"wrong")) as get:
            with self.assertRaisesRegex(RuntimeError, "checksum"):
                b.fetch_source("b" * 40, *args[1:])
            get.assert_called_once()

    def test_manyan_source_unavailable_retries_once_and_checks_replacement(self):
        b = self.load_builder()
        args = ("a" * 40, "manyan.c", b.digest(b"source"))
        for payload, headers, delay in ((b"wrong", {}, 30), (b"wrong", {"Retry-After": "43"}, 43),
                                        (b"source", {"Retry-After": "0"}, 5)):
            error = urllib.error.HTTPError("url", 503, "Backend.max_conn reached", headers, io.BytesIO())
            with patch.object(b.urllib.request, "urlopen", side_effect=[error, io.BytesIO(payload)]) as get, \
                    patch.object(b.time, "sleep") as wait:
                if payload == b"wrong":
                    with self.assertRaisesRegex(RuntimeError, "checksum"):
                        b.fetch_source(*args)
                else:
                    self.assertEqual(b.fetch_source(*args), payload)
                wait.assert_called_once_with(delay)
                self.assertEqual(get.call_count, 2)
                raw, fallback = (call.args[0] for call in get.call_args_list)
                self.assertEqual(raw, f"https://raw.githubusercontent.com/soasme/manyan/{args[0]}/manyan.c")
                self.assertEqual(fallback.full_url,
                                 f"https://api.github.com/repos/soasme/manyan/contents/manyan.c?ref={args[0]}")
                self.assertEqual(fallback.headers, {"Accept": "application/vnd.github.raw+json"})

    def test_source_throttling_respects_long_waits_and_stops_on_repeated_failure(self):
        b = self.load_builder()
        for code, headers, count in [(503, {}, 2), (503, {"Retry-After": "61"}, 1),
                                     (429, {}, 2), (429, {"Retry-After": "120"}, 1),
                                     (429, {"Retry-After": "bad"}, 1), (404, {}, 1)]:
            errors = [urllib.error.HTTPError("url", code, "error", headers, io.BytesIO()) for _ in range(count)]
            with patch.object(b.urllib.request, "urlopen", side_effect=errors) as get, patch.object(b.time, "sleep") as wait:
                with self.assertRaises(urllib.error.HTTPError):
                    b.fetch_source("a" * 40, "manyan.c", b.digest(b"source"))
                self.assertEqual(get.call_count, count)
                self.assertEqual(wait.call_count, count - 1)

    def test_build_verifies_original_replay_and_evidence_before_copy(self):
        builder = self.load_builder()
        source = b"#define sigsetjmp(env, savemask) _setjmp(env, NULL)   /* longjmp restores, as POSIX's, without unwinding */"
        patched = b"#define sigsetjmp(env, savemask) setjmp(env)   /* MinGW non-SEH setjmp/longjmp pair */"
        manifest = {"sources": {"manyan.c": builder.digest(source)}, "patchedManyanSha256": builder.digest(patched)}
        target = {"arch": "x86_64", "name": "out.exe", "sha256": builder.digest(b"original")}
        exe = "manyan-x86_64.exe"
        driver = b"lld-link -OUT:manyan-x86_64.exe manyan.obj manyan-std.obj crt2.obj libmingw32.lib"
        trace = b"lld-link: Loaded libmingw32.lib(misc.obj) for __Balloc_D2A\n"
        link_map = b"0001:00000001 mainCRTStartup 0000000000000001 crt2.obj\n"
        members = {"libmingw32.lib(misc.obj)": "__Balloc_D2A"}
        runtime = audit.INVENTORY["runtime"]["mapSymbols"]["x64"]
        notices = pathlib.Path(__file__).resolve().parents[1] / "licenses"
        selected = (notices / "zig-0.17.1-manyan-mingw-selected.txt").read_text()
        for replay in (b"original", b"modified"):
            with self.subTest(replay=replay), tempfile.TemporaryDirectory() as tmp:
                root = pathlib.Path(tmp)
                (root / "manyan.c").write_bytes(source)
                evidence = root / "audit/x64"

                def link(cmd, *, cwd, **kwargs):
                    if cmd[3] == "cc":
                        (cwd / exe).write_bytes(b"original")
                        return subprocess.CompletedProcess(cmd, 0, driver)
                    self.assertEqual(cmd[3], "lld-link")
                    self.assertIn("/map:" + str(evidence / "link.map"), cmd)
                    self.assertIn("-OUT:audit-relink.exe", cmd)
                    (cwd / "audit-relink.exe").write_bytes(replay)
                    (evidence / "link.map").write_bytes(link_map)
                    self.assertIn("/lldmap:" + str(evidence / "link.lldmap"), cmd)
                    (evidence / "link.lldmap").write_bytes(b"table")
                    return subprocess.CompletedProcess(cmd, 0, trace)

                wheel = SimpleNamespace(submodule_search_locations=[str(root)])
                archive_code = Mock()
                archive_data = Mock()
                direct = Mock()
                source_data = Mock()
                with (patch.object(builder, "MANIFEST", manifest),
                      patch.object(builder, "verify") as verify,
                      patch.object(subprocess, "run", side_effect=link),
                      patch.object(subprocess, "check_output", return_value="0.17.1"),
                      patch.object(importlib.util, "find_spec", return_value=wheel),
                      patch.object(audit, "check_inventory", return_value=members) as inventory,
                      patch.object(audit, "selected_source_notices", return_value=selected) as notice,
                      patch.multiple(audit.manyan_zig_text, data_inputs=Mock(return_value={}),
                                     verify_archive_code=archive_code, verify_archive_data=archive_data),
                      patch.object(audit.manyan_zig_text, "initialized_rows", return_value=[]) as rows,
                      patch.object(audit.manyan_zig_text, "summarize_data", return_value=audit.INVENTORY["initializedData"]["x64"]),
                      patch.multiple(audit, verify_direct_inputs=direct, verify_source_data=source_data),
                      patch.object(audit.manyan_zig_text, "observe_mingw", return_value=audit.INVENTORY["mingwText"]["x64"]),
                      patch.object(audit.manyan_zig_text, "observe", return_value=audit.INVENTORY["zigText"]["x64"]),
                      patch.object(audit, "verify_math_tables") as math,
                      patch.object(audit, "verify_x64_runtime_data") as halves,
                      patch.object(audit, "verify_initenv") as initenv,
                      patch.object(audit, "check_runtime_evidence", return_value=runtime) as checked):
                    if replay != b"original":
                        with self.assertRaisesRegex(RuntimeError, "relink differs"):
                            builder.build(target, root, root, audit_dir=root / "audit")
                        self.assertFalse((evidence / "selected.json").exists())
                        self.assertFalse((root / "out.exe").exists())
                        continue
                    builder.build(target, root, root, audit_dir=root / "audit")
                    self.assertEqual([(call.args[0].name, call.args[1]) for call in verify.call_args_list],
                                     [(name, target) for name in (exe, "audit-relink.exe", exe, "out.exe")])
                    inventory.assert_called_once_with(trace.decode(), "x64", root / "lib")
                    notice.assert_called_once_with(root / "lib")
                    halves.assert_called_once()
                    math.assert_called_once_with(root / "lib", "x64", b"original", link_map.decode())
                    initenv.assert_called_once_with(b"original", "x64", link_map.decode())
                    archive_code.assert_called_once_with(b"original", "x64", b"table", {}, {})
                    rows.assert_called_once_with(b"original", b"table", {})
                    archive_data.assert_called_once_with(b"original", "x64", [], {})
                    work = verify.call_args_list[0].args[0].parent
                    direct.assert_called_once_with(b"original", "x64", b"table", [], {}, work, link_map.decode())
                    source_data.assert_called_once_with(root / "lib", "x64", [], b"original")
                    checked.assert_called_once_with(root / "lib", "x64", link_map.decode(), notices)
                self.assertEqual((root / "out.exe").read_bytes(), b"original")
                self.assertEqual((evidence / "driver.log").read_bytes(), driver)
                self.assertEqual((evidence / "link.trace").read_bytes(), trace)
                self.assertEqual(json.loads((evidence / "runtime-symbols.json").read_text()), {
                    "crt2.obj": ["mainCRTStartup"], "zigc:zigc_zcu.obj": [], "compiler_rt:compiler_rt_zcu.obj": [],
                })
                self.assertEqual(json.loads((evidence / "selected.json").read_text()), {
                    "binarySha256": hashlib.sha256(b"original").hexdigest(),
                    "initializedData": audit.INVENTORY["initializedData"]["x64"],
                    "lldMapSha256": hashlib.sha256(b"table").hexdigest(),
                    "mapSha256": hashlib.sha256(link_map).hexdigest(), "traceSha256": hashlib.sha256(trace).hexdigest(),
                    "selectedStaticMembers": members, "runtimeMapSymbols": runtime,
                    "gdtoa": audit.INVENTORY["gdtoa"]["x64"],
                    "mingwText": audit.INVENTORY["mingwText"]["x64"],
                    "zigText": audit.INVENTORY["zigText"]["x64"],
                })

    def test_replay_failure_preserves_driver_and_linker_output(self):
        driver = 'lld-link -BREPRO -OUT:manyan.exe cache/manyan.obj cache/manyan-std.obj cache/crt2.obj libmingw32.lib'
        error = subprocess.CalledProcessError(1, ["lld-link"], output=b"real replay error")
        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(audit.subprocess, "check_output", return_value=audit.INVENTORY["zigVersion"]), \
                patch.object(audit.subprocess, "run", side_effect=error):
            root = pathlib.Path(tmp)
            evidence = root / "out/x64"
            evidence.mkdir(parents=True)
            (evidence / "driver.log").write_bytes(driver.encode("utf-8"))
            with self.assertRaises(subprocess.CalledProcessError):
                audit.audit_link(driver, root, "manyan.exe", {"arch": "x86_64"}, root / "out", None)
            self.assertEqual((evidence / "driver.log").read_text(), driver)
            self.assertEqual((evidence / "link.trace").read_bytes(), b"real replay error")

    def test_original_driver_failure_is_preserved_for_each_architecture(self):
        failed = subprocess.CalledProcessError(1, ["zig"], output=b"original linker error")
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for arch, subdir in [("x86_64", "x64"), ("aarch64", "arm64")]:
                with patch.object(audit.subprocess, "run", side_effect=failed):
                    with self.assertRaises(subprocess.CalledProcessError):
                        audit.capture_original_driver(["zig", "cc"], root, {"arch": arch}, root / "audit")
                self.assertEqual((root / "audit" / subdir / "driver.log").read_bytes(), failed.stdout)
            with patch.object(audit.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, b"ok")):
                self.assertEqual(audit.capture_original_driver(["zig"], root, {"arch": "x86_64"}, root / "success"), "ok")
            self.assertEqual((root / "success/x64/driver.log").read_bytes(), b"ok")

    def test_only_observed_anonymous_namespace_bits_are_normalized(self):
        one = "0002:0002cc70 __anon_268439768 000000014018dc70 compiler_rt:compiler_rt_zcu.obj"
        two = one.replace("268439768", "536875224")
        self.assertEqual(audit.runtime_map_fingerprint(one), audit.runtime_map_fingerprint(two))
        self.assertNotEqual(audit.runtime_map_symbols(one), audit.runtime_map_symbols(two))
        for wrong in [
            two.replace("536875224", "536875225"),
            two.replace("0002cc70", "0002cc71"),
            two.replace("000000014018dc70", "000000014018dc71"),
            two.replace("compiler_rt:compiler_rt_zcu.obj", "crt2.obj"),
            two + "\n" + two,
            two.replace("__anon_536875224", "other_536875224"),
        ]:
            self.assertNotEqual(audit.runtime_map_fingerprint(one), audit.runtime_map_fingerprint(wrong), wrong)
        for obj in ("crt2.obj", "zigc:zigc_zcu.obj"):
            left = one.replace("compiler_rt:compiler_rt_zcu.obj", obj)
            right = two.replace("compiler_rt:compiler_rt_zcu.obj", obj)
            self.assertNotEqual(audit.runtime_map_fingerprint(left), audit.runtime_map_fingerprint(right))
        with self.assertRaises(RuntimeError):
            audit.runtime_map_fingerprint(one.replace("268439768", str(2**32)))

    def test_uniform_namespace_relabeling_preserves_pinned_records(self):
        # Two distinct observed x64 records. All low ordinals, addresses and
        # multiplicity are independent of the high namespace.
        def map_for(first, second):
            return "\n".join([
                f"0002:0002cc70 __anon_{first} 000000014018dc70 compiler_rt:compiler_rt_zcu.obj",
                f"0002:0002d100 __anon_{second} 000000014018e100 compiler_rt:compiler_rt_zcu.obj",
            ])

        baseline = map_for(268439768, 268441156)
        for variant in (map_for(536875224, 536876612), map_for(469766360, 469767748)):
            self.assertEqual(audit.runtime_map_fingerprint(baseline), audit.runtime_map_fingerprint(variant))
        with self.assertRaisesRegex(RuntimeError, "Nonuniform"):
            audit.runtime_map_fingerprint(map_for(469766360, 268441156))
        self.assertNotEqual(audit.runtime_map_fingerprint(baseline),
                            audit.runtime_map_fingerprint(map_for(469766361, 469767748)))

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
            "/verbose", "/map:/tmp/map", "/lldmap:/tmp/map.lldmap", "-BREPRO", "-OUT:relink.exe", "cache path/manyan.obj",
            "cache/manyan-std.obj", "cache/crt2.obj", "libmingw32.lib",
        ])
        for switch in ("-out:", "-oUt:"):
            varied = driver.replace("-OUT:", switch)
            self.assertEqual(audit.relink_arguments(varied, "manyan.exe", "relink.exe", "/tmp/map"),
                             audit.relink_arguments(driver, "manyan.exe", "relink.exe", "/tmp/map"))
        for wrong in [driver + "\n" + driver, driver.replace("manyan.exe", "wrong.exe"),
                      driver.replace("manyan.exe", "MANYAN.EXE"), driver + " -out:other.exe",
                      driver + " -OUT:other.exe", driver + " cache/extra.obj", driver + " cache/crt2.obj"]:
            with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                audit.relink_arguments(wrong, "manyan.exe", "relink.exe", "/tmp/map")


if __name__ == "__main__":
    unittest.main()
