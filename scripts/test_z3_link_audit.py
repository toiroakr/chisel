import copy
import hashlib
import io
import tarfile
import json
import pathlib
import struct
import tempfile
import unittest
import uuid
from unittest.mock import patch

import pe_runtime
import z3_link_audit as audit


# Independently observed in both exact candidate archives from run 51437937201.
REVIEWED_LIBRARIES = set("""
advapi32.lib api-ms-win-crt-conio-l1-1-0.lib api-ms-win-crt-convert-l1-1-0.lib api-ms-win-crt-environment-l1-1-0.lib
api-ms-win-crt-filesystem-l1-1-0.lib api-ms-win-crt-heap-l1-1-0.lib api-ms-win-crt-locale-l1-1-0.lib
api-ms-win-crt-math-l1-1-0.lib api-ms-win-crt-multibyte-l1-1-0.lib api-ms-win-crt-private-l1-1-0.lib
api-ms-win-crt-process-l1-1-0.lib api-ms-win-crt-runtime-l1-1-0.lib api-ms-win-crt-stdio-l1-1-0.lib
api-ms-win-crt-string-l1-1-0.lib api-ms-win-crt-time-l1-1-0.lib api-ms-win-crt-utility-l1-1-0.lib
c++.lib c++abi.lib comdlg32.lib compiler_rt.lib dbghelp.lib gdi32.lib kernel32.lib libmingw32.lib
ntdll.lib ole32.lib oleaut32.lib shell32.lib unwind.lib user32.lib winspool.lib zigc.lib
""".split())


def driver():
    objects = [f"src/lib/object-{n}.cpp.obj" for n in range(904)] + ["/cache/crt2.obj"]
    libs = sorted(REVIEWED_LIBRARIES)
    return ("lld-link -MACHINE:X64 -OUT:z3.exe -IMPLIB:libz3.dll.a "
            "-lldmingw -ERRORLIMIT:0 -NOLOGO -VERSION:0.0 -MLLVM:-float-abi=hard "
            "-STACK:8388608 -BASE:5368709120 -BUILD-ID:NO -BREPRO "
            "-ALTERNATENAME:__image_base__=__ImageBase " + " ".join(objects + libs))


class ArchiveInventory(unittest.TestCase):
    def test_header_variants_share_every_other_object_including_duplicates(self):
        shared = [["libmingw32:misc.obj", 2, "a" * 64], ["libmingw32:misc.obj", 3, "b" * 64]]
        original = [["libmingw32:uuid.obj", 4, "c" * 64]]
        combined = [["libmingw32:uuid.obj", 5, "d" * 64]]

        def pin(rows):
            return {"count": len(rows), "sha256": audit.canonical_sha256(rows)}

        pins = {"shared": pin(shared), "original": pin(original), "combined": pin(combined)}
        selected = {"libmingw32:misc.obj"}
        with patch.object(audit, "HEADER_OBJECTS", {"libmingw32:uuid.obj"}):
            for variant, rows, other in (("original", original, combined), ("combined", combined, original)):
                self.assertEqual(audit.verify_archive_inventory(shared + rows, selected, variant, pins), {
                    "variant": variant, "shared": pin(shared), "headerObjects": pin(rows),
                })
                for bad in (shared, shared + other, shared + rows + rows, shared[1:] + rows,
                            [shared[0], shared[0], *rows], [*shared, ["libmingw32:other.obj", 4, "c" * 64]]):
                    with self.subTest(variant=variant, bad=bad), self.assertRaises(RuntimeError):
                        audit.verify_archive_inventory(bad, selected, variant, pins)
                with self.assertRaisesRegex(RuntimeError, "selected"):
                    audit.verify_archive_inventory(shared + rows, selected | audit.HEADER_OBJECTS, variant, pins)
                with self.assertRaises(RuntimeError):
                    audit.verify_archive_inventory(shared + rows, selected, "shared", pins)


class SourceObjects(unittest.TestCase):
    def test_source_objects_bind_path_order_and_content_separately_from_startup(self):
        rows = [{"path": f"src/lib/{n}.cpp.obj", "sha256": f"{n:064x}"} for n in range(904)]
        crt = {"path": "/cache/crt2.obj", "sha256": "f" * 64}
        expected = {"count": len(rows), "sha256": pe_runtime.canonical_sha256(rows)}
        self.assertEqual(audit.verify_source_objects(rows + [crt], expected), expected)
        for changed in (rows[:-1], rows[::-1], [rows[0], *rows[:-1]],
                        [dict(rows[0], path="src/other.cpp.obj"), *rows[1:]],
                        [dict(rows[0], sha256="a" * 64), *rows[1:]]):
            with self.assertRaisesRegex(RuntimeError, "source objects"):
                audit.verify_source_objects(changed + [crt], expected)


class ContextSave(unittest.TestCase):
    def setUp(self):
        self.image = bytes(12) + b"body"
        self.rows = [["unwind:UnwindRegistersSave.obj", name, 1, ".text", 0, 20, 12]
                     for name in ("__unw_getcontext", "unw_getcontext")]
        self.locate = self.enterContext(patch.object(audit, "interval_locator")).return_value
        self.locate.return_value = 12

    def test_aliases_share_one_executable_interval(self):
        record = audit.match_context(self.rows[::-1], self.image, b"body")
        self.locate.assert_called_once_with(20, 4, True)
        self.assertEqual(record, {"rva": 20, "offset": 12, "bytes": 4,
                                  "sha256": hashlib.sha256(b"body").hexdigest()})

    def test_rejects_missing_duplicate_and_mismatched_labels(self):
        for rows in (self.rows[:1], self.rows * 2, [self.rows[0]] * 2):
            with self.assertRaises(RuntimeError):
                audit.match_context(rows, self.image, b"body")
        for field, value in ((0, "other"), (3, ".data"), (5, 21), (6, 11)):
            rows = copy.deepcopy(self.rows)
            rows[1][field] = value
            with self.assertRaises(RuntimeError):
                audit.match_context(rows, self.image, b"body")

    def test_rejects_non_unique_or_displaced_bytes(self):
        for image in (self.image + b"body", self.image[:-1], b"x" + self.image):
            with self.assertRaises(RuntimeError):
                audit.match_context(self.rows, image, b"body")
        self.locate.return_value = 11
        with self.assertRaises(RuntimeError):
            audit.match_context(self.rows, self.image, b"body")

    def test_rejects_changed_header_before_assembly(self):
        root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "libunwind/src").mkdir(parents=True)
        (root / "libunwind/src/assembly.h").write_bytes(b"changed")
        with patch.object(audit.subprocess, "run") as run:
            with self.assertRaisesRegex(RuntimeError, "assembly.h"):
                audit.assemble_context("arm64", root, root)
            run.assert_not_called()


class StackProbe(unittest.TestCase):
    def setUp(self):
        self.symbols = [{"rva": 20, "offset": 12, "labels": ["___chkstk_ms"], "unwind": None}]
        self.image = bytes(12) + b"body"
        self.arm = [{"rva": 16, "offset": 8, "labels": ["__chkstk"], "unwind": None}, *self.symbols]
        self.branch = bytes(8) + bytes.fromhex("01000014") + b"body"

    def test_rejects_changed_source_before_invoking_the_assembler(self):
        root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "compiler_rt").mkdir()
        (root / "compiler_rt/stack_probe.zig").write_text("unexpected")
        with patch.object(audit.subprocess, "run") as run:
            with self.assertRaisesRegex(RuntimeError, "source"):
                audit.assemble_probe("x64", root, root)
            run.assert_not_called()

    def test_requires_the_exact_assembled_body_at_the_mapped_offset(self):
        record = audit.match_probe("x64", self.symbols, self.image, b"body")
        self.assertEqual((record["rva"], record["bytes"]), (20, 4))
        for binary in (self.image[:-1], self.image + b"body", b"x" + self.image):
            with self.assertRaisesRegex(RuntimeError, "body"):
                audit.match_probe("x64", self.symbols, binary, b"body")

    def test_requires_the_arm_branch_to_the_same_body(self):
        self.assertEqual(audit.match_probe("arm64", self.arm, self.branch, b"body")["branchRva"], 16)
        for entry, binary in ((dict(self.arm[0], rva=12), self.branch),
                              (dict(self.arm[0], offset=12), self.branch),
                              (self.arm[0], self.image)):
            with self.assertRaisesRegex(RuntimeError, "branch"):
                audit.match_probe("arm64", [entry, *self.symbols], binary, b"body")

    def test_rejects_unexpected_or_missing_unbounded_labels(self):
        for rows in ([], self.arm, self.symbols * 2, [dict(self.symbols[0], unwind={"endRva": 24})]):
            with self.assertRaisesRegex(RuntimeError, "labels"):
                audit.match_probe("x64", rows, self.image, b"body")

    def test_rejects_wrong_machine_relocations_and_truncated_sections(self):
        header = bytearray(60)
        struct.pack_into("<HH", header, 0, 0x8664, 1)
        header[20:25] = b".text"
        struct.pack_into("<II", header, 36, 4, 60)
        obj = header + b"body"
        self.assertEqual(audit.assembly_text("x64", obj), b"body")
        for offset in (0, 20, 36, 40, 52):
            altered = obj.copy()
            altered[offset] ^= 1
            with self.assertRaisesRegex(RuntimeError, "COFF"):
                audit.assembly_text("x64", altered)
        for bad in (b"", obj[:59], obj[:-1]):
            with self.assertRaisesRegex(RuntimeError, "COFF"):
                audit.assembly_text("x64", bad)


class CompilerRuntime(unittest.TestCase):
    def setUp(self):
        self.root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.pins = {}
        (self.root / "compiler_rt").mkdir()
        for name, data in (("ceil", '.name = "ceilf",'), ("udivmod", "pub fn udivmod(")):
            source = f"compiler_rt/{name}.zig"
            (self.root / source).write_text(data)
            self.pins[source] = {"sha256": audit.digest(self.root / source)}
        self.rows = [self.row("ceilf"), self.row(".weak.ceilf.default.___chkstk"),
                     self.row("compiler_rt.udivmod.udivmod__anon_33", 200)]

    @staticmethod
    def row(symbol, rva=100):
        return ["compiler_rt:compiler_rt_zcu.obj", symbol, 1, ".text", rva - 90, rva, rva + 20]

    def report(self):
        return audit.compiler_rt_sources(self.rows, [[100, 104, 120, "a" * 64, []]], self.root, self.pins)

    def test_pairs_weak_aliases_and_leaves_unmatched_bounds_unknown(self):
        first, second = self.report()
        self.assertEqual(first["source"], "compiler_rt/ceil.zig")
        self.assertEqual(first["unwind"], {"endRva": 104, "sha256": "a" * 64})
        self.assertEqual(second["source"], "compiler_rt/udivmod.zig")
        self.assertIsNone(second["unwind"])

    def test_rejects_unmapped_duplicate_or_unpaired_labels(self):
        for index, name in [(0, "unknown"), (1, ".weak.ceil.default.___chkstk"),
                            (2, "compiler_rt.unreviewed.function"), (2, "ceilf")]:
            with self.subTest(name=name), patch.object(self, "rows", self.rows.copy()):
                self.rows[index] = self.row(name)
                with self.assertRaises(RuntimeError):
                    self.report()
        self.rows[1] = self.row(".weak.ceilf.default.___chkstk", 300)
        with self.assertRaises(RuntimeError):
            self.report()

    def test_rejects_missing_or_mismatched_source(self):
        path = "compiler_rt/ceil.zig"
        for pins in [{}, {path: {"sha256": "0" * 64}}]:
            with patch.object(self, "pins", pins), self.assertRaises(RuntimeError):
                self.report()
        (self.root / path).write_text('.name = "ceil",')
        self.pins[path]["sha256"] = audit.digest(self.root / path)
        with self.assertRaises(RuntimeError):
            self.report()


class X64HalfTests(unittest.TestCase):
    def setUp(self):
        self.obj = bytearray(0x348de)
        self.binary = bytearray(0x2100)
        for off in (0x103bf + 0x1110, 0x348ce):
            struct.pack_into("<dd", self.obj, off, 0.5, -0.5)
        self.binary[:5840] = self.obj[0x103bf:0x103bf + 5840]
        self.binary[0x1800:0x1810] = self.obj[0x348ce:]
        struct.pack_into("<3si", self.binary, 0x2000 + 0x6c, b"\x48\x8d\x0d", 0x1800 - 0x2073)
        member = "compiler_rt:compiler_rt_zcu.obj"
        self.text = [{"member": member, "section": ".text$exp", "offset": 0x2000,
                      "rva": 0x3000, "bytes": 378, "labels": [[0x3000, "exp"]]}]
        self.data = [{"member": member, "section": ".rdata", "offset": 0, "rva": 0x1000,
                      "bytes": 5840, "labels": []},
                     {"member": member, "section": ".rdata", "offset": 0x1800, "rva": 0x2800,
                      "bytes": 16, "labels": [[0x2800, "__unnamed_5"]]}]
        self.pin = hashlib.sha256(self.obj).hexdigest()

    def check(self):
        with patch.object(audit, "X64_COMPILER_OBJECT_SHA256", self.pin):
            return audit.x64_half_sites(self.binary, self.data, self.text, self.obj)

    def test_mapped_copies_and_exp_reference(self):
        result = self.check()
        self.assertEqual((result["poolOffset"], result["expOffset"]), (0x1110, 0x1800))
        for pos in (0, 0x1110, 0x1808, 0x206c, 0x206f):
            self.binary[pos] ^= 1
            with self.subTest(pos=pos), self.assertRaises(RuntimeError):
                self.check()
            self.binary[pos] ^= 1

    def test_rejects_changed_object_or_attribution(self):
        self.obj[0x2b9fd] ^= 1
        with self.assertRaisesRegex(RuntimeError, "object"):
            self.check()
        self.obj[0x2b9fd] ^= 1
        self.text.append({**self.text[0], "section": ".text$round"})
        with self.assertRaisesRegex(RuntimeError, "round"):
            self.check()
        self.text.pop()
        self.data[0]["member"] = "other"
        with self.assertRaises(RuntimeError):
            self.check()


class CompilerDataTest(unittest.TestCase):
    def test_exact_arrays_require_the_reviewed_contribution(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "compiler_rt").mkdir()
            verified = {}
            inputs = []
            binary = bytearray()
            for module, name, kind, size, literal, encoded in (
                ("rem_pio2_large", "init_jk", "i32", 4, "3", struct.pack("<i", 3)),
                ("rem_pio2_large", "ipio2", "i32", 690, "0x123", struct.pack("<i", 291)),
                ("rem_pio2_large", "PIo2", "f64", 8, "1.25e-1", struct.pack("<d", 0.125)),
                ("exp", "half", "f64", 2, "-0.5", struct.pack("<d", -0.5)),
                ("exp2", "exp2dt", "f64", 512, "-0x1.8p-2", struct.pack("<d", -0.375)),
            ):
                path = f"compiler_rt/{module}.zig"
                with (root / path).open("a") as f:
                    f.write(f"const {name} = [_]{kind}{{ // 0, 1\n" + (literal + ", ") * size + "};\n")
                verified[path] = {"sha256": audit.digest(root / path)}
                offset = len(binary)
                inputs.append({"member": "compiler_rt:compiler_rt_zcu.obj", "section": ".rdata",
                               "rva": offset + 4096, "labels": [[offset + 4096, f"__unnamed_{len(inputs)}"]],
                               "offset": offset, "bytes": len(encoded) * size})
                binary.extend(encoded * size)

            def compare():
                return audit.match_compiler_data(binary, inputs, root, verified)

            records = compare()
            self.assertEqual([r["bytes"] for r in records], [16, 2760, 64, 16, 4096])
            self.assertEqual(records[-1]["array"], "exp2dt")
            binary.extend(binary)
            for item in inputs:
                start = item["offset"]
                binary[start] ^= 1
                with self.assertRaises(RuntimeError):
                    compare()
                binary[start] ^= 1
            for key, value in (("bytes", 17), ("labels", []), ("labels", [[4097, "__unnamed_2"]])):
                with patch.dict(inputs[0], {key: value}), self.assertRaises(RuntimeError):
                    compare()
            with patch.dict(verified, {}, clear=True), self.assertRaises(RuntimeError):
                compare()


class RyuDataTest(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = pathlib.Path(work.name)
        self.header = self.root / "libcxx/src/include/ryu/d2fixed_full_table.h"
        self.header.parent.mkdir(parents=True)
        self.binary = bytearray(32)
        self.sections = []
        declarations = []
        for name, bits, count in (("__POW10_OFFSET", 16, 64), ("__POW10_SPLIT", 64, 3672),
                                  ("__POW10_OFFSET_2", 16, 69), ("__MIN_BLOCK_2", 8, 69),
                                  ("__POW10_SPLIT_2", 64, 9399)):
            value = (1 << bits) - 2
            literal = f"{value}u"
            items = (["{ " + ", ".join([literal] * 3) + " }"] * (count // 3)
                     if bits == 64 else [str(value)] * count)
            dimensions = f"[{count // 3}][3]" if bits == 64 else f"[{count}]"
            declarations.append(f"inline constexpr uint{bits}_t {name}{dimensions} = {{\n" +
                                ",\n".join(items) + "\n};\n")
            data = value.to_bytes(bits // 8, "little") * count
            label = f"_ZNSt3__1{len(name)}{name}E"
            start = len(self.binary)
            self.sections.append({"member": "c++:d2fixed.obj", "section": ".rdata$" + label,
                                  "labels": [[4096 + start, label]], "rva": 4096 + start,
                                  "offset": start, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()})
            self.binary.extend(data)
        self.header.write_bytes("".join(declarations).encode())
        pin = patch.object(audit, "RYU_HEADER_SHA256", audit.digest(self.header))
        pin.start()
        self.addCleanup(pin.stop)

    def match(self):
        return audit.match_ryu_data(self.binary, self.sections, self.root)

    def test_matches_all_five_arrays_to_complete_input_sections(self):
        result = self.match()
        self.assertEqual(result["sourceSha256"], audit.digest(self.header))
        self.assertEqual([r["bytes"] for r in result["tables"]], [128, 29376, 138, 69, 75192])
        self.assertEqual(result["tables"][-1]["sha256"], self.sections[-1]["sha256"])

    def test_rejects_changed_header_or_last_byte(self):
        self.binary[-1] ^= 1
        with self.assertRaises(RuntimeError):
            self.match()
        self.binary[-1] ^= 1
        self.header.write_bytes(self.header.read_bytes() + b" ")
        with self.assertRaises(RuntimeError):
            self.match()

    def test_rejects_ambiguous_or_misassigned_sections(self):
        self.sections.append(self.sections[0])
        with self.assertRaises(RuntimeError):
            self.match()
        self.sections.pop()
        for key, change in (("labels", []), ("member", "c++:other.obj"), ("bytes", 127),
                            ("offset", None), ("sha256", "0" * 64)):
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                with patch.dict(self.sections[0], {key: change}):
                    self.match()


class MingwDataTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = pathlib.Path(folder.name)
        self.binary = bytearray(1024)
        self.inputs = []
        self.verified = {}
        self.mapped = {}

        def add(file, source, offset, section, content, labels):
            name = "libc/mingw/" + file
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
            self.verified[name] = {"sha256": audit.digest(path)}
            self.mapped[f"libmingw32.lib/{path.stem}.obj"] = name
            self.binary[offset:offset+len(content)] = content
            self.inputs.append({"member": f"libmingw32:{path.stem}.obj", "section": section,
                                "offset": offset, "rva": offset+4096, "bytes": len(content),
                                "labels": [[4096+offset+i, label] for i, label in labels]})

        add("gdtoa/hd_init.c", "#else\nunsigned char hexdig[256] = {" +
            ",".join(map(str, range(256))) + "};\n#endif", 0, ".data", bytes(range(256)), [(0, "__hexdig_D2A")])
        add("crt/merr.c", '"a" "b" "c" "d" "e" "f" "g" "h\\n"', 256, ".rdata",
            b"a\0b\0c\0d\0e\0f\0g\0h\n\0tail", [])
        add("gdtoa/misc.c", "static int p05[3] = {5,25,125};\n"
            "const double bigtens[] = {1e16,1e32,1e64,1e128,1e256};\n"
            "const double tinytens[] = {1e-16,1e-32,1e-64,1e-128,1e-256};\n"
            "const double tens[] = {" + ",".join(f"1e{i}" for i in range(23)) + "};", 320, ".rdata",
            struct.pack("<8x3i4x33d", 5, 25, 125, 1e16, 1e32, 1e64, 1e128, 1e256,
                        1e-16, 1e-32, 1e-64, 1e-128, 1e-256, *(float(10**i) for i in range(23))),
            [(8, "__pow5mult_D2A.p05"), (24, "__bigtens_D2A"), (64, "__tinytens_D2A"), (104, "__tens_D2A")])

        add("gdtoa/strtodg.c", "static const int fivesbits[] = {" + ",".join(map(str, range(23))) + "};",
            624, ".rdata", struct.pack("<4x23i", *range(23)), [(4, "fivesbits")])
        add("gdtoa/g__fmt.c", 'static char Hexdig[16] = "0123456789abcdef";', 728, ".rdata",
            b"0123456789abcdef", [(0, "__add_nanbits_D2A.Hexdig")])

    def math_fixture(self):
        header = self.root / "libc/include/any-windows-any/math.h"
        header.parent.mkdir(parents=True)
        header.write_text("#define _D 1\n#define _S 2\n#define _O 3\n"
                          "#define _U 4\n#define _T 5\n#define _P 6\n")
        source = "libc/mingw/crt/merr.c"
        path = self.root / source
        path.write_text("".join(f'case _{name}: type = "{name}";\n' for name in "DSOPTU") +
                        'default: type = "?";\nfprintf(stderr, "fmt");')
        self.verified[source]["sha256"] = audit.digest(path)
        self.inputs[1]["bytes"] = 44
        self.binary[256:300] = (b"D\0S\0O\0P\0T\0U\0?\0fmt\0\0\0" +
                                struct.pack("<6i", -20, -18, -16, -10, -12, -14))
        return header

    def math_data(self):
        return audit.match_math_errors(self.binary, self.inputs, self.root, self.verified, self.mapped)

    def test_error_numbers_select_messages_in_header_order(self):
        header = self.math_fixture()
        with patch.object(audit, "MATH_HEADER_SHA256", audit.digest(header)):
            row = self.math_data()
            self.assertEqual((row["offset"], row["bytes"], row["tableOffset"]), (256, 44, 276))
            self.assertEqual(row["messageOffsets"], [0, 2, 4, 10, 8, 6])
            self.assertEqual(row["headerSha256"], audit.digest(header))
            self.assertEqual(row["sha256"], hashlib.sha256(self.binary[256:300]).hexdigest())

    def test_error_table_requires_exact_messages_padding_offsets_and_contribution(self):
        header = self.math_fixture()
        with patch.object(audit, "MATH_HEADER_SHA256", audit.digest(header)):
            for pos in (256, 273, 274, 275, 276, 288, 299):
                with self.subTest(pos=pos), self.assertRaises(RuntimeError):
                    with patch.object(self, "binary", self.binary.copy()):
                        self.binary[pos] ^= 1
                        self.math_data()
            for size in (43, 45):
                with patch.dict(self.inputs[1], {"bytes": size}), self.assertRaises(RuntimeError):
                    self.math_data()
            header.write_text("unreviewed")
            with self.assertRaises(RuntimeError):
                self.math_data()
        header.write_text("#define _D 1\n" * 6)
        with patch.object(audit, "MATH_HEADER_SHA256", audit.digest(header)), self.assertRaises(RuntimeError):
            self.math_data()

    def gdtoa(self, arch):
        return audit.match_gdtoa_tables(self.binary, self.inputs, self.root, self.verified, self.mapped, arch)

    def test_gdtoa_constants_in_the_mapped_target_members(self):
        self.assertEqual([(row["offset"], row["bytes"]) for row in self.gdtoa("x64")], [(628, 92), (728, 16)])
        self.inputs.pop()
        del self.mapped["libmingw32.lib/g__fmt.obj"]
        self.assertEqual([(row["offset"], row["bytes"]) for row in self.gdtoa("arm64")], [(628, 92)])
        with self.assertRaises(RuntimeError):
            self.gdtoa("x64")

    def test_gdtoa_requires_the_reviewed_layout_and_source(self):
        with self.assertRaises(RuntimeError):
            self.gdtoa("arm64")
        for offset in (628, 719, 728, 743):
            with self.subTest(offset=offset), self.assertRaises(RuntimeError):
                self.binary[offset] ^= 1
                try:
                    self.gdtoa("x64")
                finally:
                    self.binary[offset] ^= 1
        for change in ({"labels": []}, {"bytes": 95}, {"labels": [[4720, "fivesbits"]]}):
            with patch.dict(self.inputs[-2], change), self.assertRaises(RuntimeError):
                self.gdtoa("x64")
        (self.root / "libc/mingw/gdtoa/g__fmt.c").write_text("unreviewed")
        with self.assertRaises(RuntimeError):
            self.gdtoa("x64")

    def match(self):
        return audit.match_mingw_data(self.binary, self.inputs, self.root, self.verified, self.mapped)

    def test_labeled_tables_and_unlabeled_messages(self):
        rows = self.match()
        self.assertEqual([(r["offset"], r["bytes"]) for r in rows],
                         [(0, 256), (256, 17), (328, 12), (344, 40), (384, 40), (424, 184)])
        for row in rows:
            self.assertEqual(row["rva"], 4096 + row["offset"])
            self.assertEqual(row["sourceSha256"], self.verified[row["source"]]["sha256"])
        for offset in (255, 272, 328, 383, 384, 607):
            with self.subTest(offset=offset), self.assertRaises(RuntimeError):
                self.binary[offset] ^= 1
                try:
                    self.match()
                finally:
                    self.binary[offset] ^= 1

    def test_rejects_missing_ambiguous_or_short_contributions(self):
        for key, value in (("bytes", 287), ("offset", None), ("labels", self.inputs[2]["labels"] * 2),
                           ("member", "libmingw32:other.obj")):
            with patch.dict(self.inputs[2], {key: value}), self.assertRaises(RuntimeError):
                self.match()
        with patch.object(self, "inputs", self.inputs + [self.inputs[0]]), self.assertRaises(RuntimeError):
            self.match()

    def test_requires_reviewed_sources_and_member_assignment(self):
        with patch.dict(self.mapped, {"libmingw32.lib/misc.obj": "libc/mingw/crt/merr.c"}), self.assertRaises(RuntimeError):
            self.match()
        (self.root / "libc/mingw/gdtoa/misc.c").write_text("unreviewed")
        with self.assertRaises(RuntimeError):
            self.match()


class AuditTests(unittest.TestCase):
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

    def stdio_fixture(self, arch):
        binary = self.unwind_image(arch, [])
        struct.pack_into("<8sIIII12xI", binary, 368, b".data", 512, 8192, 512, 1024, 0xc0000040)
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = pathlib.Path(directory.name)
        code, data, sources, mapped = [], [], {}, {}
        for i, (kind, value) in enumerate((("printf", 36), ("scanf", 2))):
            symbol = f"__local_stdio_{kind}_options"
            name = "ucrt_" + symbol
            source = f"libc/mingw/stdio/{name}.c"
            path = root / source
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(kind)
            sources[source] = {"sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
            mapped[f"libmingw32.lib/{name}.obj"] = source
            member = "libmingw32:" + name + ".obj"
            if arch == "arm64":
                body = bytes.fromhex(("000000b0 00800091" if i else "000000b0 00400091") + " c0035fd6")
            else:
                body = bytes.fromhex("554889e5488d05 05100000 5dc3")
            pos = 16 * i
            binary[512+pos:512+pos+len(body)] = body
            struct.pack_into("<Q", binary, 1040+pos, value)
            code.append(dict(member=member, section=".text", bytes=len(body), rva=4096+pos,
                             offset=512+pos, labels=[[4096+pos, symbol]]))
            data.append(dict(member=member, section=".data", bytes=8, rva=8208+pos,
                             offset=1040+pos, labels=[[8208+pos, "options"]]))
        return binary, arch, code, data, root, sources, mapped

    def test_stdio_accessors_reference_their_own_options(self):
        for arch in ("x64", "arm64"):
            args = self.stdio_fixture(arch)
            results = audit.stdio_options(*args)
            self.assertEqual([(r["accessorRva"], r["rva"]) for r in results], [(4096, 8208), (4112, 8224)])
            for offset in (512, 519, 528, 535, 1040, 1063):
                with self.subTest(arch=arch, offset=offset), self.assertRaises(RuntimeError):
                    args[0][offset] ^= 1
                    try:
                        audit.stdio_options(*args)
                    finally:
                        args[0][offset] ^= 1

    def test_stdio_requires_exact_inputs_and_reviewed_source(self):
        args = self.stdio_fixture("arm64")
        for row, changes in ((args[2][0], ({"bytes": 16}, {"offset": 528}, {"labels": []})),
                             (args[3][0], ({"bytes": 9}, {"offset": 1056}, {"labels": [[8209, "options"]]}))):
            for change in changes:
                with patch.dict(row, change), self.assertRaises(RuntimeError):
                    audit.stdio_options(*args)
        for items in args[2:4]:
            items.append(items[0])
            with self.assertRaises(RuntimeError):
                audit.stdio_options(*args)
            items.pop()
        args[-1].clear()
        with self.assertRaises(RuntimeError):
            audit.stdio_options(*args)

    def crt_exit_image(self, arch):
        binary = self.unwind_image(arch, [])
        if arch == "arm64":
            code = bytes.fromhex("20000014 c0035fd6")
            gap = 4
        else:
            code = bytes.fromhex("554889e55de9 76000000 660f1f440000 554889e55dc3")
            gap = 16
        binary[544:544+len(code)] = code
        sections = [{"member": "crt2.obj", "section": ".text", "rva": 4096, "offset": 512,
                     "bytes": 32 + len(code), "labels": [[4128, "atexit"], [4128+gap, "__mingw_invalidParameterHandler"]]}]
        dll = "api-ms-win-crt-runtime-l1-1-0"
        return binary, sections, f"0001:000000a0 _crt_atexit 00000001400010a0 {dll}:{dll}.dll"

    def test_crt_exit_targets_the_mapped_import_and_the_handler_returns(self):
        for arch, gap in (("x64", 16), ("arm64", 4)):
            with self.subTest(arch=arch):
                binary, sections, link = self.crt_exit_image(arch)
                result = audit.crt_exit(binary, arch, sections, link)
                self.assertEqual(result["atexitRva"], 4128)
                self.assertEqual(result["handlerRva"], 4128 + gap)
                self.assertEqual(result["targetRva"], 4256)

    def test_crt_exit_rejects_changed_code_or_import(self):
        for arch, edits in (("x64", (0, 5, 6, 16, 21)), ("arm64", (0, 3, 4, 7))):
            binary, sections, link = self.crt_exit_image(arch)
            for index in edits:
                changed = bytearray(binary)
                changed[544 + index] ^= 1
                with self.subTest(arch=arch, index=index), self.assertRaises(RuntimeError):
                    audit.crt_exit(changed, arch, sections, link)
            for invalid in ("", link + "\n" + link, link.replace("runtime", "other"),
                            link.replace("000000a0", "000000a4").replace("10a0", "10a4")):
                with self.assertRaises(RuntimeError):
                    audit.crt_exit(binary, arch, sections, invalid)

    def test_crt_exit_requires_both_labels_inside_one_executable_input(self):
        binary, sections, link = self.crt_exit_image("arm64")
        row = sections[0]
        for override in (dict(offset=508), dict(bytes=39), dict(bytes=41), dict(member="fake.obj"),
                         dict(labels=row["labels"][:1]), dict(labels=row["labels"]*2),
                         dict(labels=[[4128, "atexit"], [4136, "__mingw_invalidParameterHandler"]])):
            with self.assertRaises(RuntimeError):
                audit.crt_exit(binary, "arm64", [dict(row, **override)], link)
        with self.assertRaises(RuntimeError):
            audit.crt_exit(binary, "arm64", sections*2, link)
        struct.pack_into("<I", binary, 364, 0x40000040)
        with self.assertRaises(RuntimeError):
            audit.crt_exit(binary, "arm64", sections, link)

    def test_runtime_sections_pin_labels_and_half_open_range_coverage(self):
        sections = [
            {"member": "crt2.obj", "bytes": 4, "labels": []},
            {"member": "c++:a.obj", "bytes": 16, "sha256": "a" * 64,
             "labels": [[8, "before"], [12, "start"], [12, "alias"], [16, "inside"], [20, "end"]]},
            {"member": "c++:b.obj", "bytes": 8, "labels": [[24, "next"], [28, "after"]]},
        ]
        ranges = [[12, 20], [24, 28]]
        expected = {
            "count": 3, "bytes": 28, "sha256": audit.canonical_sha256(sections),
            "byLibrary": {
                "crt2.obj": {"count": 1, "bytes": 4, "labels": 0, "textStarts": 0, "outsideRanges": 0},
                "c++": {"count": 2, "bytes": 24, "labels": 7, "textStarts": 6, "outsideRanges": 3},
            },
        }
        self.assertEqual(audit.verify_runtime_sections(sections, ranges, expected), expected)
        for change in ({"sha256": "b" * 64}, {"bytes": 12}, {"labels": [[8, "renamed"], *sections[1]["labels"][1:]]}):
            with self.subTest(change=change), self.assertRaisesRegex(RuntimeError, "Runtime input sections"):
                audit.verify_runtime_sections([sections[0], sections[1] | change, sections[2]], ranges, expected)
        with tempfile.TemporaryDirectory() as folder:
            path = pathlib.Path(folder) / "runtime-input-sections.json"
            with self.assertRaisesRegex(RuntimeError, "Runtime input sections"):
                audit.verify_runtime_sections(sections, [[12, 21], [24, 28]], expected, sections_path=path)
            self.assertEqual(json.loads(path.read_bytes()), sections)

    def test_runtime_data_separates_file_content_from_virtual_storage(self):
        binary = self.unwind_image("x64", [])
        struct.pack_into("<8sIIII12xI", binary, 368, b".data", 512, 8192, 32, 1024, 0xc0000040)
        binary[1024:1032] = b"abcdefgh"
        table = """00001008 00000004     4         foo.obj:(.text)
00002000 00000008     4         foo.obj:(.data$A)
00002008 00000008     4         foo.obj:(.data)
00002010 00000004     4         src.obj:(.data)
00002020 00000008     4         /dir/crt2.obj:(.bss)
"""
        rows = [["c++:foo.obj", "item", 2, ".data", 4, 8196, 1028],
                ["crt2.obj", "storage", 2, ".data", 32, 8224, None]]

        def collect(text, labels=rows):
            return audit.runtime_input_sections(binary, {"foo.obj": "c++:foo.obj"}, labels, text,
                                                ["src.obj", "/dir/crt2.obj"], data=True)

        sections = collect(table)
        self.assertEqual(len(sections), 3)
        split = table.replace("foo.obj:(.text)", "/other/foo.obj:(.text)")
        paths = {"foo.obj": "c++:foo.obj", "/other/foo.obj": "c++:foo.obj"}
        for data in (True, False):
            with self.assertRaisesRegex(RuntimeError, "Multiple object paths"):
                audit.runtime_input_sections(binary, paths, rows, split, ["src.obj", "/dir/crt2.obj"], data=data)
        self.assertEqual(sections[0]["sha256"], hashlib.sha256(b"abcdefgh").hexdigest())
        self.assertEqual(sections[1]["labels"], [])
        self.assertEqual(sections[2], {"member": "crt2.obj", "section": ".bss", "rva": 8224, "bytes": 8,
                                       "offset": None, "sha256": None, "labels": [[8224, "storage"]]})
        expected = {"count": 3, "fileBytes": 16, "zeroFillBytes": 8, "labels": 2,
                    "sha256": audit.canonical_sha256(sections)}
        self.assertEqual(audit.verify_runtime_data(sections, expected), expected)
        named = collect(table.replace(".bss", ".bss$state"))
        self.assertIsNone(named[2]["offset"])
        self.assertIsNone(named[2]["sha256"])
        binary[1032] ^= 1
        with self.assertRaisesRegex(RuntimeError, "Runtime data"):
            audit.verify_runtime_data(collect(table), expected)
        for changed in (table.replace(".data$A", ".rdata"), table.replace(".data$A", ".unknown"),
                        table.replace(".data$A", ".bss"), table.replace(".bss", ".data"),
                        table.replace("00002020", "000021ff"), table.replace("00002008", "00002004"),
                        table.replace("foo.obj", "other.obj"), table.replace("00002000", "00001000")):
            with self.subTest(changed=changed), self.assertRaises(RuntimeError):
                collect(changed)
        for field, value in ((0, "crt2.obj"), (6, None)):
            altered = rows[0].copy()
            altered[field] = value
            with self.assertRaises(RuntimeError):
                collect(table, [altered, rows[1]])
        struct.pack_into("<I", binary, 404, 0xe0000040)
        with self.assertRaises(RuntimeError):
            collect(table)

    def test_object_sections_include_entries_without_unwind_metadata(self):
        image = self.unwind_image("arm64", [])
        image[520:528] = b"abcdefgh"
        rows = [["crt2.obj", name, 1, ".text", n, 4096+n, 512+n]
                for name, n in [("a", 8), ("alias", 8), ("inside", 12)]]
        rows.append(["c++:foo.obj", "other", 1, ".text", 16, 4112, 528])
        table = """Address  Size     Align Out     In      Symbol
00001000 00000014  4096 .text
00001000 00000008     4         src/file.cpp.obj:(.text)
00001008 00000000     4         /dir/crt2.obj:(.text)
00001008 00000008     4         /dir/crt2.obj:(.text$a)
00001008 00000000     0                 a
00001010 00000004     4         foo.obj:(.text)
00002000 00000004  4096 .pdata
00002000 00000004     4         foo.obj:(.pdata)
"""
        paths = {"foo.obj": "c++:foo.obj"}

        def collect(text, catalog=paths, data=image):
            return audit.runtime_input_sections(data, catalog, rows, text, ["/dir/crt2.obj", "src/file.cpp.obj"])

        sections = collect(table)
        self.assertEqual(len(sections), 2)
        self.assertEqual(sections[0], {
            "member": "crt2.obj", "section": ".text$a", "rva": 4104, "bytes": 8, "offset": 520,
            "sha256": hashlib.sha256(b"abcdefgh").hexdigest(),
            "labels": [[4104, "a"], [4104, "alias"], [4108, "inside"]]})
        self.assertEqual(sections[1]["labels"], [[4112, "other"]])
        for changed in (table.replace("foo.obj", "bar.obj"), table.replace("foo.obj", "crt2.obj"),
                        table.replace("foo.obj", "src/other/foo.obj"),
                        table.replace("/dir/crt2.obj", "/other/crt2.obj"),
                        table.replace("src/file.cpp.obj:(.text)", "foo.obj:(.text"),
                        table.replace("src/file.cpp.obj", "unknown.obj"),
                        table.replace("00001010 00000004", "0000100c 00000008"),
                        table.replace("00001008 00000008", "00001008 00000004"),
                        table.replace("00001010 00000004", "00001010 00000200"),
                        table.replace("00001010 00000004", "00001010 00000000"),
                        table.replace("00001008 00000008", "00001004 0000000c")):
            with self.subTest(changed=changed), self.assertRaises(RuntimeError):
                collect(changed)
        absolute = table.replace("foo.obj", "/cache/foo.obj")
        self.assertEqual(collect(absolute, {"/cache/foo.obj": "c++:foo.obj"}), sections)
        with self.assertRaises(RuntimeError):
            collect(table, paths | {"/dir/crt2.obj": "c++:crt2.obj"})
        with self.assertRaisesRegex(RuntimeError, "Multiple object paths"):
            collect(table.replace("src/file.cpp.obj", "/cache/foo.obj"), paths | {"/cache/foo.obj": "c++:foo.obj"})
        with self.assertRaises(RuntimeError):
            collect(table, data=image[:526])

    def test_selected_payloads_include_every_matching_archive_entry(self):
        paths = {"/cache/foo.obj": "c++:foo.obj", "/other/foo.obj": "c++:foo.obj"}
        entries = [("/cache/foo.obj", b"one"), ("/other/foo.obj", b"two"), ("/cache/bar.obj", b"other")]
        expected = [["c++:foo.obj", 3, hashlib.sha256(data).hexdigest()] for data in (b"one", b"two")]
        pin = {"count": 2, "sha256": audit.canonical_sha256(sorted(expected))}

        def check(rows, archive="c++.lib"):
            with patch.object(pathlib.Path, "read_bytes", return_value=b"archive"), \
                    patch.object(audit, "coff_members", return_value=rows):
                return audit.verify_archive_payloads(paths, [pathlib.Path(archive)], pin)

        rows, inventory = check(entries[::-1])
        self.assertEqual(rows, sorted(expected))
        other = ["c++:bar.obj", 5, hashlib.sha256(b"other").hexdigest()]
        self.assertEqual(inventory, sorted([*expected, other]))
        for rows in [entries[1:], entries + entries[:1], [("/cache/foo.obj", b"two"), *entries[1:]],
                     [("/unexpected/foo.obj", b"one"), *entries[1:]]]:
            with self.subTest(rows=rows), self.assertRaises(RuntimeError):
                check(rows)
        with self.assertRaises(RuntimeError):
            check(entries, "unwind.lib")

    def test_match_selected_objects_to_exact_archive_paths(self):
        with patch.object(audit.subprocess, "check_output", return_value="/cache/foo.obj\n/other/foo.obj\nbar.obj\n"):
            self.assertEqual(audit.selected_paths({"c++:foo.obj"}, ["c++.lib"]), {
                "/cache/foo.obj": "c++:foo.obj", "/other/foo.obj": "c++:foo.obj"})
            with self.assertRaisesRegex(RuntimeError, "Missing runtime"):
                audit.selected_paths({"c++:absent.obj"}, ["c++.lib"])
        with patch.object(audit.subprocess, "check_output", return_value="foo.obj\nfoo.obj\n"):
            with self.assertRaisesRegex(RuntimeError, "Ambiguous runtime"):
                audit.selected_paths({"c++:foo.obj"}, ["c++.lib"])

    def test_unwind_intervals_match_exact_starts_and_hash_aliases_once(self):
        image = self.unwind_image("x64", [4096, 4112, 8448, 4112, 4116, 8448])
        rows = [["crt2.obj", name, 1, ".text", n, 4096+n, 512+n]
                for name, n in [("a", 0), ("b", 0), ("inside", 4), ("other", 20)]]
        summary, ranges = audit.runtime_ranges(image, "x64", rows)
        self.assertEqual(ranges, [[4096, 4112, 512, hashlib.sha256(bytes(16)).hexdigest(),
                                   [["crt2.obj", "a"], ["crt2.obj", "b"]]]])
        self.assertEqual((summary["textStarts"], summary["matchedStarts"], summary["bytes"]), (3, 1, 16))
        self.assertEqual(summary["sha256"], audit.canonical_sha256(ranges))
        image[527] = 1
        self.assertNotEqual(summary, audit.runtime_ranges(image, "x64", rows)[0])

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

    def test_direct_crt_requires_one_executable_file_backed_entry_matching_both_headers_and_map(self):
        image = bytearray(1024)
        image[:2] = b"MZ"
        struct.pack_into("<I", image, 60, 64)
        struct.pack_into("<4sHH12xH", image, 64, b"PE\0\0", 0x8664, 1, 240)
        struct.pack_into("<H14xI4xQ", image, 88, 0x20b, 4112, 0x140000000)
        struct.pack_into("<8sIIII12xI", image, 328, b".text", 768, 4096, 512, 512, 0x60000020)
        line = "0001:00000010 mainCRTStartup 0000000140001010 crt2.obj"
        entry = " entry point at   0001:00000010"
        text = line + "\n" + entry
        def check(rows, data=image):
            return audit.direct_crt_map(data, "x64", rows, "a"*64)
        result = check(text)
        self.assertEqual((result["entryRva"], result["entryFileOffset"], result["objectSha256"]),
                         (4112, 528, "a"*64))
        self.assertEqual(result["sha256"], audit.canonical_sha256([
            ["crt2.obj", "mainCRTStartup", 1, ".text", 16, 4112, 528]]))
        for change in [line, entry, text + "\n" + line, text + "\n" + entry,
                       text + "\n entry  point at 0001:00000001", text + "\n entry\tpoint at 0001:00000010",
                       text.replace("mainCRTStartup", "WinMainCRTStartup"),
                       text.replace("crt2.obj", "other.obj"), text.replace("1010", "1011"),
                       text.replace(entry, "entry point at 0002:00000010"), text + "\n? crt2.obj"]:
            with self.subTest(row=change), self.assertRaises(RuntimeError):
                check(change)
        for index, value in [(104, 4096), (364, 0x40000040), (344, 16)]:
            changed = bytearray(image)
            struct.pack_into("<I", changed, index, value)
            with self.subTest(index=index), self.assertRaises(RuntimeError):
                check(text, changed)

    def test_implementation_symbols_match_pe_offsets_and_preserve_aliases(self):
        image = bytearray(1024)
        image[:2] = b"MZ"
        struct.pack_into("<I", image, 60, 64)
        struct.pack_into("<4sHH12xH", image, 64, b"PE\0\0", 0x8664, 1, 240)
        struct.pack_into("<H22xQ", image, 88, 0x20b, 0x140000000)
        struct.pack_into("<8sIIII", image, 328, b".data", 768, 4096, 512, 512)
        members = audit.archive_members("lld-link: Loaded c++.lib(a.obj) for first\n"
                                        "lld-link: Loaded c++.lib(b.obj) for second\n"
                                        "lld-link: Loaded kernel32.lib(kernel32.dll) for ExitProcess")
        line = "0001:00000010 first 0000000140001010 c++:a.obj"
        text = "\n".join([line, line.replace("first", "alias"),
                          "0001:00000200 bss 0000000140001200 c++:a.obj",
                          "0001:00000010 ExitProcess 0000000140001010 kernel32:kernel32.dll"])
        def check(rows, data=image, arch="x64"):
            return audit.archive_map(data, arch, members, rows)
        expected = [["c++:a.obj", symbol, 1, ".data", offset, 4096 + offset, file_offset]
                    for symbol, offset, file_offset in (("alias", 16, 528), ("bss", 512, None), ("first", 16, 528))]
        self.assertEqual(check(text), {
            "rows": 3, "distinctRvas": 2, "fileBacked": {".data": 2}, "zeroFilled": {".data": 1},
            "byArchive": {"c++": 3}, "mappedMembers": 1, "unmappedMembers": ["c++:b.obj"],
            "sha256": audit.canonical_sha256(expected),
        })
        for change in ["", line.replace("a.obj", "wrong.obj"), line.replace("0001:", "0000:"),
                       line.replace("1010", "1011"), line.replace("0001:", "0002:"),
                       line.replace("00000010", "00000300").replace("1010", "1300"), line + " extra"]:
            with self.subTest(row=change), self.assertRaises(RuntimeError):
                check(change)
        with self.assertRaises(RuntimeError):
            check(text, image[:-1])
        with self.assertRaises(RuntimeError):
            check(text, arch="arm64")

    def setUp(self):
        # Synthetic fixture uses different direct paths from production.
        paths = sorted(f"src/lib/object-{n}.cpp.obj" for n in range(904))
        fingerprint = hashlib.sha256(json.dumps(paths, separators=(",", ":")).encode()).hexdigest()
        self.addCleanup(patch.stopall)
        self.assertEqual(audit.EXPECTED_SOURCE_OBJECTS_SHA256,
                         "91439b592b0c3b96e2170216360fab8f34bd07ecd8d9fe9c30611aebb25610d6")
        patch.object(audit, "EXPECTED_SOURCE_OBJECTS_SHA256", fingerprint).start()

    def test_replay_requires_all_reviewed_link_observations(self):
        members = [{"member": "source.obj"}]
        pins = {"selectedMemberCount": 1, "selectedMembersSha256": audit.canonical_sha256(members),
                "directCrt": {"rows": 3}, "archiveMap": {"rows": 7}, "runtimeRanges": {"bytes": 100}}
        with (patch.object(audit, "direct_crt_map", return_value={"rows": 3}),
              patch.object(audit, "archive_map", return_value={"rows": 7}),
              patch.object(audit, "archive_rows", return_value=(None, [])),
              patch.object(audit, "map_rows", return_value=[]),
              patch.object(audit, "runtime_ranges", return_value=({"bytes": 100}, ["range"]))):
            args = ("x64", b"binary", members, "map", "a" * 64)
            self.assertEqual(audit.verify_link_map(*args, pins),
                             (pins["directCrt"], pins["archiveMap"], pins["runtimeRanges"], ["range"]))
            for key in pins:
                with self.subTest(key=key), self.assertRaises(RuntimeError):
                    audit.verify_link_map(*args, pins | {key: None})
            with tempfile.TemporaryDirectory() as folder:
                path = pathlib.Path(folder) / "runtime-ranges.json"
                with self.assertRaisesRegex(RuntimeError, "Runtime unwind ranges"):
                    audit.verify_link_map(*args, pins | {"runtimeRanges": None}, ranges_path=path)
                self.assertEqual(json.loads(path.read_bytes()), ["range"])

    def test_cache_manifests_include_replay_inputs_even_on_failure(self):
        for fail in (True, False):
            with self.subTest(fail=fail), tempfile.TemporaryDirectory() as folder:
                root = pathlib.Path(folder)
                env = {f"ZIG_{kind}_CACHE_DIR": str(root / kind) for kind in ("GLOBAL", "LOCAL")}
                with patch.dict(audit.os.environ, env):
                    def replay():
                        with audit.capture_replay_manifests(root):
                            for cache in env.values():
                                path = pathlib.Path(cache) / "h" / "build.txt"
                                path.parent.mkdir(parents=True)
                                path.write_bytes(b"input")
                            if fail:
                                raise RuntimeError("invalid map")

                    if fail:
                        with self.assertRaisesRegex(RuntimeError, "invalid map"):
                            replay()
                    else:
                        replay()
                with tarfile.open(root / "zig-cache-manifests.tar.gz") as archive:
                    for key in env:
                        self.assertEqual(archive.extractfile(f"{key}/h/build.txt").read(), b"input")

    def test_replay_only_changes_outputs_and_diagnostics(self):
        args, objects, libs = audit.link_arguments(driver(), "x64", pathlib.Path("/tmp/link.map"))
        self.assertEqual(args[:6], ["/verbose", "/map:/tmp/link.map", "/lldmap:/tmp/link.lldmap",
                                    "-MACHINE:X64",
                                    "-OUT:audit-relink.exe", "-IMPLIB:audit-relink.lib"])
        self.assertEqual(len(objects), 905)
        self.assertEqual(set(libs), REVIEWED_LIBRARIES)
        self.assertEqual(audit.EXPECTED_LIBRARIES, REVIEWED_LIBRARIES)
        self.assertEqual(len(libs), 32)
        self.assertEqual(args[16:], objects + libs)
        self.assertEqual(args[6:16], ["-lldmingw", "-ERRORLIMIT:0", "-NOLOGO", "-VERSION:0.0",
                         "-MLLVM:-float-abi=hard", "-STACK:8388608", "-BASE:5368709120",
                         "-BUILD-ID:NO", "-BREPRO", "-ALTERNATENAME:__image_base__=__ImageBase"])

    def test_reject_changed_direct_objects_and_outputs(self):
        for changed in (driver() + " src/unexpected.cpp.obj",
                        driver().replace("src/lib/object-0.cpp.obj", "src/lib/object-1.cpp.obj"),
                        driver().replace("src/lib/object-0.cpp.obj", "src/lib/unexpected.cpp.obj"),
                        driver().replace("c++.lib", "other.lib"),
                        driver() + " -OUT:alternate.exe",
                        driver() + " @response",
                        driver() + " /DEFAULTLIB:unknown",
                        driver() + " extra.res",
                        driver() + " -BREPRO",
                        driver().replace("-STACK:8388608", "-STACK:8388609"),
                        driver().replace("-BREPRO ", ""),
                        driver().replace("-MACHINE:X64", "-MACHINE:ARM64"),
                        driver().replace("crt2.obj", "crt1.obj")):
            with self.subTest(changed=changed[-80:]), self.assertRaises(RuntimeError):
                audit.link_arguments(changed, "x64", pathlib.Path("map"))

    def test_archive_member_types_and_duplicates(self):
        trace = ("lld-link: Loaded libmingw32.lib(member.obj) for _symbol\n"
                 "lld-link: Loaded kernel32.lib(KERNEL32.dll) for __imp_Sleep\n")
        members = audit.archive_members(trace)
        self.assertEqual({r["kind"] for r in members}, {"object", "import"})
        for invalid in (trace + trace, trace + "lld-link: Loaded unexplained\n",
                        "lld-link: Loaded kernel32.lib(KERNEL32.dll) for __imp_Sleep\n"):
            with self.assertRaises(RuntimeError):
                audit.archive_members(invalid)

    def test_reviewed_production_inventory(self):
        pins = json.loads(pathlib.Path(audit.__file__).with_name("z3-link-audit-pins.json").read_text())
        self.assertEqual(pins["zigSourceCommit"], "e4cbd752c8c05f131051f8c873cff7823177d7d3")
        self.assertEqual(pins["observedRun"], 51413914248)
        self.assertEqual(len(pins["sources"]), 341)
        self.assertEqual(len(pins["runtimeSourceCandidates"]), 234)
        self.assertEqual(len(pins["zeroSizeCompilerRtTestPlaceholders"]), 66)
        self.assertEqual(len({p for a in pins["architectures"].values()
                              for p in a["mappedArchiveSources"].values()}), 107)
        for arch, count, headers, mapped in (("x64", 110, 1200, 106), ("arm64", 107, 1068, 103)):
            expected = pins["architectures"][arch]
            self.assertEqual((expected["selectedMemberCount"], expected["headerCount"],
                              len(expected["mappedArchiveSources"])), (count, headers, mapped))
            self.assertEqual(expected["mappedArchiveSources"]["libmingw32.lib/misc.obj"],
                             "libc/mingw/gdtoa/misc.c")
        # Canonical fingerprints are literals from independently downloaded
        # x64/ARM64 evidence, not calculated from the pins under test.
        def fingerprint(value):
            return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

        self.assertEqual(fingerprint(pins["sources"]), "6a3d51c01366d442357b6b62f72c30cb2fb6b6909972c715671cc275f8ed97c7")
        self.assertEqual(fingerprint(pins["runtimeSourceCandidates"]), "025e4cdb27047bbc679068eda7c0f220ddd15aeccd0a9f323731226401b22809")
        self.assertEqual(fingerprint(pins["zeroSizeCompilerRtTestPlaceholders"]), "d90e659e8b89aa96714eb733d8c304427fe0b3addf9abdf2a7c8ab367e2e10d1")
        self.assertEqual(fingerprint(pins["headersWithoutMatchedComments"]), "45796dc0fc9985643784abc65c049c0240dfda76d31b0d4dcbf8cc8d334a1efb")
        self.assertEqual(set(pins["architectures"]), {"x64", "arm64"})
        self.assertEqual(pins["headerNoticeObservedRun"], 51425583504)
        expected_digests = {
            "x64": ("eef519980fed4ccff1d3b65d6298bb48eca50283d4ccb13a0052b73e7076168a",
                     "f2fe9dffa7c17eb398aa2297a6811beae74916511e9889885e7e7d58d2e85fc0",
                     "3a80ca00fe81a328bc93f2954564d67c6fe338b2c9828c93089a59a5976bd9da",
                     "fb2e0bb38e7ad383911f6d3462180d4bf258420f122abce23ee2ec60f9ac6cce"),
            "arm64": ("e58b81deeb81b03bd8957d8df6adfef31cb92be42e0cb578eb89438945c34bbd",
                       "2d6cc4f46f68e6af4a1ef3c34a010078ca05a7eca33ca091695ad1948bde6d3d",
                       "92b8b2813f8e7746a7c22aeecd6d15711046da62fcfe16df2f3936248be3d1ac",
                       "dc91ba705e5d9069b798f1d4ac9aecbc1849d036d05a1db83a0c202847fca6b6"),
        }
        for arch, digests in expected_digests.items():
            row = pins["architectures"][arch]
            self.assertEqual((fingerprint(row["mappedArchiveSources"]), row["selectedMembersSha256"],
                              row["headersSha256"], row["headerNoticesSha256"]), digests)
        self.assertIn("compiler_rt/stack_probe.zig", pins["runtimeSourceCandidates"])
        self.assertIn("libc/mingw/crt/crtexe.c", pins["runtimeSourceCandidates"])

    def test_reviewed_references_reject_missing_misdirected_and_foreign_records(self):
        pins = json.loads(pathlib.Path(__file__).with_name("z3-link-audit-pins.json").read_text())
        x64, arm = [pins["architectures"][a]["runtimeReferences"] for a in ("x64", "arm64")]
        for expected in (x64, arm):
            self.assertEqual(audit.verify_runtime_matches(copy.deepcopy(expected), expected), expected)
            for key in expected:
                changed = copy.deepcopy(expected)
                del changed[key]
                with self.assertRaisesRegex(RuntimeError, "reviewed candidate"):
                    audit.verify_runtime_matches(changed, expected)
            changed = copy.deepcopy(expected)
            changed["stdioOptions"][0]["rva"] = changed["stdioOptions"][1]["rva"]
            with self.assertRaisesRegex(RuntimeError, "reviewed candidate"):
                audit.verify_runtime_matches(changed, expected)
        with self.assertRaisesRegex(RuntimeError, "reviewed candidate"):
            audit.verify_runtime_matches(x64, arm)

    def test_runtime_matches_require_the_reviewed_architecture_and_all_four_comparisons(self):
        pins = json.loads(pathlib.Path(__file__).with_name("z3-link-audit-pins.json").read_text())
        expected = pins["architectures"]["x64"]["runtimeMatches"]
        self.assertEqual(audit.verify_runtime_matches(copy.deepcopy(expected), expected), expected)
        with self.assertRaises(RuntimeError):
            audit.verify_runtime_matches(pins["architectures"]["arm64"]["runtimeMatches"], expected)
        for key in expected:
            with self.subTest(key=key):
                changed = copy.deepcopy(expected)
                item = changed[key][0] if isinstance(changed[key], list) else changed[key]
                item["sha256"] = "0" * 64
                with self.assertRaises(RuntimeError):
                    audit.verify_runtime_matches(changed, expected)
                del changed[key]
                with self.assertRaises(RuntimeError):
                    audit.verify_runtime_matches(changed, expected)

    def test_source_and_observation_pins_fail_closed(self):
        with tempfile.TemporaryDirectory() as temp:
            root = pathlib.Path(temp)
            (root / "member.c").write_bytes(b"a")
            (root / "runtime.zig").write_bytes(b"bc")
            members = [{"archive": "libmingw32.lib", "member": "member.obj",
                        "kind": "object", "trigger": "symbol"}]
            headers = {"header.h": {"sha256": "1" * 64, "bytes": 2}}
            pins = {"architectures": {"x64": {
                "selectedMemberCount": 1, "selectedMembersSha256": audit.canonical_sha256(members),
                "headerCount": 1, "headersSha256": audit.canonical_sha256(headers),
                "mappedArchiveSources": {"libmingw32.lib/member.obj": "member.c"}}},
                "runtimeSourceCandidates": ["runtime.zig"],
                "zeroSizeCompilerRtTestPlaceholders": ["compiler_rt/example_test.zig"],
                "sources": {name: {"sha256": audit.digest(root / name), "bytes": (root / name).stat().st_size}
                            for name in ("member.c", "runtime.zig")}}
            manifests = root / "cache.tar.gz"

            (root / "std").mkdir()
            port = root / "std" / "powi.zig"
            port.write_bytes(b"std")
            fingerprint = audit.canonical_sha256({"std/powi.zig": [3, hashlib.sha256(b"std").hexdigest()]})
            def manifest(data, placeholder=b"0 1 1 hash 1 compiler_rt/example_test.zig\n"):
                data += placeholder + b"3 1 1 hash 1 std/powi.zig\n"
                with tarfile.open(manifests, "w:gz") as archive:
                    entry = tarfile.TarInfo("cache/h/input.txt")
                    entry.size = len(data)
                    archive.addfile(entry, io.BytesIO(data))

            manifest(b"1 1 1 hash 1 member.c\n2 1 1 hash 1 runtime.zig\n")
            def check(m=members, h=headers, p=pins):
                with patch.object(audit, "STD_INPUT_SHA256", fingerprint):
                    return audit.verify_observed_inputs("x64", m, h, root, manifests, p)
            self.assertEqual(set(check()), {"member.c", "runtime.zig"})
            fixture = b"1 1 1 hash 1 member.c\n2 1 1 hash 1 runtime.zig\n"
            with patch.object(audit, "STD_INPUT_SHA256", fingerprint):
                with self.assertRaisesRegex(RuntimeError, "standard library"):
                    audit.verify_std_inputs(root, {})
            (root / "std" / "test.zig").write_bytes(b"")
            for extra in (b"4 1 1 hash 1 std/powi.zig\n", b"0 1 1 hash 1 std/test.zig\n"):
                manifest(fixture + extra)
                with self.subTest(extra=extra), self.assertRaisesRegex(RuntimeError, "standard library"):
                    check()
            manifest(fixture)
            port.write_bytes(b"bad")
            with self.assertRaisesRegex(RuntimeError, "standard library"):
                check()
            port.write_bytes(b"std")
            manifest(fixture, b"7 1 1 hash 1 compiler_rt/example_test.zig\n")
            with self.assertRaisesRegex(RuntimeError, "runtime cache inventory"):
                check()
            manifest(fixture, b"0 1 1 hash 1 compiler_rt/example_test.zig\n"
                              b"1 1 1 hash 1 compiler_rt/unexpected.zig\n")
            with self.assertRaisesRegex(RuntimeError, "runtime cache inventory"):
                check()
            manifest(fixture)
            with self.assertRaisesRegex(RuntimeError, "Selected member"):
                check(m=[dict(members[0], trigger="different")])
            with self.assertRaisesRegex(RuntimeError, "header inventory"):
                check(h={"header.h": {"sha256": "2" * 64, "bytes": 2}})
            broken = copy.deepcopy(pins)
            broken["architectures"]["x64"]["mappedArchiveSources"].clear()
            with self.assertRaisesRegex(RuntimeError, "mapping differs"):
                check(p=broken)
            broken = copy.deepcopy(pins)
            del broken["sources"]["runtime.zig"]
            with self.assertRaisesRegex(RuntimeError, "source inventory"):
                check(p=broken)
            manifest(b"1 1 1 hash 1 member.c\n")
            with self.assertRaisesRegex(RuntimeError, "absent from cache"):
                check()
            manifest(b"1 1 1 hash 1 member.c\n3 1 1 hash 1 runtime.zig\n")
            with self.assertRaisesRegex(RuntimeError, "pinned bytes"):
                check()
            manifest(b"1 1 1 hash 1 member.c\n2 1 1 hash 1 runtime.zig\n")
            (root / "runtime.zig").write_bytes(b"bd")
            with self.assertRaisesRegex(RuntimeError, "pinned bytes"):
                check()

    def test_header_full_hash_notice_and_escape(self):
        with tempfile.TemporaryDirectory() as temp:
            root = pathlib.Path(temp) / "lib"
            root.mkdir()
            h = root / "header.h"
            h.write_text("/* Copyright example\n * Permission to copy\n */\n#define A 1\n")
            deps = pathlib.Path(temp) / "deps"
            deps.write_text(f"  {h}\n  {h}\n")
            hashes, notices = audit.header_inventory(deps, root)
            self.assertEqual(hashes["header.h"]["sha256"], audit.digest(h))
            self.assertEqual(notices[0]["paths"], ["header.h"])
            self.assertIn("Permission to copy", notices[0]["comment"])
            foreign = pathlib.Path(temp) / "foreign"
            foreign.write_text("secret")
            (root / "link.h").symlink_to(foreign)
            deps.write_text(f"  {root / 'link.h'}\n")
            with self.assertRaises(RuntimeError):
                audit.header_inventory(deps, root)

    def test_notice_comment_paths_and_unmatched_paths_are_pinned(self):
        headers = {"example.h": {}, "unknown.h": {}}
        notices = [{"comment": "/* Copyright X */", "paths": ["example.h"]}]
        pins = {"architectures": {"x64": {"headerNoticeCount": 1,
                  "headerNoticesSha256": audit.canonical_sha256(notices)}},
                "headersWithoutMatchedComments": ["unknown.h"]}
        audit.verify_header_notices("x64", headers, notices, pins)
        for changed in ([], [{"comment": "changed", "paths": ["example.h"]}],
                        [{"comment": "/* Copyright X */", "paths": ["unknown.h"]}]):
            with self.subTest(changed=changed), self.assertRaisesRegex(RuntimeError, "comment blocks"):
                audit.verify_header_notices("x64", headers, changed, pins)
        with self.assertRaisesRegex(RuntimeError, "without matched"):
            audit.verify_header_notices("x64", {**headers, "extra.h": {}}, notices, pins)
        with self.assertRaisesRegex(RuntimeError, "outside"):
            audit.verify_header_notices("x64", {"unknown.h": {}}, notices, pins)

    def test_reviewed_comment_index_is_exact_for_both_architectures(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        pins = json.loads((root / "scripts/z3-link-audit-pins.json").read_text())
        index = json.loads((root / "docs/audit/windows-z3-observed-header-comments.json").read_text())
        self.assertEqual(len(index["blocks"]), 177)
        self.assertEqual(sum("arm64" in b["paths"] for b in index["blocks"]), 45)
        for arch in ("x64", "arm64"):
            notices = [{"comment": b["comment"], "paths": b["paths"][arch]}
                       for b in index["blocks"] if arch in b["paths"]]
            audit.verify_reviewed_comment_index(arch, notices, pins, index)
            for changed in ([], [{**notices[0], "comment": "different"}] + notices[1:],
                            [{**notices[0], "paths": ["different.h"]}] + notices[1:]):
                with self.subTest(arch=arch), self.assertRaises(RuntimeError):
                    audit.verify_reviewed_comment_index(arch, changed, pins, index)
            corrupt = copy.deepcopy(index)
            other = "arm64" if arch == "x64" else "x64"
            block = next(b for b in corrupt["blocks"] if other in b["paths"])
            block["paths"][other] = ["corrupted-other-architecture.h"]
            with self.assertRaisesRegex(RuntimeError, "historical pins"):
                audit.verify_reviewed_comment_index(arch, notices, pins, corrupt)

    def test_msxml_pattern_scan_detects_full_guid_and_named_map_matches(self):
        value = "12345678-1234-abcd-ab00-123456789abc"
        guid = uuid.UUID(value)
        with patch.object(audit, "msxml_patterns", return_value=([value], ["WrapperName"])):
            negative = audit.msxml_observation(b"header", b"other bytes", b"map")
            self.assertEqual(negative["guidMatches"], [])
            self.assertEqual(negative["mapWrapperSubstringMatches"], [])
            for pattern in (guid.bytes, guid.bytes_le, str(guid).upper().encode()):
                observed = audit.msxml_observation(b"header", b"prefix" + pattern + b"suffix",
                                                   b"mangled_WrapperName_suffix")
                self.assertEqual(observed["guidMatches"], [value])
                self.assertEqual(observed["mapWrapperSubstringMatches"], ["WrapperName"])
        with self.assertRaisesRegex(RuntimeError, "header changed"):
            audit.msxml_patterns(b"wrong header")



if __name__ == "__main__":
    unittest.main()
