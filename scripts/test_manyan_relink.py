import hashlib
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import manyan_relink as relink


class RelinkTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.root = self.work / "sysroot"
        self.root.mkdir()
        self.inputs = ["manyan.c.o", "manyan-std.c.o"]
        for name in ("crt1.o", "crti.o", "crtbeginT.o", "crtend.o", "crtn.o",
                     "libm-2.39.a", "libc.a", "libgcc.a", "libgcc_eh.a"):
            self.inputs.append("sysroot/" + name)
        for name in self.inputs:
            (self.work / name).touch()

    def loads(self, names, arch="amd64"):
        text = "\n".join("LOAD " + name for name in names)
        return relink.link_inputs(text, self.work, self.root, arch)

    def test_accepts_repeated_runtime_archives(self):
        self.assertEqual(self.loads(self.inputs + ["sysroot/libgcc.a"]), sorted(self.inputs))

    def test_arm_linker_stub_entry_is_not_a_file(self):
        self.assertEqual(self.loads(self.inputs + ["linker stubs"], "arm64"), sorted(self.inputs))
        for arch, name in [("amd64", "linker stubs"), ("arm64", "./linker stubs"), ("arm64", "unknown")]:
            with self.subTest(arch=arch, name=name), self.assertRaises(FileNotFoundError):
                self.loads(self.inputs + [name], arch)
        stub = self.work / "linker stubs"
        stub.touch()
        with self.assertRaisesRegex(ValueError, "Unexpected linker input"):
            self.loads(self.inputs + [stub.name], "arm64")
        stub.unlink()
        stub.symlink_to(self.work / "missing")
        with self.assertRaisesRegex(ValueError, "Unexpected linker input"):
            self.loads(self.inputs + [stub.name], "arm64")

    def test_missing_objects_or_runtime(self):
        for excluded in self.inputs:
            with self.subTest(excluded=excluded), self.assertRaisesRegex(ValueError, "Incomplete static link"):
                self.loads([name for name in self.inputs if name != excluded])

    def test_rejects_host_inputs_even_via_a_symlink(self):
        outside = self.work / "libc.a"
        outside.touch()
        (self.root / "alias.a").symlink_to(outside)
        for name in (str(outside), "sysroot/alias.a"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unexpected linker input"):
                self.loads(self.inputs + [name])

    def test_selected_members_match_the_trace_in_order_and_exist_in_each_archive(self):
        names = sorted(relink.ARCHIVES)
        rows = [f"sysroot/{name}(code.o)\n                              manyan.c.o (function)" for name in names]
        table = "Archive member included to satisfy reference by file (symbol)\n\n" + "\n".join(rows) + "\n\n"
        lines = [f"(sysroot/{name})code.o" for name in names]
        trace = "\n".join(lines)
        obj = b"\x7fELFcode"

        def selected(mapping=table, output=trace, objects=(("code.o", obj),), inputs=None):
            return relink.selected_members(mapping, output, inputs if inputs is not None else self.inputs,
                                           self.work, lambda _: objects)

        self.assertEqual(selected(), {f"sysroot/{name}": {"code.o": hashlib.sha256(obj).hexdigest()}
                                      for name in names})
        for invalid in ["", table.rstrip(), table + table, table.replace(rows[0], rows[1]),
                        table.replace(rows[0], "unknown")]:
            with self.subTest(mapping=invalid), self.assertRaises(ValueError):
                selected(mapping=invalid)
        for invalid in [lines[0], "\n".join(reversed(lines)), trace + "\n" + lines[-1], trace + "\n(other)"]:
            with self.subTest(trace=invalid), self.assertRaises(ValueError):
                selected(output=invalid)
        for invalid in [[], [("code.o", obj)] * 2, [("code.o", b"invalid")]]:
            with self.subTest(objects=invalid), self.assertRaises(ValueError):
                selected(objects=invalid)
        with self.assertRaisesRegex(ValueError, "Unknown archive"):
            selected(inputs=[])

    def test_archive_text_requires_the_live_map_and_selected_member(self):
        marker = "Linker script and memory map\n\n"
        row = " .text          0x0000000000401000       0x20 sysroot/libc.a(foo.o)\n"
        cold = " .text.unlikely\n                0x0000000000401020        0x5 sysroot/libc.a(foo.o)\n"
        mapping = marker + row + cold
        selected = {"sysroot/libc.a": {"foo.o": "hash"}}
        expected = {("sysroot/libc.a", "foo.o", ".text"): (0x401000, 32),
                    ("sysroot/libc.a", "foo.o", ".text.unlikely"): (0x401020, 5)}
        self.assertEqual(relink.mapped_text(row + mapping + row.replace("0x20 ", "0x0 "), self.work, selected),
                         expected)
        for text in (marker, row, mapping + marker, mapping + row, mapping.replace("foo.o", "other.o"),
                     mapping.replace("libc.a", "libgcc.a")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                relink.mapped_text(text, self.work, selected)

    def test_text_address_needs_symbol_support_and_complete_output_bytes(self):
        addresses = [{0x1010, 0x1020}, {0x1010, 0x1040}]
        self.assertEqual(relink.text_location(0x1010, 16, 0x1000, 32, addresses), (16, 1))
        self.assertEqual(relink.text_location(0x1020, 4, 0x1000, 36, addresses[:1]), (32, 2))
        for address, length, candidates in ((0x1010, 16, []), (0x1020, 1, addresses),
                                            (0x1010, 17, addresses), (0xfff, 1, [{0xfff}])):
            with self.assertRaises(ValueError):
                relink.text_location(address, length, 0x1000, 32, candidates)

    def test_text_sections_must_exhaust_mapping_without_overlaps(self):
        rows = [{"address": 10, "bytes": 2}, {"address": 8, "bytes": 2}]
        self.assertEqual(relink.checked_text(rows, {}), list(reversed(rows)))
        with self.assertRaises(ValueError):
            relink.checked_text(rows, {"extra": (14, 4)})
        with self.assertRaises(ValueError):
            relink.checked_text(rows + [{"address": 11, "bytes": 1}], {})

    def test_only_the_exact_executable_matches(self):
        executable = self.work / "manyan"
        pin = hashlib.sha256(b"manyan").hexdigest()
        executable.write_bytes(b"manyan")
        self.assertEqual(relink.compare(executable, pin), pin)
        executable.write_bytes(b"manyan\0")
        with self.assertRaisesRegex(ValueError, "Rebuilt manyan"):
            relink.compare(executable, pin)

    def test_source_manifest_rejects_unexpected_paths_before_fetching(self):
        manifest = {"sourceCommit": relink.SOURCE, "sources": {"../outside": ""}}
        with self.assertRaisesRegex(ValueError, "Unexpected Manyan sources"):
            relink.verified_sources(self.work, {"MANIFEST": manifest})

    def test_signed_index_must_match_runtime_pins_and_architecture(self):
        for arch, triple in [("amd64", "x86-64"), ("arm64", "aarch64")]:
            packages = ["libgcc-13-dev", "libc6-dev", "linux-libc-dev",
                        f"cpp-13-{triple}-linux-gnu", f"gcc-13-{triple}-linux-gnu"]
            files = {name: f"{name}_1_{arch}.deb" for name in packages}
            records = "".join(f"Package: {name}\nArchitecture: {arch}\n"
                              f"Filename: pool/main/g/gcc-13/{files[name]}\nSHA256: {name}\n\n" for name in packages)
            pins = {files[name]: name for name in packages[:2]}
            self.assertEqual(len(relink.toolchain(arch, records, pins)), 5)
            with self.assertRaises(ValueError):
                relink.toolchain(arch, records, {})
            with self.assertRaises(ValueError):
                relink.toolchain(arch, records.replace(f"Architecture: {arch}", "Architecture: i386"), pins)
            with self.assertRaises(ValueError):
                relink.toolchain(arch, records + records, pins)
