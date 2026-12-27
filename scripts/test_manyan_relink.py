import hashlib
import importlib.util
import io
import struct
from contextlib import redirect_stderr, redirect_stdout
import unittest
from unittest.mock import patch
from pathlib import Path
from tempfile import TemporaryDirectory

import manyan_relink as relink
import manyan_static_data as static


class StaticDataTests(unittest.TestCase):
    def test_complete_aligned_strings(self):
        for width in (1, 4):
            data = b"a" * width + bytes(width) + b"x"
            self.assertEqual(static.literal(data, 0, width), data[:-1])
            self.assertEqual(static.literal(data, width, width), bytes(width))
            for offset in (-width, 2 * width, len(data)):
                with self.assertRaises(ValueError):
                    static.literal(data, offset, width)
        with self.assertRaises(ValueError):
            static.literal(bytes(16), 1, 4)

    def test_changed_inventory_with_same_member_count(self):
        with patch.object(static, "inventory", return_value={str(n): [] for n in range(22)}):
            with self.assertRaisesRegex(ValueError, "Unexpected static data inventory"):
                static.verify("amd64", None, {}, None)

    def test_snapshot_stdout_stays_json_only(self):
        digest = hashlib.sha256(b"{}").hexdigest()
        out, err = io.StringIO(), io.StringIO()
        with patch.object(static, "inventory", return_value={}), patch.dict(static.DIGESTS, amd64=digest):
            with redirect_stdout(out), redirect_stderr(err):
                static.verify("amd64", None, {}, None)
        self.assertEqual(out.getvalue(), "")
        self.assertIn(digest, err.getvalue())

    def test_relocation_ranges(self):
        for index in (-1, 1, 16):
            with self.assertRaises(ValueError):
                static.check_slot(index, 16, set())
        with self.assertRaises(ValueError):
            static.check_slot(8, 16, {8})
        static.check_slot(8, 16, {0})

    def test_storage_is_entirely_in_the_file_or_zero_fill(self):
        segment = {"p_vaddr": 32, "p_filesz": 16, "p_memsz": 32}
        static.check_storage(segment, 32, 16, False)
        static.check_storage(segment, 48, 16, True)
        for args in [(31, 1, False), (47, 2, False), (47, 2, True), (48, 17, True)]:
            with self.assertRaises(ValueError):
                static.check_storage(segment, *args)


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

    def test_aliases_count_once_but_different_inputs_cannot_claim_one_range(self):
        rows = {}
        args = ("libc.a", "in6_addr.o", 0x4000, 128, b"\0\1")
        for name in ("loopback", "__loopback"):
            relink.add_object(rows, name, *args)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[128]["symbols"], ["__loopback", "loopback"])
        for variant in (args, ("libc.a", "other.o", *args[2:]), (*args[:-1], b"\0\2")):
            with self.assertRaisesRegex(ValueError, "object"):
                relink.add_object(rows, "loopback", *variant)
        with self.assertRaisesRegex(ValueError, "object"):
            relink.add_object(rows, "different", "libc.a", "other.o", *args[2:])

    def test_data_ranges_cannot_overlap_or_disappear(self):
        rows = {}
        relink.add_object(rows, "a", "libc.a", "a.o", 0x100, 4, b"ab")
        relink.add_object(rows, "b", "libc.a", "b.o", 0x101, 5, b"c")
        with self.assertRaisesRegex(ValueError, "overlap"):
            relink.checked_objects(rows, "amd64")
        for records in ({}, {4: rows[4]}):
            with self.assertRaisesRegex(ValueError, "inventory"):
                relink.checked_objects(records, "amd64")

    def test_data_slices_require_full_non_executable_file_storage(self):
        section = dict(sh_addr=16, sh_offset=2, sh_size=2, sh_type="SHT_PROGBITS", sh_flags=2)
        self.assertEqual(relink.object_bytes(b"00abc", section, 16, 2), (2, b"ab"))
        for address, size in ((15, 1), (17, 2), (18, 1)):
            with self.assertRaisesRegex(ValueError, "bounds"):
                relink.object_bytes(b"00abc", section, address, size)
        with self.assertRaisesRegex(ValueError, "bounds"):
            relink.object_bytes(b"00a", section, 16, 2)
        for changes in (dict(sh_type="SHT_NOBITS"), dict(sh_flags=0), dict(sh_flags=6)):
            self.assertIsNone(relink.object_bytes(b"00abc", section | changes, 16, 2))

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

    def test_substitute_one_byte_in_only_the_verified_member(self):
        table = bytes(range(92))
        member = b"ELF" + table
        archive = b"ar" + member
        sha = hashlib.sha256(member).hexdigest()
        changed, offset = relink.changed_libc(archive, member, sha, table)
        self.assertEqual(offset, 85)
        self.assertEqual(changed, archive[:85] + b"Q" + archive[86:])
        for lib, obj, digest, block in [(archive * 2, member, sha, table), (archive, member, "", table),
                                        (archive, member, sha, table[1:]), (archive, member, sha, table[::-1])]:
            with self.assertRaises(ValueError):
                relink.changed_libc(lib, obj, digest, block)

    def test_modified_link_must_change_only_the_probe_byte_and_build_id(self):
        binary = bytes(range(128))
        changed = bytearray(binary)
        changed[92] ^= 1
        changed[16:36] = b"x" * 20
        relink.verify_probe(binary, changed, 92, 16)
        for data in (binary, changed[:-1], changed[:92] + binary[92:], binary[:36] + changed[36:]):
            with self.assertRaises(ValueError):
                relink.verify_probe(binary, data, 92, 16)
        for index in (0, 15, 36, 91, 92, 93, 127):
            bad = changed.copy()
            bad[index] ^= 2
            with self.assertRaises(ValueError):
                relink.verify_probe(binary, bad, 92, 16)

    def test_relink_evidence_detects_changed_inputs_even_at_the_same_counts(self):
        report = {
            "architecture": "arm64", "snapshot": "snapshot", "binutils": "version",
            "executableSha256": "binary", "objectOnlySha256": "binary",
            "selectedMembers": {"libc.a": {"member.o": "hash"}},
            "linkedText": [{"bytes": 4}], "matchingObjects": [{"offset": 12}],
            "runtimeProbe": {"modifiedExecutableSha256": "modified"},
            "objects": {"manyan.c.o": "object"},
        }
        expected = relink.relink_evidence(report)
        pins = {"executableSha256": "binary", "snapshot": "snapshot", "relink": expected}
        saved = self.work / "saved"
        self.assertEqual(expected["selectedMembers"], 1)
        self.assertEqual(expected["textRanges"], 1)
        self.assertEqual(expected["dataRanges"], 1)
        self.assertEqual(expected, relink.relink_evidence(dict(reversed(report.items()))))
        self.assertEqual(expected, relink.relink_evidence(report | {"binutils": "new package revision"}))
        for change in ({"architecture": "amd64"}, {"snapshot": "other"},
                       {"selectedMembers": {"libc.a": {"other.o": "hash"}}},
                       {"linkedText": [{"bytes": 5}]}, {"matchingObjects": [{"offset": 16}]},
                       {"runtimeProbe": {"modifiedExecutableSha256": "different"}},
                       {"objects": {"manyan.c.o": "changed"}}):
            with self.subTest(change=change):
                self.assertNotEqual(relink.relink_evidence(report | change)["reportSha256"], expected["reportSha256"])
                with self.assertRaisesRegex(ValueError, "SPDX evidence"):
                    relink.finish_replay(report | change, pins, {}, saved)
                self.assertFalse(saved.exists())
        with self.assertRaisesRegex(ValueError, "executable"):
            relink.relink_evidence(report | {"objectOnlySha256": "different"})

    def prepare_replay(self):
        names = ["manyan.c", "manyan-std.c", "manyan.h", "manyan-std.h", "LICENSE"]
        for name in names + self.inputs[:2]:
            (self.work / name).write_bytes(name.encode())

        def hashes(files):
            return {name: hashlib.sha256(name.encode()).hexdigest() for name in files}

        return hashes(names), hashes(self.inputs[:2])

    def replay(self, sources, objects, data=b"exe", save=True):
        def link(command, cwd, env, check):
            self.assertEqual(command, ["cc", "manyan.c.o", "manyan-std.c.o", "-lm", "-o", "manyan"])
            self.assertTrue(check)
            self.assertEqual({p.name: p.read_bytes() for p in cwd.iterdir()},
                             {name: name.encode() for name in objects})
            (cwd / "manyan").write_bytes(data)

        output = self.work / "saved" if save else None
        with patch.object(relink.subprocess, "run", side_effect=link):
            digest, verified = relink.replay_objects(self.work, sources, objects, ["cc"], {},
                                                      hashlib.sha256(b"exe").hexdigest())
        report = {"objectOnlySha256": digest, "executableSha256": digest, "objects": objects,
                  "snapshot": "snapshot", "binutils": "version", "runtimeProbe": {},
                  "selectedMembers": {}, "linkedText": [], "matchingObjects": []}
        pins = {"executableSha256": digest, "snapshot": "snapshot", "relink": relink.relink_evidence(report)}
        return relink.finish_replay(report, pins, verified, output)["objectOnlySha256"]

    def saved_inputs(self):
        sources, objects = self.prepare_replay()
        self.replay(sources, objects)
        return self.work / "saved", sources, objects

    @staticmethod
    def executable(machine, segment=None, flags=5, entry=0x400078):
        ident = b"\x7fELF\x02\x01\x01" + bytes(9)
        extra = struct.pack("<IIQQQQQQ", segment, 4, 0, 0, 0, 0, 0, 1) if segment else b""
        count = 2 if segment else 1
        header = struct.pack("<16sHHIQQQIHHHHHH", ident, 2, machine, 1, entry, 64, 0, 0, 64, 56, count, 0, 0, 0)
        load = struct.pack("<IIQQQQQQ", 1, flags, 120 + len(extra), 0x400078, 0, 1, 2, 1)
        return header + load + extra + b"x"

    @unittest.skipUnless(importlib.util.find_spec("elftools"), "requires pyelftools")
    def test_offline_link_reads_the_export_and_only_passes_objects_to_system_cc(self):
        saved, sources, objects = self.saved_inputs()
        for arch, machine in (("amd64", 62), ("arm64", 183)):
            data = self.executable(machine)
            digest = hashlib.sha256(data).hexdigest()

            def link(command, cwd, env, check, data=data):
                self.assertEqual(command, ["/usr/bin/cc", "-static", "-pthread", *self.inputs[:2], "-lm", "-o", "manyan"])
                self.assertEqual(env, {"PATH": "/usr/bin:/bin", "LC_ALL": "C"})
                self.assertTrue(check)
                self.assertNotEqual(cwd, saved)
                self.assertEqual({p.name: p.read_bytes() for p in cwd.iterdir()},
                                 {name: name.encode() for name in objects})
                (cwd / "manyan").write_bytes(data)

            with patch.object(relink.subprocess, "run", side_effect=link) as run:
                for expected in (digest, "0" * 64):
                    result = relink.check_saved(arch, saved, sources, objects, expected)
                    self.assertEqual(result["hostSha256"], digest)
                    self.assertIs(result["matchesUpstream"], digest == expected)
                self.assertEqual(run.call_count, 2)
            self.assertEqual({p.name for p in saved.iterdir()}, set(sources | objects))

    def test_export_drift_rejected_before_linking(self):
        saved, sources, objects = self.saved_inputs()
        alias = self.work / "alias"
        alias.symlink_to(saved)
        with patch.object(relink.subprocess, "run") as run:
            def reject(directory):
                with self.assertRaises(ValueError):
                    relink.check_saved("amd64", directory, sources, objects, "0" * 64)
                run.assert_not_called()

            reject(alias)
            extra = saved / "libc.a"
            extra.write_bytes(b"extra")
            reject(saved)
            extra.unlink()
            for name in sources | objects:
                path = saved / name
                path.unlink()
                reject(saved)
                path.symlink_to(self.work / name)
                reject(saved)
                path.unlink()
                path.write_bytes(b"changed")
                reject(saved)
                path.write_bytes(name.encode())

    @unittest.skipUnless(importlib.util.find_spec("elftools"), "requires pyelftools")
    def test_static_link_rejects_wrong_machine_dynamic_or_unmapped_entry(self):
        for options in (dict(machine=183), dict(segment=2), dict(segment=3), dict(flags=4),
                        dict(entry=0x400079), dict(entry=0x400077)):
            with self.subTest(options=options), self.assertRaises(ValueError):
                relink.check_static("amd64", self.executable(**{"machine": 62, **options}))

    def test_export_uses_architecture_specific_pins_from_the_repository(self):
        with patch.object(relink, "check_saved") as check:
            for arch in ("amd64", "arm64"):
                relink.check_export(arch, self.work)
        first, second = [call.args for call in check.call_args_list]
        self.assertEqual(first[:2], ("amd64", self.work))
        self.assertEqual(second[:2], ("arm64", self.work))
        self.assertEqual(set(first[2]), relink.SOURCE_FILES)
        self.assertEqual(first[2], second[2])
        self.assertEqual(set(first[3]), set(self.inputs[:2]))
        self.assertEqual(set(first[3]), set(second[3]))
        self.assertTrue(all(first[3][k] != second[3][k] for k in first[3]))
        self.assertNotEqual(first[4], second[4])

    def test_replay_links_only_the_two_objects_and_can_save_seven_verified_files(self):
        sources, objects = self.prepare_replay()
        saved = self.work / "saved"
        self.assertEqual(self.replay(sources, objects, save=False), hashlib.sha256(b"exe").hexdigest())
        self.assertFalse(saved.exists())
        self.replay(sources, objects)
        self.assertEqual({p.name: p.read_bytes() for p in saved.iterdir()},
                         {name: name.encode() for name in sources | objects})
        with self.assertRaises(FileExistsError):
            self.replay(sources, objects)

    def test_replay_rejects_changed_or_unexpected_inputs_before_linking(self):
        sources, objects = self.prepare_replay()
        with patch.object(relink.subprocess, "run") as run:
            for altered, compiled in [(sources | {"LICENSE": ""}, objects), (sources, {}),
                                      (sources, objects | {"manyan.c.o": ""}),
                                      (sources | {"../extra": ""}, objects)]:
                with self.assertRaises(ValueError):
                    relink.replay_objects(self.work, altered, compiled, [], {}, "")
            src = self.work / "manyan.c"
            src.rename(self.work / "alias")
            src.symlink_to("alias")
            with self.assertRaises(ValueError):
                relink.replay_objects(self.work, sources, objects, [], {}, "")
            run.assert_not_called()
        self.assertFalse((self.work / "saved").exists())

    def test_replay_rejects_a_mismatch_and_never_follows_an_output_symlink(self):
        sources, objects = self.prepare_replay()
        with self.assertRaisesRegex(ValueError, "Rebuilt"):
            self.replay(sources, objects, b"modified")
        (self.work / "saved").symlink_to(self.root)
        with self.assertRaises(FileExistsError):
            self.replay(sources, objects)
        self.assertFalse((self.root / "manyan.c.o").exists())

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
