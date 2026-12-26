import importlib.util
import json
import pathlib
import struct
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("experiment", pathlib.Path(__file__).with_name("observe-manyan-stdarg.py"))
experiment = importlib.util.module_from_spec(spec)
spec.loader.exec_module(experiment)


class StdargEvidenceTests(unittest.TestCase):
    def test_runtime_control_limits_mutation_and_restores_sources_on_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "a.c").write_bytes(b"a")
            (root / "b.c").write_bytes(b"b")
            initial = experiment.inventory(root)
            pin = experiment.sha(json.dumps({"a.c": initial["a.c"]}, separators=(",", ":")).encode())
            with patch.object(experiment, "CONTROL_SOURCES", ("a.c",)), patch.object(experiment, "SOURCE_PIN", pin):
                with self.assertRaisesRegex(RuntimeError, "changed"):
                    with experiment.runtime_sources(root, initial) as expected:
                        self.assertEqual(expected, experiment.inventory(root))
                        self.assertEqual((root / "a.c").read_bytes(), experiment.PREFIX + b"a")
                        (root / "b.c").write_bytes(b"changed")
                self.assertEqual((root / "a.c").read_bytes(), b"a")
                (root / "a.c").write_bytes(b"unexpected")
                with self.assertRaisesRegex(RuntimeError, "source"):
                    with experiment.runtime_sources(root, initial):
                        self.fail("Unreviewed runtime source")

    def test_runtime_payloads_retain_duplicate_names_and_both_startup_copies(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = pathlib.Path(tmp)
            (cache / "libmingw32.lib").write_bytes(b"archive")
            for sub in ("a", "b"):
                (cache / sub).mkdir()
                (cache / sub / "crt2.obj").write_bytes(b"startup")
            members = [("misc.obj", b"one"), ("misc.obj", b"two")]
            with patch.object(experiment, "archive_members", return_value=members):
                expected = experiment.runtime_payloads(cache, 2)
                self.assertEqual(len(expected["members"]), 2)
                self.assertNotEqual(*expected["members"])
                with self.assertRaisesRegex(RuntimeError, "archive"):
                    experiment.runtime_payloads(cache, 3)
                members[0] = ("misc.obj", b"other")
                self.assertNotEqual(expected, experiment.runtime_payloads(cache, 2))
                (cache / "a/crt2.obj").write_bytes(b"other")
                with self.assertRaisesRegex(RuntimeError, "startup"):
                    experiment.runtime_payloads(cache, 2)

    def test_guid_manifest_is_bound_to_the_first_source_and_header_mapping(self):
        header = "libc/include/any-windows-any/ddraw.h"
        rows = [("unit.c", 1, "a", 4), (header, 2, "b", 4)]
        expected = [["unit.c", 1, [header]]]
        pin = experiment.sha(b'[["unit.c",1,["libc/include/any-windows-any/ddraw.h"]]]')
        with patch.dict(experiment.GUID_REFERENCES, {"x64": pin}):
            self.assertEqual(experiment.guid_references([("global", rows)], "x64"), expected)
            for altered in [rows[:1], rows[::-1], [*rows, rows[0]], [("other.c", 1, "a", 4), rows[1]]]:
                with self.subTest(rows=altered), self.assertRaises(RuntimeError):
                    experiment.guid_references([("global", altered)], "x64")

    def test_constant_pin_preserves_boundaries_and_order_is_irrelevant(self):
        data = bytes(range(36))
        a, b = data[:16], data[16:]
        self.assertEqual(experiment.constant_digest([a, b]), experiment.constant_digest([b, a]))
        self.assertNotEqual(experiment.constant_digest([a, b]),
                            experiment.constant_digest([data[:20], data[20:]]))

    def test_supplement_requires_a_unique_direct_compilation_record(self):
        source = "libc/mingw/libsrc/sensorsapi.c"
        row = (source, 1, "a", 4)
        good = ("ZIG_GLOBAL_CACHE_DIR", [row])
        experiment.check_libsrc_records([good], {"sensorsapi"})
        for records in ([], [good, good], [("ZIG_LOCAL_CACHE_DIR", [row])],
                        [(good[0], [(source, 1, "a", 0)])],
                        [(good[0], [row, ("other.c", 1, "b", 4)])]):
            with self.subTest(records=records), self.assertRaisesRegex(RuntimeError, "sensorsapi"):
                experiment.check_libsrc_records(records, {"sensorsapi"})

    def test_supplement_binds_each_unit_even_if_the_union_is_unchanged(self):
        a, b = bytes(range(16)), bytes(range(16, 32))
        values = {"one": {a}, "two": {b}}
        with patch.object(experiment, "LIBSRC_DIGEST", experiment.libsrc_digest(values)):
            experiment.check_libsrc_values(values)
            for changed in ({"one": {b}, "two": {a}}, {"one": {a, b}}, {"one": {a}, "two": {a, b}}):
                with self.subTest(keys=changed.keys()), self.assertRaisesRegex(RuntimeError, "libsrc"):
                    experiment.check_libsrc_values(changed)

    def test_missing_or_ambiguous_guid_objects_are_rejected(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(experiment, "guid_references", return_value=[]):
            cache = pathlib.Path(tmp)
            for copies in (0, 2):
                for i in range(copies):
                    path = cache / "o" / str(i)
                    path.mkdir(parents=True)
                    (path / "amstrmid.obj").write_bytes(b"")
                with self.assertRaisesRegex(RuntimeError, "one regular"):
                    experiment.guid_observation(cache, [], "x64", b"")

    def test_corrupt_object_never_leaves_a_successful_observation(self):
        self.assert_failed_observation(False, struct.error)

    def test_truncated_manifest_leaves_a_failed_observation(self):
        report = self.assert_failed_observation(True, ValueError)
        self.assertEqual(report["validationError"], "Truncated cache manifest")

    def test_llvm_header_cannot_change_the_runtime_even_if_the_executable_matches(self):
        with (patch.object(experiment, "runtime_payloads", return_value={"members": ["changed"]}),
              patch.object(experiment, "guid_observation", return_value={})):
            report = self.assert_failed_observation(False, RuntimeError, "llvm-header")
            self.assertIn("original objects", report["validationError"])
            self.assertNotIn("runtimeObjectsSha256", report)

    def test_reduced_runtime_fails_closed_on_changed_objects_or_inputs(self):
        with patch.object(experiment, "input_digest", return_value="wrong"):
            report = self.assert_failed_observation(False, RuntimeError, "lean-runtime")
            self.assertIn("compilation inputs", report["validationError"])
        with (patch.object(experiment, "input_digest", return_value=experiment.RUNTIME_INPUT_PINS["x64"]),
              patch.object(experiment, "runtime_payloads", return_value={"members": ["changed"]})):
            report = self.assert_failed_observation(False, RuntimeError, "lean-runtime")
            self.assertIn("original objects", report["validationError"])

    def test_combined_build_binds_both_inputs_and_the_original_objects(self):
        with patch.object(experiment, "input_digest", return_value=experiment.INPUT_PINS["x64"]) as digest:
            report = self.assert_failed_observation(False, RuntimeError, "combined")
            self.assertIn("compilation inputs", report["validationError"])
            digest.assert_called_once_with([], experiment.REPLACEMENT[0])
        with (patch.object(experiment, "input_digest", return_value=experiment.RUNTIME_INPUT_PINS["x64"]),
              patch.object(experiment, "runtime_payloads", return_value={"members": ["changed"]})):
            report = self.assert_failed_observation(False, RuntimeError, "combined")
            self.assertIn("original objects", report["validationError"])
            self.assertNotIn("runtimeObjectsSha256", report)

        report = self.assert_failed_observation(False, RuntimeError, "combined", wrong_header=True)
        self.assertIn("Wrong Windows stdarg header", report["validationError"])

    def test_combined_failure_restores_header_and_all_runtime_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            header = root / experiment.HEADER
            header.parent.mkdir(parents=True)
            header.write_bytes(b"original")
            source = root / "a.c"
            source.write_bytes(b"source")
            inventory = experiment.inventory(root)
            pin = experiment.sha(json.dumps({"a.c": inventory["a.c"]}, separators=(",", ":")).encode())
            seen = []

            def build(work, evidence, arch, variant, library, selected, expected, *, baseline=None):
                seen.append(variant)
                header.write_bytes(selected)
                if variant == "combined":
                    self.assertEqual(b"llvm", selected)
                    self.assertEqual(source.read_bytes(), experiment.PREFIX + b"source")
                    self.assertEqual(expected["a.c"], experiment.sha(source.read_bytes()))
                    self.assertEqual(baseline, {"members": ["original"]})
                    raise RuntimeError("combined failure")
                return {"members": [variant]}

            with (patch.object(experiment, "CONTROL_SOURCES", ("a.c",)), patch.object(experiment, "SOURCE_PIN", pin),
                  patch.object(experiment, "run_build", side_effect=build),
                  self.assertRaisesRegex(RuntimeError, "combined failure")):
                experiment.run_controls(root, root, "arm64", root, b"original", b"llvm")
            self.assertEqual(seen, ["original", "llvm-header", "lean-runtime", "combined"])
            self.assertEqual(inventory, experiment.inventory(root))

    def assert_failed_observation(self, truncated_manifest, error, variant="original", wrong_header=False):
        with tempfile.TemporaryDirectory() as tmp:
            base = pathlib.Path(tmp)
            work, evidence, root = (base / path for path in ("work", "evidence", "lib"))
            for folder in (work, evidence, root):
                folder.mkdir()
            target = {"name": "fixture.exe", "size": 3, "sha256": experiment.sha(b"exe")}
            (root / experiment.HEADER).parent.mkdir(parents=True)
            original, replacement = b"orig", b"h" * experiment.REPLACEMENT[0]
            selected = replacement if variant in ("llvm-header", "combined") and not wrong_header else original
            initial = {experiment.HEADER: experiment.sha(original)}

            def build(args, **kwargs):
                destination = pathlib.Path(args[-1])
                destination.mkdir()
                (destination / target["name"]).write_bytes(b"exe")
                for cache in ("global", "local"):
                    (destination.parent / cache / "h").mkdir()
                if truncated_manifest:
                    (destination.parent / "global/h/test").write_bytes(b"bad")
                obj = destination.parent / "global/o/key/amstrmid.obj"
                obj.parent.mkdir(parents=True)
                obj.write_bytes(b"")
                return experiment.subprocess.CompletedProcess(args, 0)

            with (patch.dict(experiment.MANIFEST["targets"], {"x64": target}),
                  patch.object(experiment, "ORIGINAL", (len(original), experiment.sha(original))),
                  patch.object(experiment, "REPLACEMENT", (len(replacement), experiment.sha(replacement))),
                  patch.object(experiment.subprocess, "run", side_effect=build),
                  patch.object(experiment, "check_observation"),
                  patch.object(experiment, "verify_inputs", return_value="digest"),
                  patch.object(experiment, "guid_references", return_value=[]),
                  patch("builtins.print"), self.assertRaises(error)):
                experiment.run_build(work, evidence, "x64", variant, root, selected, initial, baseline={})
            report = json.loads((evidence / variant / "observation.json").read_text())
            self.assertEqual(report["outcome"], "build-or-verification-failed")
            self.assertNotIn("guidExclusion", report)
            return report

    def test_directories_must_be_disjoint(self):
        work = pathlib.Path("/example/work")
        experiment.require_separate_directories(work, work.parent / "output")
        for output in (work, work.parent, work / "output"):
            with self.subTest(output=output), self.assertRaisesRegex(RuntimeError, "separate"):
                experiment.require_separate_directories(work, output)

    def test_cache_selection_requires_exact_path_and_prefix_flags(self):
        def entry(path, flags):
            return struct.pack("<QQq16sB", 4456, 1, 2, bytes(range(16)), flags) + path.encode() + bytes(1)

        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            manifests = root / "cache/h"
            manifests.mkdir(parents=True)
            header = "libc/include/any-windows-any/stdarg.h"
            # Zig 0.17.1 uses packed records. The second starts immediately
            # after the first path terminator, at an unaligned offset.
            first = entry("include/stdarg.h", 4)
            self.assertNotEqual(len(first) % 8, 0)
            data = first + b"".join(entry(header, flag) for flag in (0, 1, 2, 3, 4, 5, 8))
            (manifests / "fixture").write_bytes(data + bytes(1))
            self.assertEqual(experiment.inspect_caches({"local": root / "cache"}, root)[0], [
                {"cache": "local", "manifest": "fixture", "size": 4456,
                 "digest": "000102030405060708090a0b0c0d0e0f"}])

    def test_pinned_binary_manifest_format(self):
        def entry(size, path, flags):
            return struct.pack("<QQq16sB", size, 1, 2, bytes(range(16)), flags) + path.encode() + b"\0"
        data = entry(4456, "libc/include/any-windows-any/stdarg.h", 4) + entry(2497, "include/stdarg.h", 4) + b"\0"
        observed = experiment.parse_manifest(data)
        self.assertEqual(observed, [
            ("libc/include/any-windows-any/stdarg.h", 4456, bytes(range(16)).hex(), 4),
            ("include/stdarg.h", 2497, bytes(range(16)).hex(), 4)])
        self.assertEqual(experiment.parse_manifest(b""), [])
        for broken in (data[:-1], data[:-2], data[:30]):
            with self.assertRaises(ValueError):
                experiment.parse_manifest(broken)

    def test_exact_selected_size_and_consistent_manifest_digest(self):
        def records(size, digest):
            return [{"size": size, "digest": digest, "cache": "global", "manifest": str(i)} for i in range(189)]
        original = records(4456, "3604edf3dd94a926ded41727b6ace962")
        replacement = records(2497, "330f52a3f70034ed545aaa01393382c8")
        experiment.check_observation(original, 4456)
        experiment.check_observation(replacement, 2497)
        for entries in ([], original, replacement[:188], replacement[:188] + replacement[:1],
                        replacement[:188] + original[:1], replacement[:188] + [{**replacement[-1], "digest": "x"}]):
            with self.assertRaises(RuntimeError):
                experiment.check_observation(entries, 2497)

    def test_both_builds_bind_all_compilation_inputs(self):
        source = ("/tmp/chisel-manyan-build-1234abcd/manyan.c", 20, "a" * 32, 0)
        other = ("/tmp/chisel-manyan-build-1234abcd/manyan.h", 30, "b" * 32, 0)
        header = (experiment.HEADER, 4456, "3604edf3dd94a926ded41727b6ace962", 4)
        llvm = ("include/stdarg.h", 2497, "330f52a3f70034ed545aaa01393382c8", 4)
        replacement = (experiment.HEADER, *llvm[1:])
        runtime = ("compiler_rt.zig", 16, "c" * 32, 4)
        base = [("local", [source, other]), ("global", [runtime, header, llvm]), ("global", [runtime])]
        expected = experiment.input_digest(base, 4456)
        with patch.dict(experiment.INPUT_PINS, {"x64": expected}):
            self.assertEqual(experiment.verify_inputs(base, "x64", 4456), expected)
            changed = [("global", [runtime, llvm, replacement]), ("global", [runtime]),
                       ("local", [(p.replace("1234abcd", "xyz98765"), *rest) for p, *rest in [source, other]])]
            self.assertEqual(experiment.verify_inputs(changed, "x64", 2497), expected)
            for mutant in (base[:2], base + [base[2]], base + [("local", [])],
                           base[:2] + [("global", [("unreviewed/extra.h", 1, "d" * 32, 4)])],
                           [("local", [other, source]), *base[1:]],
                           [("local", [source, ("manyan.h", *other[1:])]), *base[1:]],
                           [("local", [source, ("/tmp/chisel-manyan-build-zzzzzzzz/manyan.h", *other[1:])]), *base[1:]],
                           [base[0], ("global", [runtime, header, header, llvm]), base[2]],
                           [base[0], ("global", [runtime, replacement, llvm]), base[2]],
                           [base[0], ("global", [runtime, (*header[:3], 0), llvm]), base[2]]):
                with self.subTest(mutant=mutant), self.assertRaises(RuntimeError):
                    experiment.verify_inputs(mutant, "x64", 4456)

    def test_only_one_expected_library_mutation(self):
        original_sha = "a8d9a1579cba5e022684e5b01b6a210a3939a6513f3a5edb7590bd3fb5b18f4b"
        self.assertEqual(experiment.ORIGINAL, (4456, original_sha))
        self.assertEqual(experiment.REPLACEMENT,
                         (2497, "ce6e43d79dc89b50208ecf259b1ffd519f5a78cd3a2c7fcaac6386f376b89fef"))
        original = {"libc/include/any-windows-any/stdarg.h": original_sha, "other": "x"}
        changed = {**original, "libc/include/any-windows-any/stdarg.h": experiment.sha(b"replacement")}
        experiment.assert_inventory(original, changed, b"replacement")
        for mutant in (original, {**changed, "other": "y"}, {**changed, "extra": "x"}):
            with self.assertRaises(RuntimeError):
                experiment.assert_inventory(original, mutant, b"replacement")


if __name__ == "__main__":
    unittest.main()
