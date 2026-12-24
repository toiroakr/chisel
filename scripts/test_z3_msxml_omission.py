import hashlib
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("omission", Path(__file__).with_name("observe-z3-msxml-omission.py"))
omission = importlib.util.module_from_spec(spec)
spec.loader.exec_module(omission)


class MsxmlOmissionTests(unittest.TestCase):
    def test_combined_changes_are_exact_and_both_are_required(self):
        first, second = omission.MSXML_HEADER, omission.STDARG_HEADER
        base = {first: "msxml", second: "stdarg", "other": "constant"}
        changes = {"msxml": (first, "msxml", b"omit"), "stdarg-llvm": (second, "stdarg", b"llvm")}
        both = {**base, first: omission.sha(b"omit"), second: omission.sha(b"llvm")}
        self.assertEqual(omission.variants("combined"), ("msxml", "stdarg-llvm"))
        self.assertEqual(omission.variants("stdarg-llvm"), ("stdarg-llvm",))
        omission.check_inventory(base, both, changes)
        for wrong in (base, {**both, first: "msxml"}, {**both, second: "stdarg"},
                      {**both, "other": "also changed"}, {**both, "extra": "unknown"}):
            with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                omission.check_inventory(base, wrong, changes)
        with self.assertRaises(RuntimeError):
            omission.check_inventory({**base, second: "wrong"}, both, changes)

    def test_joint_observation_requires_both_exact_paths_and_pinned_executable(self):
        changes = {"msxml": (omission.MSXML_HEADER, "original", b"x"*72),
                   "stdarg-llvm": (omission.STDARG_HEADER, "original", b"y"*2497)}
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / "h").mkdir()
            record = cache / "h" / "build.txt"
            xml = "72 1 1 hash 1 libc/include/any-windows-any/msxml.h\n"
            arg = "2497 1 1 hash 1 libc/include/any-windows-any/stdarg.h\n"
            for contents in (xml, arg, xml + "2497 1 1 hash 1 include/stdarg.h\n",
                             arg + "72 1 1 hash 1 other/msxml.h\n", xml + arg + "72 1 1 hash 1 other/msxml.h\n",
                             xml + arg + arg.replace("2497", "4456")):
                with self.subTest(contents=contents), self.assertRaises(RuntimeError):
                    record.write_text(contents)
                    omission.validate_observations("exact-byte-match", changes, {"global": cache}, set())
            record.write_text(xml + arg.replace("2497", "4456") + "72 1 1 hash 1 other/msxml.h\n")
            failed = {}
            with self.assertRaisesRegex(RuntimeError, "Unexpected MSXML header path"):
                omission.validate_observations("exact-byte-match", changes, {"global": cache}, set(), failed)
            self.assertEqual(failed["msxml"]["unexpectedHeaderPaths"], ["other/msxml.h"])
            self.assertIn({"path": "other/msxml.h", "bytes": 72}, failed["msxml"]["headerRecords"])
            self.assertEqual(failed["stdarg-llvm"]["windowsStdargRecordedSizes"], [4456])
            self.assertEqual(failed["stdarg-llvm"]["headerRecords"],
                             [{"path": "libc/include/any-windows-any/stdarg.h", "bytes": 4456}])
            record.write_text(xml + arg)
            observed = omission.validate_observations("exact-byte-match", changes, {"global": cache}, set())
            self.assertEqual(observed["msxml"]["manifestsWithMsxml"], 1)
            self.assertEqual(observed["stdarg-llvm"]["manifestsWithWindowsStdarg"], 1)
            for outcome in ("different-verified-PE", "build-or-verification-failed"):
                with self.subTest(outcome=outcome), self.assertRaises(RuntimeError):
                    omission.validate_observations(outcome, changes, {"global": cache}, set())

    def test_only_one_reviewed_header_changed(self):
        base = {omission.MSXML_HEADER: omission.MSXML_HEADER_SHA256, "other.h": "a"}
        variant = {**base, omission.MSXML_HEADER: omission.sha(omission.REPLACEMENT)}
        changes = {"msxml": (omission.MSXML_HEADER, omission.MSXML_HEADER_SHA256, omission.REPLACEMENT)}
        omission.check_inventory(base, variant, changes)
        for wrong in (base, {**variant, "other.h": "b"}, {**variant, "extra.h": "b"},
                      {omission.MSXML_HEADER: omission.sha(omission.REPLACEMENT)}):
            with self.assertRaises(RuntimeError):
                omission.check_inventory(base, wrong, changes)

    def test_msxml_variant_independent_replacement_and_original_gate(self):
        self.assertEqual(omission.REPLACEMENT,
                         b"/* Candidate-only experiment: omit the generated MSXML declarations. */\n")
        self.assertEqual(omission.sha(omission.REPLACEMENT),
                         "704d206620dd198e85a855a914a930258cfa60097f7351fd7c574a14786d7260")
        self.assertEqual(omission.MSXML_HEADER_SHA256,
                         "de47b809f1239080b4d57ed9a1686d77f4cb91e0e6d5025c51f90ce363e4d0eb")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = root / omission.MSXML_HEADER
            original.parent.mkdir(parents=True)
            original.write_bytes(b"invalid")
            with self.assertRaisesRegex(RuntimeError, "MSXML header changed"):
                omission.reviewed_variant(root, "msxml")
            # Model a reviewed original accepted by the independently tested
            # real header parser; the dispatch must actually invoke it.
            reviewed = b"reviewed synthetic original"
            original.write_bytes(reviewed)
            with patch.object(omission, "msxml_patterns", return_value=([], [])) as validate:
                self.assertEqual(omission.reviewed_variant(root, "msxml"),
                                 (omission.MSXML_HEADER, omission.MSXML_HEADER_SHA256,
                                  omission.REPLACEMENT))
                validate.assert_called_once_with(reviewed)

    def test_manifest_observations_report_uncovered_and_alternate_header(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / "h").mkdir()
            (cache / "h" / "a.txt").write_text(
                f"{len(omission.REPLACEMENT)} 1 1 hash 1 libc/include/any-windows-any/msxml.h\n"
                "8 1 1 hash 1 member.c\n")
            observed = omission.manifest_observation({"global": cache}, {"member.c", "unseen.c"})
            self.assertEqual(observed["msxmlRecordedSizes"], [len(omission.REPLACEMENT)])
            self.assertEqual(observed["reviewedSourcePathsCoobserved"], ["member.c"])
            self.assertEqual(observed["reviewedSourcePathsNotCoobserved"], ["unseen.c"])
            (cache / "h" / "b.txt").write_text("436210 1 1 hash 1 /other/path/MSXML.H\n")
            observed = omission.manifest_observation({"global": cache}, {"member.c"})
            self.assertEqual(observed["msxmlRecordedSizes"], [len(omission.REPLACEMENT), 436210])

    def test_independent_stdarg_source_and_replacement_pins(self):
        self.assertEqual(omission.STDARG_HEADER, "libc/include/any-windows-any/stdarg.h")
        self.assertEqual(omission.STDARG_HEADER_SHA256,
                         "a8d9a1579cba5e022684e5b01b6a210a3939a6513f3a5edb7590bd3fb5b18f4b")
        self.assertEqual(omission.LLVM_STDARG_HEADER, "include/stdarg.h")
        self.assertEqual(omission.LLVM_STDARG_SHA256,
                         "ce6e43d79dc89b50208ecf259b1ffd519f5a78cd3a2c7fcaac6386f376b89fef")

    def test_stdarg_inventory_and_manifest_distinguish_bundled_llvm_header(self):
        header = omission.STDARG_HEADER
        original_sha = omission.STDARG_HEADER_SHA256
        replacement = b"reviewed replacement"
        base = {header: original_sha, omission.LLVM_STDARG_HEADER: "llvm", "other.h": "a"}
        variant = {**base, header: omission.sha(replacement)}
        changes = {"stdarg-llvm": (header, original_sha, replacement)}
        omission.check_inventory(base, variant, changes)
        with self.assertRaises(RuntimeError):
            omission.check_inventory(base, {**variant, omission.LLVM_STDARG_HEADER: "changed"}, changes)
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / "h").mkdir()
            f = cache / "h" / "a.txt"
            f.write_text("2497 1 1 hash 1 include/stdarg.h\n"
                         "8 1 1 hash 1 member.c\n")
            observed = omission.manifest_observation({"global": cache}, {"member.c"}, header)
            self.assertEqual(observed["manifestsWithWindowsStdarg"], 0)
            self.assertEqual(observed["windowsStdargRecordedSizes"], [])
            f.write_text(f"2497 1 1 hash 1 /disposable/lib/{header}\n"
                         "4456 1 1 hash 1 include/stdarg.h\n"
                         "8 1 1 hash 1 member.c\n")
            observed = omission.manifest_observation({"global": cache}, {"member.c"}, header)
            self.assertEqual(observed["manifestsWithWindowsStdarg"], 1)
            self.assertEqual(observed["windowsStdargRecordedSizes"], [2497])
            self.assertEqual(observed["reviewedSourcePathsCoobserved"], ["member.c"])
            (cache / "h" / "b.txt").write_text(f"4456 1 1 hash 1 {header}\n")
            self.assertEqual(omission.manifest_observation({"global": cache}, set(), header)
                             ["windowsStdargRecordedSizes"], [2497, 4456])

    def test_completed_variant_must_observe_the_exact_replacement_size(self):
        # Independent literals for both evidence schemas and the reviewed sizes.
        for variant, count_key, size_key, replacement, original in (
                ("msxml", "manifestsWithMsxml", "msxmlRecordedSizes", 72, 436210),
                ("stdarg-llvm", "manifestsWithWindowsStdarg", "windowsStdargRecordedSizes", 2497, 4456)):
            for outcome in ("exact-byte-match", "different-verified-PE"):
                with self.subTest(variant=variant, outcome=outcome):
                    report = {"outcome": outcome, "cacheObservation": {
                        count_key: 1, size_key: [replacement]}}
                    omission.check_variant_evidence(report, variant, replacement)
                    for sizes in ([], [original], [replacement, original]):
                        report["cacheObservation"][size_key] = sizes
                        with self.assertRaises(RuntimeError):
                            omission.check_variant_evidence(report, variant, replacement)
                    report["cacheObservation"].update({count_key: 0, size_key: [replacement]})
                    with self.assertRaises(RuntimeError):
                        omission.check_variant_evidence(report, variant, replacement)
            # Even correct observed header bytes cannot authorize a failed build.
            report = {"outcome": "build-or-verification-failed", "cacheObservation": {
                count_key: 1, size_key: [replacement]}}
            with self.assertRaisesRegex(RuntimeError, "did not establish a completed PE"):
                omission.check_variant_evidence(report, variant, replacement)

    def test_stdarg_replacement_fails_closed_on_unreviewed_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in (omission.STDARG_HEADER, omission.LLVM_STDARG_HEADER):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"wrong")
            with self.assertRaisesRegex(RuntimeError, "Windows stdarg"):
                omission.reviewed_variant(root, "stdarg-llvm")
            original = b"a" * 4456
            (root / omission.STDARG_HEADER).write_bytes(original)
            original_hash = hashlib.sha256(original).hexdigest()
            with patch.object(omission, "STDARG_HEADER_SHA256", original_hash):
                for invalid in (b"short", b"b" * 2497):
                    (root / omission.LLVM_STDARG_HEADER).write_bytes(invalid)
                    with self.assertRaisesRegex(RuntimeError, "LLVM stdarg replacement"):
                        omission.reviewed_variant(root, "stdarg-llvm")
                # Test dispatch with distinct synthetic bytes. The build jobs
                # exercise the real headers from the pinned Zig wheel.
                replacement = b"c" * 2497
                (root / omission.LLVM_STDARG_HEADER).write_bytes(replacement)
                with patch.object(omission, "LLVM_STDARG_SHA256", hashlib.sha256(replacement).hexdigest()):
                    self.assertEqual(omission.reviewed_variant(root, "stdarg-llvm"),
                                     ("libc/include/any-windows-any/stdarg.h", original_hash, replacement))
            with self.assertRaisesRegex(RuntimeError, "Unknown reviewed"):
                omission.reviewed_variant(root, "other")

    def test_exact_completed_mismatching_and_partial_outputs_distinguished(self):
        with tempfile.TemporaryDirectory() as tmp:
            candidate, result = Path(tmp) / "candidate", Path(tmp) / "result"
            p = (3, omission.sha(b"abc"))
            candidate.write_bytes(b"abc")
            result.write_bytes(b"abc")
            self.assertEqual(omission.classify(0, candidate, result, p, "")["outcome"], "exact-byte-match")
            candidate.write_bytes(b"def")
            with self.assertRaises(RuntimeError):
                omission.classify(0, candidate, result, p, "")
            candidate.write_bytes(b"abc")
            result.write_bytes(b"def")
            with self.assertRaises(RuntimeError):
                omission.classify(0, candidate, result, p, "")
            self.assertEqual(omission.classify(1, candidate, result, p, "link failed")["outcome"],
                             "build-or-verification-failed")
            log = f"binary differs from the independently verified build: 3 bytes SHA-256 {omission.sha(b'def')}"
            self.assertEqual(omission.classify(1, candidate, result, p, log)["outcome"], "different-verified-PE")
            result.unlink()
            with self.assertRaises(RuntimeError):
                omission.classify(0, candidate, result, p, "")
            self.assertEqual(omission.classify(1, candidate, result, p, log)["outcome"], "build-or-verification-failed")

    def test_inventory_rejects_symlinks(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "file").write_bytes(b"a")
            self.assertEqual(omission.file_inventory(root), {"file": omission.sha(b"a")})
            (root / "link").symlink_to(root / "file")
            with self.assertRaises(RuntimeError):
                omission.file_inventory(root)


if __name__ == "__main__":
    unittest.main()
