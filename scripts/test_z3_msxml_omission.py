import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("omission", Path(__file__).with_name("observe-z3-msxml-omission.py"))
omission = importlib.util.module_from_spec(spec)
spec.loader.exec_module(omission)


class MsxmlOmissionTests(unittest.TestCase):
    def test_only_one_reviewed_header_changed(self):
        base = {omission.MSXML_HEADER: omission.MSXML_HEADER_SHA256, "other.h": "a"}
        variant = {**base, omission.MSXML_HEADER: omission.sha(omission.REPLACEMENT)}
        omission.check_changed(base, variant)
        for wrong in (base, {**variant, "other.h": "b"}, {**variant, "extra.h": "b"},
                      {omission.MSXML_HEADER: omission.sha(omission.REPLACEMENT)}):
            with self.assertRaises(RuntimeError):
                omission.check_changed(base, wrong)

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

    def test_exact_completed_mismatching_and_partial_outputs_distinguished(self):
        with tempfile.TemporaryDirectory() as tmp:
            candidate, result = Path(tmp) / "candidate", Path(tmp) / "result"
            p = (3, omission.sha(b"abc"))
            candidate.write_bytes(b"abc")
            result.write_bytes(b"abc")
            self.assertEqual(omission.classify(0, candidate, result, p, "")["outcome"], "exact-byte-match")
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
