import hashlib
import importlib.util
import pathlib
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("z3_native_sbom", pathlib.Path(__file__).with_name("z3-native-sbom.py"))
sbom = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sbom)


class NativeSBOM(unittest.TestCase):
    def test_notice_rejects_coordinated_checksum_replacement(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "notice.txt"
            path.write_bytes(b"audited notice")
            expected = hashlib.sha256(path.read_bytes()).hexdigest()
            sbom.verify_notice_assets({"notice.txt": path}, {"licenses/notice.txt": expected})
            path.write_bytes(b"modified notice")
            with self.assertRaisesRegex(ValueError, "independent audited pin"):
                sbom.verify_notice_assets({"notice.txt": path}, {"licenses/notice.txt": expected})
            with self.assertRaisesRegex(ValueError, "independent audited pin"):
                sbom.verify_notice_assets({}, {"licenses/notice.txt": expected})

    def test_scope_dependencies_binary_and_requirements_pin(self):
        binary = b"fixture"
        digest = hashlib.sha256(binary).hexdigest()
        with patch.dict(sbom.BUILD.PINNED, {"x64": (len(binary), digest)}):
            args = (binary, "x64", ["kernel32.dll"], "a"*40, "2026-12-24T00:00:00Z", sbom.REQUIREMENTS_SHA)
            result = sbom.document(*args)
            self.assertEqual(result["files"][0]["checksums"][1]["checksumValue"], digest)
            self.assertEqual(next(p for p in result["packages"] if p["SPDXID"] == "SPDXRef-ZigToolchain")["versionInfo"], "0.15.2")
            self.assertEqual(next(p for p in result["packages"] if p["SPDXID"] == "SPDXRef-CMake")["versionInfo"], "4.5.1")
            self.assertEqual(next(p for p in result["packages"] if p["SPDXID"] == "SPDXRef-Ninja")["versionInfo"], "1.13.2")
            self.assertTrue(all(p["licenseConcluded"] == "NOASSERTION" for p in result["packages"]))
            with self.assertRaisesRegex(ValueError, "build requirements"):
                sbom.document(*args[:-1], "0"*64)
            with self.assertRaisesRegex(ValueError, "Candidate size/hash"):
                sbom.document(b"changed", *args[1:])
            with self.assertRaisesRegex(ValueError, "unexpected system DLL"):
                sbom.document(binary, "x64", ["private.dll"], *args[3:])

    def test_exact_verified_predicate(self):
        expected = {"spdxVersion": "SPDX-2.3", "comment": "observed only"}
        sha = "a"*64
        result = [{"verificationResult": {"statement": {
            "predicateType": "https://spdx.dev/Document", "subject": [{"digest": {"sha256": sha}}], "predicate": expected}}}]
        sbom.verify_predicate(result, expected, sha)
        with self.assertRaisesRegex(ValueError, "exact SPDX document"):
            sbom.verify_predicate(result, {**expected, "comment": "changed"}, sha)
        with self.assertRaisesRegex(ValueError, "subject SHA256"):
            sbom.verify_predicate(result, expected, "b"*64)


if __name__ == "__main__":
    unittest.main()
