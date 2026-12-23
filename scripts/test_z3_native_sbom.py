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
    def test_exact_audited_notice_pins(self):
        # Literal complete notice set from exact candidate artifact 17673322723.
        self.assertEqual(sbom.NOTICES.NOTICES, {
            "licenses/z3-windows-source.txt": "2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b",
            "licenses/z3.txt": "59b1d689083906ea906f5e02b4a9cca54988760ee1c8836442d096ae0fdde567",
            "licenses/zig.txt": "5c537d6853e005298a285d508cff9ac7192cea23576c840d485b2b586a7ff177",
            "licenses/mingw-w64.txt": "99a69660981156c21336fdb5661f89341b013c94e4bf9e1c7467b4745718397f",
            "licenses/zig-libcxx.txt": "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b",
            "licenses/zig-libcxxabi.txt": "e2b35be49f7284a45b7baca8fc7b3ab7440e7902392b2528a457816b5bb2a15c",
            "licenses/zig-libunwind.txt": "b5efebcaca80879234098e52d1725e6d9eb8fb96a19fce625d39184b705f7b6d",
            "licenses/zig-mingw-pthread.txt": "1cde0843a857c8cd8e0cc46634d76286ae4536a16d1fabcc8344996573e25a52",
            "licenses/zig-mingw-stdarg.txt": "2ada156707ddee3ab5bc5791f3843a3433cd1704b28b6d0bb9b596091fdbce39",
            "licenses/zig-libcxx-unicode.txt": "c9d56d2e6aad661aae3f9e9a15cc3f305e23343e4eb1fdd6b62f6ffa3cc25899",
            "licenses/zig-libcxx-ryu.txt": "416355e159741478a5cb090bbdf108b52d15c3f909a36644a196af520cdaba9e",
            "licenses/zig-windows-runtime.txt": "d4199034d3a8db5a1efb1c612eabce9ec8484d7d92c27d5f450b6bc91c574cff",
        })

    def test_notice_rejects_coordinated_checksum_replacement(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "notice.txt"
            path.write_bytes(b"audited notice")
            expected = "0b1f3f6876ed6604f5b0a851b33cbe5e9ee34de99c1ccbd6fee20aa08271db5d"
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

