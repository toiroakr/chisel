import copy
import hashlib
import importlib.util
import pathlib
import struct
import unittest

spec = importlib.util.spec_from_file_location("native_sbom", pathlib.Path(__file__).with_name("manyan-native-sbom.py"))
sbom = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sbom)


def pe_fixture(machine=0x8664):
    data = bytearray(1024)
    data[:2] = b"MZ"
    struct.pack_into("<I", data, 60, 64)
    data[64:68] = b"PE\0\0"
    struct.pack_into("<HHIIIHH", data, 68, machine, 1, 0, 0, 0, 240, 0)
    optional = 88
    struct.pack_into("<H", data, optional, 0x20b)
    struct.pack_into("<II", data, optional+112+8, 0x1000, 40)
    struct.pack_into("<IIII", data, optional+240+8, 512, 0x1000, 512, 512)
    struct.pack_into("<I", data, 512+12, 0x1040)
    data[576:589] = b"kernel32.dll\0"
    return bytes(data)


class NativeSBOMTests(unittest.TestCase):
    def setUp(self):
        self.data = pe_fixture()
        self.sha = hashlib.sha256(self.data).hexdigest()
        self.inv = {"zigVersion": "0.17.1", "targets": {"x64": {
            "libmingw32.lib(foo.obj)": {"trigger": "foo", "source": "libc/mingw/foo.c", "sha256": "0"*64},
            "compiler_rt.lib(rt.obj)": {"trigger": "bar"},
        }}, "runtime": {"mapSymbols": {"x64": {"sha256": "1"*64, "counts": {"crt2.obj": 1}}},
                          "sourceSha256": {"compiler_rt.zig": "2"*64}, "zigLicenseSha256": "3"*64}}
        self.trace, self.map = b"actual trace", b"actual map"
        self.members = {"libmingw32.lib(foo.obj)": "foo", "compiler_rt.lib(rt.obj)": "bar"}
        self.runtime = {"sha256": "1"*64, "counts": {"crt2.obj": 1}}
        self.evidence = {"binarySha256": self.sha, "traceSha256": hashlib.sha256(self.trace).hexdigest(),
                         "mapSha256": hashlib.sha256(self.map).hexdigest(), "selectedStaticMembers": self.members,
                         "runtimeMapSymbols": self.runtime}
        self.manifest = {"version": "0.33.2", "zigVersion": "0.17.1", "sourceCommit": "4"*40,
                         "sources": {"manyan.c": "5"*64}, "patchedManyanSha256": "6"*64,
                         "targets": {"x64": {"name": "manyan.exe", "size": len(self.data), "sha256": self.sha,
                                              "machine": 0x8664}}}

    def verify(self, evidence, trace=None, link_map=None, members=None, runtime=None):
        sbom.verify_observed("x64", self.sha, self.inv, evidence, self.trace if trace is None else trace,
                             self.map if link_map is None else link_map,
                             lambda _: self.members if members is None else members,
                             lambda _: self.runtime if runtime is None else runtime)

    def test_actual_evidence_binding(self):
        self.verify(self.evidence)
        for field in self.evidence:
            mutant = copy.deepcopy(self.evidence)
            mutant[field] = "wrong"
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.verify(mutant)
        for change in [{"trace": b"new"}, {"link_map": b"new"}, {"members": {}}, {"runtime": {}}]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.verify(self.evidence, **change)

    def test_static_and_external_relationships(self):
        doc = sbom.document("x64", self.data, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        self.assertEqual(doc["spdxVersion"], "SPDX-2.3")
        self.assertEqual(doc["packages"][0]["checksums"], [{"algorithm": "SHA256", "checksumValue": self.sha}])
        self.assertEqual(doc["packages"][0]["packageVerificationCode"]["packageVerificationCodeValue"],
                         hashlib.sha1(hashlib.sha1(self.data).hexdigest().encode()).hexdigest())
        self.assertIn("manyan-header-notices.txt", doc["comment"])
        self.assertIn("60ebf98b42d5af8af933e0dc714d199e614b286fd04a7177995d24b40cfedb3e", doc["comment"])
        self.assertEqual(doc["packages"][-1]["name"], "kernel32.dll")
        binary = "SPDXRef-Binary"
        self.assertEqual(doc["SPDXID"], "SPDXRef-DOCUMENT")
        self.assertEqual(doc["documentDescribes"], [binary])
        self.assertCountEqual([p["SPDXID"] for p in doc["packages"]],
                              [binary, "SPDXRef-Manyan", "SPDXRef-MinGW", "SPDXRef-ZigRuntime", "SPDXRef-External-0"])
        self.assertEqual([f["SPDXID"] for f in doc["files"]], ["SPDXRef-Executable"])
        self.assertCountEqual(
            [(r["spdxElementId"], r["relationshipType"], r["relatedSpdxElement"])
             for r in doc["relationships"]],
            [("SPDXRef-DOCUMENT", "DESCRIBES", binary),
             (binary, "CONTAINS", "SPDXRef-Executable"),
             (binary, "GENERATED_FROM", "SPDXRef-Manyan"),
             (binary, "STATIC_LINK", "SPDXRef-MinGW"),
             (binary, "STATIC_LINK", "SPDXRef-ZigRuntime"),
             (binary, "DYNAMIC_LINK", "SPDXRef-External-0")],
        )
        self.assertEqual(doc["packages"][2]["licenseConcluded"], "NOASSERTION")
        self.assertNotIn("versionInfo", doc["packages"][2])
        self.assertEqual(doc["packages"][-1]["licenseConcluded"], "NOASSERTION")
        self.assertNotIn("versionInfo", doc["packages"][-1])

    def test_bad_hash_and_import_fail_closed(self):
        with self.assertRaises(ValueError):
            sbom.document("x64", self.data+b"!", self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        same_size = self.data[:-1] + bytes([self.data[-1] ^ 1])
        with self.assertRaisesRegex(ValueError, "size/hash"):
            sbom.document("x64", same_size, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        modified = bytearray(self.data)
        modified[576:589] = b"not-win.dll\0\0"
        with self.assertRaises(ValueError):
            sbom.system_imports(modified, 0x8664)
        modified = bytearray(self.data)
        struct.pack_into("<II", modified, 88+112+13*8, 0x1000, 32)
        with self.assertRaisesRegex(ValueError, "delay imports"):
            sbom.system_imports(modified, 0x8664)
        with self.assertRaisesRegex(ValueError, "architecture"):
            sbom.system_imports(self.data, 0xaa64)


    def test_signed_predicate_exactness(self):
        doc = sbom.document("x64", self.data, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        result = [{"verificationResult": {"statement": {
            "predicateType": "https://spdx.dev/Document/v2.3", "predicate": doc,
            "subject": [{"digest": {"sha256": self.sha}}]}}}]
        sbom.verify_predicate(result, doc, self.sha)
        for wrong_type in ("https://spdx.dev/Document", "https://spdx.dev/Document/v2.2"):
            statement = result[0]["verificationResult"]["statement"]
            wrong = [{"verificationResult": {"statement": {**statement, "predicateType": wrong_type}}}]
            with self.subTest(predicate_type=wrong_type), self.assertRaises(ValueError):
                sbom.verify_predicate(wrong, doc, self.sha)
        wrong = copy.deepcopy(result)
        wrong[0]["verificationResult"]["statement"]["predicate"]["comment"] = "wrong"
        with self.assertRaisesRegex(ValueError, "exact SPDX"):
            sbom.verify_predicate(wrong, doc, self.sha)
        with self.assertRaisesRegex(ValueError, "subject SHA256"):
            sbom.verify_predicate(result, doc, "0"*64)
        for malformed in ([], [None], [{"verificationResult": None}], [{"verificationResult": {"statement": None}}]):
            with self.assertRaisesRegex(ValueError, "exact SPDX"):
                sbom.verify_predicate(malformed, doc, self.sha)


if __name__ == "__main__":
    unittest.main()
