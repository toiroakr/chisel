import hashlib
import importlib.util
import json
import pathlib
import tempfile
import sys
import unittest
from unittest.mock import patch

from windows_spdx import verify_predicate
from windows_spdx_cases import check_executable

spec = importlib.util.spec_from_file_location("z3_native_sbom", pathlib.Path(__file__).with_name("z3-native-sbom.py"))
sbom = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sbom)


class NativeSBOM(unittest.TestCase):
    def test_predicate_cli_rejects_ambiguous_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            subject, spdx, verification = (root / name for name in ("subject", "spdx", "verified"))
            subject.write_bytes(b"fixture")
            doc = '{"spdxVersion":"SPDX-2.3"}'
            ambiguous = '{"spdxVersion":"SPDX-2.2","spdxVersion":"SPDX-2.3"}'
            statement = {"predicateType": "https://spdx.dev/Document/v2.3",
                         "predicate": json.loads(doc),
                         "subject": [{"digest": {"sha256": hashlib.sha256(b"fixture").hexdigest()}}]}
            result = json.dumps([{"verificationResult": {"statement": statement}}], separators=(",", ":"))
            args = ["sbom", "verify-predicate", "--binary", str(subject),
                    "--spdx", str(spdx), "--verification", str(verification)]
            with patch.object(sys, "argv", args):
                for local, report in ((ambiguous, result), (doc, result.replace(doc, ambiguous))):
                    spdx.write_text(local)
                    verification.write_text(report)
                    with self.subTest(local=local), self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
                        sbom.main()
            for value in ("NaN", "Infinity", "-Infinity"):
                with self.subTest(constant=value), self.assertRaisesRegex(ValueError, "Invalid JSON constant"):
                    sbom.load_unique_json('{"value":' + value + '}')

    def reviewed_notice_pins(self):
        return {
            "licenses/mingw-w64-widl.txt": "53b329c6786982d99d7c5dee71491f3b45b7e1a0a5c9c137188c40ae85d8c27f",
            "licenses/zig-0.15.2-z3-header-notices.txt": "0f1717ddaa307713af1d09792586a19d8cb87d2ce8a5c1df08106d48a2395ea1",
            "licenses/z3-windows-source.txt": "2c90791d4397261e25658fb2ad0bc7c98b292606e55f2cc816f431f38b224d3b",
            "licenses/z3.txt": "59b1d689083906ea906f5e02b4a9cca54988760ee1c8836442d096ae0fdde567",
            "licenses/zig.txt": "5c537d6853e005298a285d508cff9ac7192cea23576c840d485b2b586a7ff177",
            "licenses/mingw-w64.txt": "99a69660981156c21336fdb5661f89341b013c94e4bf9e1c7467b4745718397f",
            "licenses/zig-libcxx.txt": "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b",
            "licenses/zig-libcxxabi.txt": "e2b35be49f7284a45b7baca8fc7b3ab7440e7902392b2528a457816b5bb2a15c",
            "licenses/zig-libunwind.txt": "b5efebcaca80879234098e52d1725e6d9eb8fb96a19fce625d39184b705f7b6d",
            "licenses/zig-mingw-pthread.txt": "7eb3b65bee30a44d64e8773d22c852b0d006b48d84e23efa79c09c4d41d679d5",
            "licenses/zig-mingw-stdarg.txt": "2ada156707ddee3ab5bc5791f3843a3433cd1704b28b6d0bb9b596091fdbce39",
            "licenses/zig-libcxx-unicode.txt": "c9d56d2e6aad661aae3f9e9a15cc3f305e23343e4eb1fdd6b62f6ffa3cc25899",
            "licenses/zig-libcxx-ryu.txt": "416355e159741478a5cb090bbdf108b52d15c3f909a36644a196af520cdaba9e",
            "licenses/zig-windows-runtime.txt": "0119dc20d161fdc1510023a59c9b14a8fdc262497ebcd01e175659b55edbbd98",
        }

    def test_runtime_header_notice_groups_cover_the_reviewed_sources(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        notice = (root / "licenses/zig-windows-runtime.txt").read_bytes()
        self.assertEqual(notice.count(b" * http://msdn.microsoft.com/en-us/library/cc704588.aspx"), 1)
        self.assertEqual(len(sbom.NOTICES.RUNTIME_HEADERS), 21)
        for name, digest in sbom.NOTICES.RUNTIME_HEADERS.items():
            self.assertEqual(sbom.NOTICES.SOURCES[name], digest)
            self.assertEqual(notice.count(f" - {name}\n".encode()), 1)

    def test_runtime_header_attribution_rejects_omissions_and_swapped_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "a.h").write_bytes(b"#ifndef A\n/** first  \n */")
            (root / "b.h").write_bytes(b"/** second */")
            (root / "c.h").write_bytes(b"/** second */")
            paths = {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                     for name in ("a.h", "b.h", "c.h")}
            first = b"Runtime headers:\n - a.h\n\n/** first\n */\n"
            second = b"Runtime headers:\n - b.h\n - c.h\n\n/** second */\n"
            with patch.object(sbom.NOTICES, "RUNTIME_HEADERS", paths):
                check = sbom.NOTICES.verify_runtime_headers
                check(root, first + second)
                for candidate in (first, first + second + first,
                                  first.replace(b"a.h", b"b.h") + second.replace(b"b.h", b"a.h"),
                                  first + second.replace(b"second", b"incomplete")):
                    with self.assertRaises(RuntimeError):
                        check(root, candidate)
                (root / "a.h").write_bytes(b"/** first\n */")
                with self.assertRaises(RuntimeError):
                    check(root, first + second)

    def test_floating_charconv_credit_is_separate_from_the_ryu_grant(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        notice = (root / "licenses/zig-windows-runtime.txt").read_text()
        paths = ("lib/libcxx/src/charconv.cpp", "lib/libcxx/src/include/to_chars_floating_point.h")
        credit = ("// Copyright (c) Microsoft Corporation.\n"
                  "// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception\n")
        self.assertEqual(notice.count("\n".join(paths) + "\n\n" + credit), 1)
        for path in paths:
            self.assertIn(path, sbom.NOTICES.SOURCES)

    def test_exact_audited_notice_pins(self):
        self.assertEqual(sbom.NOTICES.NOTICES, self.reviewed_notice_pins())

    def test_rust_notice_covers_both_standard_library_ports(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        runtime = (root / "licenses/zig-windows-runtime.txt").read_bytes()
        _, section = runtime.split(b"Zig standard-library ports (rust)\nSource files:\n")
        paths, text = section.split(b"Upstream license:", 1)
        self.assertEqual(paths, b" - lib/std/math/log10.zig\n - lib/std/math/powi.zig\n")
        start = text.index(b"Permission is hereby granted")
        self.assertEqual(hashlib.sha256(text[start:start + 1023]).hexdigest(),
                         "23f18e03dc49df91622fe2a76176497404e46ced8a715d9d2b67a7446571cca3")
        self.assertEqual(sbom.NOTICES.SOURCES["lib/std/math/powi.zig"],
                         "81931a13d057ec60b7f91bac57b4bc6d23d8fa85884be610ad17c97232b55ff3")

    def test_winpthreads_includes_verbatim_upstream_copying(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        notice = (root / "licenses/zig-mingw-pthread.txt").read_bytes()
        _, source = notice.split(b"--- BEGIN winpthreads COPYING ---\n")
        data, tail = source.split(b"--- END winpthreads COPYING ---\n")
        self.assertEqual(tail, b"")
        self.assertEqual(len(data), 2883)
        self.assertEqual(hashlib.sha256(data).hexdigest(),
                         "63263614cdd29f2f93cba85e992f041b31f9fc7b4033692f31269489a8a1b177")

    def test_managed_cache_notice_manifest_matches_independent_audited_pins(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        manifest = json.loads((root / "src/z3-notices.json").read_text())
        self.assertEqual(set(manifest), {"version", "windows"})
        self.assertEqual(manifest["version"], "5.5.0")
        pins = self.reviewed_notice_pins()
        self.assertEqual(len(manifest["windows"]), 14)
        expected = []
        for source, digest in sorted(pins.items()):
            original = (root / source).read_bytes()
            self.assertEqual(hashlib.sha256(original).hexdigest(), digest)
            name = "Z3-SOURCE-NOTICES.txt" if source == "licenses/z3-windows-source.txt" else pathlib.Path(source).name
            expected.append({"source": source, "cacheName": name, "size": len(original), "sha256": digest})
        self.assertEqual(manifest["windows"], expected)
        guide = (root / "licenses/README.md").read_text().split("## Windows Z3 ", 1)[1].split("\n## ", 1)[0]
        for source in pins:
            with self.subTest(source=source):
                self.assertIn(f"]({pathlib.Path(source).name})", guide)

    def test_notice_rejects_coordinated_checksum_replacement(self):
        pins = self.reviewed_notice_pins()
        root = pathlib.Path(__file__).resolve().parents[1]
        files = {pathlib.Path(name).name: root / name for name in pins}
        self.assertEqual(len(files), 14)
        sbom.verify_notice_assets(files, pins)
        with tempfile.TemporaryDirectory() as tmp:
            for name, original in files.items():
                with self.subTest(name=name):
                    modified = pathlib.Path(tmp) / name
                    modified.write_bytes(original.read_bytes() + b"!")
                    with self.assertRaisesRegex(ValueError, "independent audited pin"):
                        sbom.verify_notice_assets({**files, name: modified}, pins)
                    missing = files.copy()
                    del missing[name]
                    with self.assertRaisesRegex(ValueError, "independent audited pin"):
                        sbom.verify_notice_assets(missing, pins)

    def assert_dependency_graph(self, result):
        root = "SPDXRef-Binary"
        self.assertEqual(result["SPDXID"], "SPDXRef-DOCUMENT")
        self.assertEqual(result["documentDescribes"], [root])
        self.assertEqual([f["SPDXID"] for f in result["files"]], ["SPDXRef-Executable"])
        tools = ["SPDXRef-ZigToolchain", "SPDXRef-CMake", "SPDXRef-Ninja"]
        dlls = {"SPDXRef-SystemDLL-0": "advapi32.dll", "SPDXRef-SystemDLL-1": "kernel32.dll"}
        self.assertCountEqual([p["SPDXID"] for p in result["packages"]],
                              [root, "SPDXRef-Z3Source", "SPDXRef-StaticRuntime", *tools, *dlls])
        self.assertEqual({p["SPDXID"]: p["name"] for p in result["packages"] if p["SPDXID"] in dlls}, dlls)
        # Build dependencies point toward the root. All other inputs point out from it.
        self.assertCountEqual(
            [(r["spdxElementId"], r["relationshipType"], r["relatedSpdxElement"])
             for r in result["relationships"]],
            [("SPDXRef-DOCUMENT", "DESCRIBES", root),
             (root, "CONTAINS", "SPDXRef-Executable"),
             (root, "GENERATED_FROM", "SPDXRef-Z3Source"),
             (root, "STATIC_LINK", "SPDXRef-StaticRuntime"),
             *((tool, "BUILD_DEPENDENCY_OF", root) for tool in tools),
             *((root, "DYNAMIC_LINK", dll) for dll in dlls)],
        )

    def test_decimal_table_source_credits_on_both_architectures(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        pins = json.loads((root / "scripts/z3-link-audit-pins.json").read_bytes())
        for arch in ("arm64", "x64"):
            matches = pins["architectures"][arch]["runtimeDataMatches"]["libcxxDecimalTables"]
            table, = [row for row in matches if row["name"] == "DETAILED_POWERS_OF_TEN"]
            self.assertEqual(table["sha256"], "3f7be0defb24b49fe3018d816f7ea9aa84b406be6b25788b19dd9c41660fed20")
        runtime = (root / "licenses/zig-windows-runtime.txt").read_bytes()
        for name, copyright_line, checksum in (
            (b"Go 1.16", b"Copyright 2020 The Go Authors. All rights reserved.",
             "2d36597f7117c38b006835ae7f537487207d8ec407aa9d9980794b2030cbc067"),
            (b"Wuffs", b"Copyright 2020 The Wuffs Authors.",
             "0d542e0c8804e39aa7f37eb00da5a762149dc682d7829451287e11b938e94594"),
        ):
            before, rest = runtime.split(b"--- BEGIN " + name + b" LICENSE ---\n")
            self.assertTrue(before.endswith(copyright_line + b"\n\n"))
            text, _ = rest.split(b"--- END " + name + b" LICENSE ---\n")
            self.assertEqual(hashlib.sha256(text).hexdigest(), checksum)

    def test_exp2_table_notice_for_both_architectures(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        pins = json.loads((root / "scripts/z3-link-audit-pins.json").read_bytes())
        for arch in ("arm64", "x64"):
            tables = pins["architectures"][arch]["runtimeMatches"]["compilerRuntimeData"]
            table, = [row for row in tables if row["array"] == "exp2dt"]
            self.assertEqual(table["sha256"], "19876a7d5a51022bcc6f12a056ef2195f77efc54ac642443aabbf39e38165551")
        runtime = (root / "licenses/zig-windows-runtime.txt").read_bytes()
        heading = b"===== musl-1.1.19/src/math/exp2.c =====\n"
        self.assertEqual(runtime.count(heading), 1)
        credit = runtime.split(heading)[1].split(b"\n=====", 1)[0]
        self.assertEqual(hashlib.sha256(credit).hexdigest(),
                         "38c4392be0525d861889628b940b1192b014ebb180b8c801e4e74d3518c11ac1")

    def test_llvm_8_compiler_rt_terms_cover_both_referenced_ports(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        runtime = (root / "licenses/zig-windows-runtime.txt").read_bytes()
        heading = (b"Source files:\n - lib/compiler_rt/emutls.zig\n - lib/compiler_rt/powiXf2.zig\n"
                   b"Source: https://github.com/llvm-mirror/compiler-rt/blob/"
                   b"df52202e77b13320eb05f29519a0b4eed1d31349/LICENSE.TXT\n\n")
        self.assertEqual(runtime.count(heading), 1)
        license_bytes = runtime.split(heading)[1][:4289]
        self.assertEqual(hashlib.sha256(license_bytes).hexdigest(),
                         "dd27f8c290bcdc8368549cd7cd98710a9dbdc34122f2e096a1edb97824ed4148")

    def test_observed_header_grants_and_attribution_in_candidate_notices(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        blocks = json.loads((root / "docs/audit/windows-z3-observed-header-comments.json").read_bytes())["blocks"]
        pthread = (root / "licenses/zig-mingw-pthread.txt").read_text()
        runtime = (root / "licenses/zig-windows-runtime.txt").read_text()
        grants = [block for block in blocks if "Permission is hereby granted" in block["comment"]
                  and "UNICODE, INC." not in block["comment"]]
        self.assertEqual(len(grants), 6)
        self.assertEqual(sum("arm64" in b["paths"] for b in grants), 2)
        for block in grants:
            text = block["comment"]
            # Compare the full grant and disclaimer, removing only C comment
            # decoration and wrapping. Four Clang intrinsics have no author line.
            start = text.index("Permission is hereby granted")
            end = text.rindex("THE SOFTWARE.") + len("THE SOFTWARE.")
            terms = " ".join(line.lstrip().removeprefix("*") for line in text[start:end].splitlines())
            self.assertIn(" ".join(terms.split()), " ".join(pthread.split()))
            for line in text[:start].splitlines():
                if "Copyright" in line:
                    self.assertIn(" ".join(line.split()), pthread)
        ntess, = [b["comment"] for b in blocks if "NTESS" in b["comment"]]
        self.assertIn(ntess[ntess.index("//       Copyright"):ntess.index("software.") + len("software.")], runtime)

    def test_link_evidence_binds_exact_architecture_and_historical_sources(self):
        pins = json.loads(pathlib.Path(__file__).with_name("z3-link-audit-pins.json").read_text())
        for arch, counts in (("x64", (110, 106, 340, 1200, 177)), ("arm64", (107, 103, 337, 1068, 45))):
            with self.subTest(arch=arch):
                digest = sbom.BUILD.PINNED[arch][1]
                evidence = sbom.link_evidence(arch, digest)
                for key, value in pins["architectures"][arch].items():
                    self.assertEqual(evidence[key], value)
                sources = evidence["sourceSha256RelativeToZigLib"]
                mapped = evidence["mappedArchiveSources"]
                self.assertEqual((evidence["selectedMemberCount"], len(mapped), len(sources),
                                  evidence["headerCount"], evidence["headerNoticeCount"]), counts)
                self.assertEqual(evidence["observedRun"], 51413914248)
                self.assertEqual(evidence["archiveMapObservedRun"], 51636054363)
                self.assertEqual(evidence["directCrtObservedRun"], 51636054363)
                self.assertEqual(evidence["runtimeRangesObservedRun"], 51670448794)
                self.assertEqual(evidence["runtimeInputSectionsObservedRun"], 51783163392)
                self.assertEqual(evidence["runtimeDataSectionsObservedRun"], 51788337161)
                data = evidence["runtimeDataSections"]
                self.assertEqual((data["count"], data["fileBytes"], data["zeroFillBytes"], data["labels"]),
                                 (2205, 278432, 9012, 1465) if arch == "x64" else (1658, 253514, 8972, 1456))
                sections = evidence["runtimeInputSections"]
                totals = tuple(sum(group[key] for group in sections["byLibrary"].values())
                               for key in ("count", "bytes", "labels", "textStarts", "outsideRanges"))
                self.assertEqual(totals, (829, 517674, 2273, 2035, 2) if arch == "x64"
                                 else (824, 503368, 2260, 2026, 709))
                self.assertEqual((sections["count"], sections["bytes"]), totals[:2])
                ranges = evidence["runtimeRanges"]
                self.assertEqual((ranges["textStarts"], ranges["matchedStarts"], ranges["bytes"]),
                                 (2035, 2029, 508124) if arch == "x64" else (2026, 1313, 468540))
                crt = evidence["directCrt"]
                self.assertEqual(crt["entryRva"], 0x15B0EA0 if arch == "x64" else 0x143385C)
                self.assertEqual(crt["fileBacked"], {".text": 11, ".rdata": 20})
                self.assertEqual(crt["zeroFilled"], {".data": 7})
                locations = evidence["archiveMap"]
                self.assertEqual(locations["rows"], 3700 if arch == "x64" else 3678)
                self.assertEqual(locations["zeroFilled"], {".data": 173})
                self.assertEqual(locations["unmappedMembers"], ["libmingw32:pseudo-reloc-list.obj"])
                self.assertEqual(evidence["headerNoticeObservedRun"], 51425583504)
                self.assertEqual(len(evidence["headersWithoutMatchedComments"]), 6)
                self.assertEqual(len(evidence["runtimeSourceCandidates"]), 234)
                self.assertEqual(set(sources), set(mapped.values()) | set(pins["runtimeSourceCandidates"]))
                self.assertEqual(sources, {p: pins["sources"][p]["sha256"] for p in sources})
                self.assertFalse(set(sources) & set(pins["zeroSizeCompilerRtTestPlaceholders"]))
                for other in ("0" * 64, sbom.BUILD.PINNED["arm64" if arch == "x64" else "x64"][1]):
                    with self.assertRaisesRegex(ValueError, "No reviewed link audit"):
                        sbom.link_evidence(arch, other)
                with patch.dict(sbom.NOTICES.SOURCES, {"lib/libc/mingw/gdtoa/misc.c": "0" * 64}):
                    with self.assertRaisesRegex(ValueError, "Inconsistent source digest"):
                        sbom.link_evidence(arch, digest)

    def test_matched_runtime_data_and_code_in_static_runtime_package(self):
        for arch, sizes in (("arm64", (152, 28)), ("x64", (218, 48))):
            with self.subTest(arch=arch):
                evidence = sbom.link_evidence(arch, sbom.BUILD.PINNED[arch][1])
                self.assertEqual(evidence["runtimeMatchesObservedRun"], 51806121365)
                matches = evidence["runtimeMatches"]
                self.assertEqual(set(matches), {"compilerRuntimeData", "mingwData", "contextSave", "stackProbe"})
                records = []
                for key, count, size in (("compilerRuntimeData", 5, 6952), ("mingwData", 6, 806)):
                    rows = matches[key]
                    self.assertEqual(len(rows), count)
                    self.assertEqual(sum(r["bytes"] for r in rows), size)
                    for row in rows:
                        self.assertEqual(row["sourceSha256"], evidence["sourceSha256RelativeToZigLib"][row["source"]])
                    records.extend(rows)
                for key, size in zip(("contextSave", "stackProbe"), sizes):
                    self.assertEqual(matches[key]["bytes"], size)
                    records.append(matches[key])
                self.assertEqual(evidence["runtimeDataMatchesObservedRun"], 51864415819)
                data = evidence["runtimeDataMatches"]
                self.assertEqual(set(data), {"libcxxRyuData", "libcxxDecimalTables", "gdtoaTables", "mathErrors"})
                ryu = data["libcxxRyuData"]
                self.assertEqual(ryu["sourceSha256"], sbom.NOTICES.SOURCES["lib/" + ryu["source"]])
                self.assertEqual([r["bytes"] for r in ryu["tables"]], [128, 29376, 138, 69, 75192])
                self.assertEqual([r["bytes"] for r in data["gdtoaTables"]],
                                 [92, 16] if arch == "x64" else [92])
                self.assertEqual(data["mathErrors"]["bytes"], 300)
                prefix, = [r for r in matches["mingwData"] if r["source"] == data["mathErrors"]["source"]]
                self.assertEqual(prefix["bytes"], 274)
                self.assertEqual(prefix["offset"], data["mathErrors"]["offset"])
                self.assertEqual(prefix["rva"], data["mathErrors"]["rva"])
                records.remove(prefix)
                records.extend(ryu["tables"])
                decimal = data["libcxxDecimalTables"]
                self.assertEqual([r["bytes"] for r in decimal], [4672, 5216, 11136, 309, 184, 39, 44, 248, 376])
                for row in decimal:
                    if row["name"] == "DETAILED_POWERS_OF_TEN":
                        self.assertEqual(row["sourceSha256"],
                                         "56a424bbf240418011f27658f52503874e89b7853231e76435c5084227da1b75")
                    else:
                        self.assertEqual(row["sourceSha256"], sbom.NOTICES.SOURCES["lib/" + row["source"]])
                records.extend(decimal)
                for row in [data["mathErrors"], *data["gdtoaTables"]]:
                    self.assertEqual(row["sourceSha256"], evidence["sourceSha256RelativeToZigLib"][row["source"]])
                    records.append(row)
                end = 0
                for record in sorted(records, key=lambda row: row["offset"]):
                    self.assertGreaterEqual(record["offset"], end)
                    self.assertGreater(record["bytes"], 0)
                    self.assertRegex(record["sha256"], r"^[a-f0-9]{64}$")
                    end = record["offset"] + record["bytes"]
                    self.assertLessEqual(end, sbom.BUILD.PINNED[arch][0])

    def test_source_object_inventory_matches_the_reviewed_replays(self):
        for arch, digest in {
            "x64": "6ad8f8cae08b0c71c454d11b826a5ae4d5d0b8813179e64b9bde50f305bf8a47",
            "arm64": "6c7e586209db055dfb8c7565b20a7d2093908cd640b698eb4b5c4c55367fcf1c",
        }.items():
            with self.subTest(arch=arch):
                evidence = sbom.link_evidence(arch, sbom.BUILD.PINNED[arch][1])
                self.assertEqual(evidence["sourceObjectsObservedRun"], 51884038336)
                self.assertEqual(evidence["sourceObjects"], {"count": 904, "sha256": digest})

    def test_runtime_references_bind_code_and_storage_to_the_exact_candidate(self):
        for arch, code_size, exit_size in (("x64", 13, 22), ("arm64", 12, 8)):
            with self.subTest(arch=arch):
                evidence = sbom.link_evidence(arch, sbom.BUILD.PINNED[arch][1])
                self.assertEqual(evidence["runtimeReferencesObservedRun"], 51874776849)
                refs = evidence["runtimeReferences"]
                self.assertEqual(set(refs), {"stdioOptions", "crtExit"} | ({"x64HalfSites"} if arch == "x64" else set()))
                rows = refs["stdioOptions"]
                self.assertEqual(len({r["rva"] for r in rows}), 2)
                self.assertEqual(len({r["accessorRva"] for r in rows}), 2)
                self.assertEqual(len(rows), 2)
                for row, name, value in zip(rows, ("printf", "scanf"), (0x24, 2)):
                    path = f"libc/mingw/stdio/ucrt___local_stdio_{name}_options.c"
                    self.assertEqual(row["source"], path)
                    self.assertEqual(row["sourceSha256"], evidence["sourceSha256RelativeToZigLib"][path])
                    self.assertEqual(row["accessorBytes"], code_size)
                    self.assertEqual(row["bytes"], 8)
                    self.assertEqual(row["sha256"], hashlib.sha256(value.to_bytes(8, "little")).hexdigest())
                self.assertEqual(refs["crtExit"]["bytes"], exit_size)
                if arch == "x64":
                    sites = refs["x64HalfSites"]
                    half, = [r for r in evidence["runtimeMatches"]["compilerRuntimeData"] if r["array"] == "half"]
                    self.assertEqual(sites["expOffset"], half["offset"])
                    self.assertNotEqual(sites["poolOffset"], sites["expOffset"])

    def test_ryu_header_digest_must_match_the_candidate_notice_inventory(self):
        path = "lib/libcxx/src/include/ryu/d2fixed_full_table.h"
        with patch.dict(sbom.NOTICES.SOURCES, {path: "0" * 64}):
            with self.assertRaisesRegex(ValueError, "Ryu header digest"):
                sbom.link_evidence("arm64", sbom.BUILD.PINNED["arm64"][1])

    def test_link_evidence_rejects_changed_or_ambiguous_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            scripts = root / "scripts"
            scripts.mkdir()
            (root / "docs/audit").mkdir(parents=True)
            for relative in ("scripts/z3-link-audit-pins.json", "docs/audit/windows-z3-observed-header-comments.json"):
                path = root / relative
                original = (sbom.ROOT.parent / relative).read_bytes()
                path.write_bytes(original)
                with patch.object(sbom, "ROOT", scripts):
                    for mutant in (b'{}', b'{"x":true,"x":false}'):
                        path.write_bytes(mutant)
                        with self.subTest(path=relative, mutant=mutant), self.assertRaisesRegex(
                                ValueError, "Changed reviewed link-audit evidence|Duplicate JSON key"):
                            sbom.link_evidence("x64", sbom.BUILD.PINNED["x64"][1])
                path.write_bytes(original)

    def test_scope_dependencies_binary_and_requirements_pin(self):
        requirements = pathlib.Path(__file__).with_name("z3-windows-build-requirements.txt").read_bytes()
        actual = hashlib.sha256(requirements).hexdigest()
        self.assertEqual(actual, "d428dcea0c1400066c678667a123794a117ba99385d75d33b36ca08ae42fa3fc")
        self.assertEqual(sbom.REQUIREMENTS_SHA, actual)
        self.assertEqual(sbom.BUILD.PINNED["x64"], (34695680, "fa86ed7f18bc4e89f40cf8a4a6f0d4dca6672edc183265b3f838a666d73536f0"))
        self.assertEqual(sbom.BUILD.PINNED["arm64"], (32656896, "c1598fdaf3cbf8f319745b55ae73a1e6ae913a23b3fdb1ad190030fe4e534aa0"))
        for arch, binary, digest in (
            ("x64", b'fixture-x64', "d9185110e1e3e76d1397534f8af0e63b10e064d7bb2a121a56929ea2de3140f5"),
            ("arm64", b'fixture-arm64', "554a93c77f0a4d50fabbdc3ed7bd01638f092ce082f2d54d866d659d662bfd77"),
        ):
            with self.subTest(arch=arch):
                with (patch.dict(sbom.BUILD.PINNED, {arch: (len(binary), digest)}),
                      patch.dict(sbom.LINK_SUBJECTS, {arch: digest})):
                    args = (binary, arch, ["advapi32.dll", "kernel32.dll"], "a"*40, "2026-12-24T00:00:00Z", actual)
                    result = sbom.document(*args)
                    self.assert_dependency_graph(result)
                    runtime = next(p for p in result["packages"] if p["SPDXID"] == "SPDXRef-StaticRuntime")
                    self.assertEqual(json.loads(runtime["comment"]), sbom.link_evidence(arch, digest))
                    self.assertNotIn("checksums", runtime)
                    self.assertEqual(result["files"][0]["checksums"][1]["checksumValue"], digest)
                    self.assertEqual(result["files"][0]["fileName"], "./z3-5.5.0-windows-"+arch+".exe")
                    source = next(p for p in result["packages"] if p["SPDXID"] == "SPDXRef-Z3Source")
                    self.assertEqual(source["versionInfo"], "5.5.0")
                    self.assertEqual(source["licenseDeclared"], "MIT")
                    self.assertEqual(source["downloadLocation"], "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/z3-5.5.0-source.tar.gz")
                    self.assertEqual(source["checksums"], [{"algorithm": "SHA256", "checksumValue": "ae601820dab340a831df42f7d2f74ff13a523a2616dcec98002b0fb66db2c83d"}])
                    zig = next(p for p in result["packages"] if p["SPDXID"] == "SPDXRef-ZigToolchain")
                    self.assertEqual(zig["versionInfo"], "0.15.2")
                    claims = json.loads(zig["comment"])
                    self.assertEqual(claims["requirementsSha256"], actual)
                    self.assertEqual(claims["noticeSha256"], self.reviewed_notice_pins())
                    self.assertEqual(next(p for p in result["packages"] if p["SPDXID"] == "SPDXRef-CMake")["versionInfo"], "4.5.1")
                    self.assertEqual(next(p for p in result["packages"] if p["SPDXID"] == "SPDXRef-Ninja")["versionInfo"], "1.13.2")
                    self.assertTrue(all(p["licenseConcluded"] == "NOASSERTION" for p in result["packages"]))
                    with self.assertRaisesRegex(ValueError, "build requirements"):
                        sbom.document(*args[:-1], hashlib.sha256(requirements + b"!").hexdigest())
                    with self.assertRaisesRegex(ValueError, "Candidate size/hash"):
                        sbom.document(b"changed", *args[1:])
                    with self.assertRaisesRegex(ValueError, "Candidate size/hash"):
                        sbom.document(binary, "arm64" if arch == "x64" else "x64", *args[2:])
                    for imports in ([], ["private.dll"], ["kernel32.dll", "kernel32.dll"],
                                    ["kernel32.dll", "advapi32.dll"]):
                        with self.subTest(imports=imports), self.assertRaisesRegex(ValueError, "unexpected system DLL"):
                            sbom.document(binary, arch, imports, *args[3:])

    def test_signing_job_reproduces_the_unsigned_inventory(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as tmp:
            candidate = pathlib.Path(tmp) / "candidate"
            candidate.mkdir()
            for name in self.reviewed_notice_pins():
                (candidate / pathlib.Path(name).name).write_bytes((root / name).read_bytes())
            readme = candidate / "README-licenses.md"
            readme.write_bytes((root / "licenses/README.md").read_bytes())
            pins = {}
            for arch in ("x64", "arm64"):
                binary = candidate / f"z3-5.5.0-windows-{arch}.exe"
                data = f"fixture-{arch}".encode()
                binary.write_bytes(data)
                pins[arch] = (len(data), hashlib.sha256(data).hexdigest())

            def seal():
                assets = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in candidate.iterdir()
                          if p.name != "SHA256SUMS"}
                sums = "".join(f"{value}  {name}\n" for name, value in sorted(assets.items())).encode()
                (candidate / "SHA256SUMS").write_bytes(sums)
                return {**assets, "SHA256SUMS": hashlib.sha256(sums).hexdigest()}

            expected = seal()
            with (patch.object(sbom.BUILD, "verify", return_value=["kernel32.dll"]),
                  patch.dict(sbom.BUILD.PINNED, pins),
                  patch.dict(sbom.LINK_SUBJECTS, {k: v[1] for k, v in pins.items()})):
                created = "2026-12-24T02:03:04Z"
                for directory in ("unsigned", "signing"):
                    sbom.generate(candidate, pathlib.Path(tmp) / directory, "a" * 40, created)
                for arch in pins:
                    name = f"z3-5.5.0-windows-{arch}.exe.spdx.json"
                    unsigned = (pathlib.Path(tmp) / "unsigned" / name).read_bytes()
                    doc = json.loads(unsigned)
                    self.assertEqual(doc["creationInfo"]["created"], created)
                    binary, = [p for p in doc["packages"] if p["SPDXID"] == "SPDXRef-Binary"]
                    with self.subTest(arch=arch):
                        self.assertEqual(json.loads(binary["comment"])["candidateAssetSha256"], expected)
                    self.assertEqual(unsigned, (pathlib.Path(tmp) / "signing" / name).read_bytes())

                    report = pathlib.Path(tmp) / "report.json"
                    exe = name.removesuffix(".spdx.json")
                    statement = {"_type": "https://in-toto.io/Statement/v1",
                                 "predicateType": "https://spdx.dev/Document/v2.3", "predicate": doc,
                                 "subject": [{"name": exe, "digest": {"sha256": pins[arch][1]}}]}
                    report.write_text(json.dumps([{"verificationResult": {"statement": statement}}]))
                    args = ["sbom", "verify-predicate", "--binary", str(candidate / exe),
                            "--spdx", str(pathlib.Path(tmp) / "unsigned" / name), "--verification", str(report),
                            "--candidate", str(candidate)]
                    with patch.object(sys, "argv", args):
                        sbom.main()
                        sums = candidate / "SHA256SUMS"
                        sums.write_bytes(b"".join(reversed(sums.read_bytes().splitlines(keepends=True))))
                        with self.assertRaisesRegex(ValueError, "differ from signed inventory"):
                            sbom.main()
                        seal()

                for value in ("invalid", "2026-12-4T02:03:04Z", "2026-12-24T2:03:04Z",
                              "2026-02-29T02:03:04Z", "2026-12-24T02:03:04+00:00",
                              "2026-12-24T02:03:04Z\n"):
                    with self.subTest(created=value), self.assertRaises(ValueError):
                        sbom.generate(candidate, pathlib.Path(tmp) / "invalid", "a" * 40, value)
                    self.assertFalse((pathlib.Path(tmp) / "invalid").exists())

                for arch in pins:
                    exe = candidate / f"z3-5.5.0-windows-{arch}.exe"
                    original = exe.read_bytes()
                    with self.subTest(arch=arch):
                        exe.write_bytes(original[:-1] + b"!")
                        seal()
                        with self.assertRaisesRegex(ValueError, "Candidate size/hash"):
                            sbom.candidate_hashes(sbom.PUBLISH.verify_checksums(candidate))
                        exe.write_bytes(original)

                readme.write_bytes(readme.read_bytes() + b"!")
                seal()
                sbom.PUBLISH.verify_checksums(candidate)
                with self.assertRaisesRegex(ValueError, "README-licenses.md"):
                    sbom.generate(candidate, pathlib.Path(tmp) / "changed", "a" * 40, created)
                self.assertFalse((pathlib.Path(tmp) / "changed").exists())

    def test_consumer_checks_executable_identity(self):
        data = b"fixture-x64"
        digest = hashlib.sha256(data).hexdigest()
        with patch.dict(sbom.LINK_SUBJECTS, {"x64": digest}), patch.dict(sbom.BUILD.PINNED, {"x64": (len(data), digest)}):
            doc = sbom.document(data, "x64", ["kernel32.dll"], "a"*40, "2026-12-24T00:00:00Z", sbom.REQUIREMENTS_SHA)
            check_executable(self, sbom.main, data, doc)

    def test_verified_spdx_distinguishes_boolean_from_number(self):
        sha = "a" * 64

        def verified(predicate):
            return {"verificationResult": {"statement": {
                "predicateType": "https://spdx.dev/Document/v2.3",
                "_type": "https://in-toto.io/Statement/v1", "subject": [{"name": "solver.exe", "digest": {"sha256": sha}}], "predicate": predicate}}}

        for flag in (True, False):
            expected = {"spdxVersion": "SPDX-2.3", "packages": [{"filesAnalyzed": flag}]}
            reordered = {"packages": expected["packages"], "spdxVersion": "SPDX-2.3"}
            verify_predicate([verified(reordered)], expected, sha, "solver.exe")
            wrong = {**expected, "packages": [{"filesAnalyzed": int(flag)}]}
            with self.subTest(flag=flag), self.assertRaises(ValueError):
                verify_predicate([verified(wrong)], expected, sha, "solver.exe")
        for invalid in (None, {}, {"spdxVersion": "SPDX-2.2"}):
            valid = {"spdxVersion": "SPDX-2.3"}
            with self.subTest(predicate=invalid), self.assertRaises(ValueError):
                verify_predicate([verified(invalid)], valid, sha, "solver.exe")
            with self.subTest(local=invalid), self.assertRaisesRegex(ValueError, "Invalid expected SPDX"):
                verify_predicate([verified(valid)], invalid, sha, "solver.exe")

    def test_exact_verified_predicate(self):
        expected = {"spdxVersion": "SPDX-2.3", "comment": "observed only"}
        sha = "a"*64
        result = [{"verificationResult": {"statement": {
            "predicateType": "https://spdx.dev/Document/v2.3", "_type": "https://in-toto.io/Statement/v1", "subject": [{"name": "solver.exe", "digest": {"sha256": sha}}], "predicate": expected}}}]
        verify_predicate(result, expected, sha, "solver.exe")
        statement = result[0]["verificationResult"]["statement"]
        for extra in ("b"*64, sha):
            subjects = [*statement["subject"], {"digest": {"sha256": extra}}]
            wrong = [{"verificationResult": {"statement": {**statement, "subject": subjects}}}]
            with self.subTest(extra=extra), self.assertRaisesRegex(ValueError, "subject SHA256"):
                verify_predicate(wrong, expected, sha, "solver.exe")
        for changed in ({**expected, "extra": True}, {**expected, "comment": "altered"}):
            wrong = [{"verificationResult": {"statement": {**statement, "predicate": changed}}}]
            with self.subTest(predicate=changed), self.assertRaisesRegex(ValueError, "exact SPDX document"):
                verify_predicate(wrong, expected, sha, "solver.exe")
        for wrong_type in ("https://spdx.dev/Document", "https://spdx.dev/Document/v2.2"):
            wrong = [{"verificationResult": {"statement": {**statement, "predicateType": wrong_type}}}]
            with self.subTest(predicate_type=wrong_type), self.assertRaises(ValueError):
                verify_predicate(wrong, expected, sha, "solver.exe")
        with self.assertRaisesRegex(ValueError, "exact SPDX document"):
            verify_predicate(result, {**expected, "comment": "changed"}, sha, "solver.exe")
        with self.assertRaisesRegex(ValueError, "subject SHA256"):
            verify_predicate(result, expected, "b"*64, "solver.exe")


if __name__ == "__main__":
    unittest.main()

