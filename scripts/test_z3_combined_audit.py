import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import z3_combined_audit as combined
import z3_link_audit as audit

spec = importlib.util.spec_from_file_location("omission", Path(__file__).with_name("observe-z3-msxml-omission.py"))
omission = importlib.util.module_from_spec(spec)
spec.loader.exec_module(omission)


def projected_comments(arch):
    index = json.loads((combined.ROOT.parent / "docs/audit/windows-z3-observed-header-comments.json").read_bytes())
    projected = []
    for row in index["blocks"]:
        paths = set(row["paths"].get(arch, []))
        paths.discard("libc/include/any-windows-any/stdarg.h")
        if "include/stdarg.h" in paths:
            paths.add("libc/include/any-windows-any/stdarg.h")
        if paths:
            projected.append({"paths": sorted(paths), "comment": row["comment"]})
    return projected


def fixture():
    xml = "libc/include/any-windows-any/msxml.h"
    arg = "libc/include/any-windows-any/stdarg.h"
    llvm = {"bytes": 2497, "sha256": omission.LLVM_STDARG_SHA256}
    original = {
        xml: {"bytes": 436210, "sha256": audit.MSXML_HEADER_SHA256},
        arg: {"bytes": 4456, "sha256": omission.STDARG_HEADER_SHA256},
        "include/stdarg.h": llvm,
        "other.h": {"bytes": 42, "sha256": "f" * 64},
    }
    changed = {**original, xml: {"bytes": 72, "sha256": hashlib.sha256(omission.REPLACEMENT).hexdigest()}, arg: llvm}
    baseline = {"headerCount": len(original), "headersSha256": audit.canonical_sha256(original)}
    summary = {}
    for name, path, count in (("msxml", xml, 173), ("stdarg-llvm", arg, 417)):
        summary[name] = {
            "headerPath": path,
            "originalHeaderBytes": original[path]["bytes"], "originalHeaderSha256": original[path]["sha256"],
            "replacementHeaderBytes": changed[path]["bytes"], "replacementHeaderSha256": changed[path]["sha256"],
            "cacheObservation": {"recordCount": count, "unexpectedHeaderPaths": [],
                                 "manifestPaths": [f"global/h/{i}.txt" for i in range(count)],
                                 "headerRecords": [{"path": path, "bytes": changed[path]["bytes"]}]},
        }
    return summary, changed, baseline


class CombinedAuditTests(unittest.TestCase):
    def test_exact_substitutions_and_projected_comments_on_both_architectures(self):
        summary, headers, baseline = fixture()
        for arch in ("x64", "arm64"):
            blocks = projected_comments(arch)
            result = combined.compare_headers(arch, Path("/lib"), summary, headers, blocks, baseline)
            self.assertEqual(result["headersSha256"], audit.canonical_sha256(headers))
            self.assertEqual(result["headerNoticeCount"], 175 if arch == "x64" else 43)
            self.assertNotEqual(result["headersSha256"], result["baselineHeadersSha256"])
            for mutant in (blocks[:-1], projected_comments("arm64" if arch == "x64" else "x64")):
                with self.assertRaisesRegex(RuntimeError, "comments"):
                    combined.compare_headers(arch, Path("/lib"), summary, headers, mutant, baseline)

    def test_missing_duplicate_or_redirected_cache_records_and_changed_inputs_fail(self):
        blocks = projected_comments("x64")
        for key in ("msxml", "stdarg-llvm"):
            for change in (
                lambda row, cache, headers: row.update(originalHeaderSha256="f" * 64),
                lambda row, cache, headers: row.update(replacementHeaderSha256="f" * 64),
                lambda row, cache, headers: cache.update(recordCount=cache["recordCount"] + 1),
                lambda row, cache, headers: cache["manifestPaths"].pop(),
                lambda row, cache, headers: cache.update(manifestPaths=["one.txt"] * cache["recordCount"]),
                lambda row, cache, headers: cache.update(headerRecords=[]),
                lambda row, cache, headers: cache["headerRecords"][0].update(path="/unreviewed/" + row["headerPath"]),
                lambda row, cache, headers: headers.pop(row["headerPath"]),
                lambda row, cache, headers: headers.pop("include/stdarg.h"),
                lambda row, cache, headers: headers[row["headerPath"]].update(bytes=1234),
                lambda row, cache, headers: headers["other.h"].update(sha256="0" * 64),
            ):
                summary, headers, baseline = fixture()
                row = summary[key]
                change(row, row["cacheObservation"], headers)
                with self.subTest(key=key, mutation=change), self.assertRaises(RuntimeError):
                    combined.compare_headers("x64", Path("/lib"), summary, headers, blocks, baseline)

    def test_cache_counts_duplicate_records_within_the_same_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "h").mkdir()
            (root / "h/one.txt").write_text(("72 1 1 hash 1 " + audit.MSXML_HEADER + "\n") * 2)
            result = omission.manifest_observation({"global": root}, set(), exact_path=True)
            self.assertEqual((result["recordCount"], result["manifestsWithMsxml"]), (2, 1))

    def test_ninja_rejects_extra_external_headers_and_binds_each_target(self):
        with tempfile.TemporaryDirectory() as tmp:
            deps = Path(tmp) / "deps.txt"
            target = "a.obj: #deps 1, deps mtime 1 (VALID)\n    /zig/input.h\n"
            deps.write_text(target)
            expected = combined.dependency_graph(deps, Path("/zig"), Path("/work"), "x64")
            for path in ("/unreviewed/include/stdarg.h", "/zig2/input.h"):
                deps.write_text(target.replace("#deps 1", "#deps 2") + f"    {path}\n")
                with self.assertRaisesRegex(RuntimeError, "dependency path"):
                    combined.dependency_graph(deps, Path("/zig"), Path("/work"), "x64")
            for mutant in (target.replace("a.obj", "b.obj"), target.replace("input.h", "another.h")):
                deps.write_text(mutant)
                self.assertNotEqual(combined.dependency_graph(deps, Path("/zig"), Path("/work"), "x64"), expected)
            for mutant in (target + target, target.replace("VALID", "STALE"), target.replace("#deps 1", "#deps 2")):
                deps.write_text(mutant)
                with self.assertRaises(RuntimeError):
                    combined.dependency_graph(deps, Path("/zig"), Path("/work"), "x64")

    def test_distinct_unsigned_predicate_binds_raw_records_and_historical_scope(self):
        summary, headers, baseline = fixture()
        arch = "arm64"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            candidate = root / "z3-5.5.0-windows-arm64.exe"
            candidate.write_bytes(b"fixture")
            digest = audit.digest(candidate)
            report = {"arch": arch, "variant": "combined", "sourceCommit": "c" * 40,
                      "builderExitCode": 0, "outcome": "exact-byte-match", "unchangedLibraryFileCount": 18098,
                      "bytes": 7, "sha256": digest, "headers": summary}
            audit.write_json(root / "observation.json", report)
            deps = root / "variant-ninja-deps.txt"
            deps.write_text(f"a.obj: #deps 1, deps mtime 1 (VALID)\n    {root}/input.h\n")
            graph = combined.dependency_graph(deps, root, root, arch)
            (root / "variant-cache-manifests.tar.gz").write_bytes(b"fixture archive")
            sbom = combined.sbom
            with (patch.dict(sbom.BUILD.PINNED, {arch: (7, digest)}),
                  patch.dict(combined.GRAPH_PINS, {arch: graph}),
                  patch.object(sbom.BUILD, "verify", return_value=["kernel32.dll"]),
                  patch.object(sbom, "link_evidence", return_value=baseline),
                  patch.object(audit, "header_inventory", return_value=(headers, projected_comments(arch)))):
                for key, changed in (("variant", "msxml"), ("sourceCommit", "a" * 40), ("sha256", "b" * 64),
                                     ("builderExitCode", 1), ("unchangedLibraryFileCount", 18097)):
                    mutant = {**report, key: changed}
                    audit.write_json(root / "observation.json", mutant)
                    with self.assertRaisesRegex(RuntimeError, "Combined report.*expected candidate"):
                        combined.audit_candidate(arch, root, candidate, root, mutant, "c" * 40, root)
                    self.assertFalse((root / "combined.spdx.json").exists())
                with self.assertRaisesRegex(RuntimeError, "recorded observation"):
                    combined.audit_candidate(arch, root, candidate, root, report, "c" * 40, root)
                audit.write_json(root / "observation.json", report)
                with patch.dict(combined.GRAPH_PINS, {arch: "0" * 64}), self.assertRaisesRegex(RuntimeError, "dependency graph"):
                    combined.audit_candidate(arch, root, candidate, root, report, "c" * 40, root)
                combined.audit_candidate(arch, root, candidate, root, report, "c" * 40, root)
            doc = json.loads((root / "combined.spdx.json").read_bytes())
            self.assertIn("/z3-combined-audit/", doc["documentNamespace"])
            self.assertEqual(doc["files"][0]["checksums"][1]["checksumValue"], digest)
            packages = {p["SPDXID"]: json.loads(p["comment"]) for p in doc["packages"]
                        if p["SPDXID"] in {"SPDXRef-StaticRuntime", "SPDXRef-ZigToolchain"}}
            self.assertEqual(packages["SPDXRef-StaticRuntime"], baseline)
            zig = packages["SPDXRef-ZigToolchain"]
            self.assertEqual(zig["originalWheelSourceSha256"], sbom.NOTICES.SOURCES)
            self.assertEqual(len(zig["noticeSha256"]), 13)
            evidence = zig["combinedHeaderAudit"]
            for key, filename in (("ninjaDepsSha256", "variant-ninja-deps.txt"),
                                  ("cacheManifestsSha256", "variant-cache-manifests.tar.gz"),
                                  ("observationSha256", "observation.json")):
                self.assertEqual(evidence[key], audit.digest(root / filename))


if __name__ == "__main__":
    unittest.main()
