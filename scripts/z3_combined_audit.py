"""Read-only comparison of the combined Z3 experiment against the original replay."""
import datetime
import importlib.util
import json
import re
import tarfile
from pathlib import Path

import z3_link_audit as audit

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("z3_native_sbom", ROOT / "z3-native-sbom.py")
sbom = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sbom)

# Historical paired build 51533251319, artifacts 17748246289 and 17748541224.
# Paths are relative to the Zig lib directory. Count raw records, including
# duplicate entries in one manifest, independently of the unique-path summary.
WINDOWS_STDARG = "libc/include/any-windows-any/stdarg.h"
LLVM_STDARG = "include/stdarg.h"
SUBSTITUTIONS = {
    "msxml": {
        "headerPath": "libc/include/any-windows-any/msxml.h",
        "originalHeaderBytes": 436210,
        "originalHeaderSha256": "de47b809f1239080b4d57ed9a1686d77f4cb91e0e6d5025c51f90ce363e4d0eb",
        "replacementHeaderBytes": 72,
        "replacementHeaderSha256": "704d206620dd198e85a855a914a930258cfa60097f7351fd7c574a14786d7260",
        "recordCount": 173,
    },
    "stdarg-llvm": {
        "headerPath": WINDOWS_STDARG,
        "originalHeaderBytes": 4456,
        "originalHeaderSha256": "a8d9a1579cba5e022684e5b01b6a210a3939a6513f3a5edb7590bd3fb5b18f4b",
        "replacementHeaderBytes": 2497,
        "replacementHeaderSha256": "ce6e43d79dc89b50208ecf259b1ffd519f5a78cd3a2c7fcaac6386f376b89fef",
        "recordCount": 417,
    },
}
# Derived from the reviewed comment index. Remove the two Windows stdarg
# comments and add that path to the already observed LLVM stdarg block.
COMMENT_PINS = {
    "x64": (175, "23f71368c7ca203b458440268480e0789b9f347410d3b3197d46745a70aa2118"),
    "arm64": (43, "ae6ae2d549656a00c859dc60fa87bcf04c5d8ee581b0366c342d21d844ee67bb"),
}


GRAPH_PINS = {
    "x64": "ce0deceea6bb495c493e312391581ab95a00821669d29b117ce8e19e05d060bf",
    "arm64": "ff900a34ae53eebfb91f80d69602607724a3033c040a52359a7c3660eaf1f3e6",
}


CACHE_PINS = {
    "x64": "773cc5bfcc242e46e5e0074196626182852533252e28efe5f074a7585a34b584",
    "arm64": "854866b6b17f00255c008e810745c9ff923dbadd7813482ed2751f3abf0da70d",
}


def verify_cache_archive(path, summary, arch):
    xml = SUBSTITUTIONS["msxml"]["headerPath"]
    stdarg = ("2497", "b2fdb090a7260fd9bb1ee13109f6f95f", "1")
    allowed = {xml: ("72", "0c513302da5238af820c787a0fbeffb2", "1"),
               WINDOWS_STDARG: stdarg, LLVM_STDARG: stdarg}
    fingerprints = []
    seen = set()
    paths = {name: set() for name in allowed}
    with tarfile.open(path, "r:gz") as archive:
        for member in archive:
            if not member.isfile() or member.name in seen:
                raise RuntimeError("Unexpected cache archive member")
            seen.add(member.name)
            lines = archive.extractfile(member).read().decode().splitlines()
            inputs = []
            for line in lines[1:]:
                row = line.split(maxsplit=5)
                if len(row) != 6:
                    raise RuntimeError("Malformed Zig cache record")
                size, _, _, digest, prefix, name = row
                inputs.append((name, size, digest, prefix))
                if Path(name.strip().replace("\\", "/")).name.lower() not in {"stdarg.h", "msxml.h"}:
                    continue
                if allowed.get(name) != (size, digest, prefix) or member.name in paths[name]:
                    raise RuntimeError("Unexpected cache header record")
                paths[name].add(member.name)
            if lines and lines[0] != "0":
                raise RuntimeError("Unexpected Zig cache format")
            if inputs:
                fingerprints.append(audit.canonical_sha256([inputs[0], sorted(inputs[1:])]))
    if len(seen) != len(fingerprints) + 1 or audit.canonical_sha256(sorted(fingerprints)) != CACHE_PINS[arch]:
        raise RuntimeError("Unexpected cache compilation inputs")
    for kind, pin in SUBSTITUTIONS.items():
        if paths[pin["headerPath"]] != set(summary[kind]["cacheObservation"]["manifestPaths"]):
            raise RuntimeError("Unexpected cache header manifest set")
    if paths[WINDOWS_STDARG] != paths[LLVM_STDARG] or not paths[xml] <= paths[WINDOWS_STDARG]:
        raise RuntimeError("Unexpected cache header pairing")


def dependency_graph(deps, root, build_work, arch):
    prefixes = {
        f"{root}/": "zig/",
        f"{build_work}/z3-z3-{sbom.BUILD.VERSION}/": "source/",
        f"{build_work}/{arch}/build/": "generated/",
    }
    targets = {}
    with deps.open(encoding="utf-8") as stream:
        for line in stream:
            if line == "\n":
                continue
            match = re.fullmatch(r"([^: ]+): #deps ([0-9]+), deps mtime [0-9]+ \(VALID\)\n", line)
            if not match or match[1] in targets:
                raise RuntimeError("Unexpected Ninja dependency target")
            inputs = []
            for _ in range(int(match[2])):
                entry = stream.readline().removesuffix("\n")
                for prefix, kind in prefixes.items():
                    if entry.startswith("    " + prefix):
                        inputs.append(kind + entry[len(prefix) + 4:])
                        break
                else:
                    raise RuntimeError("Unexpected Ninja dependency path")
            targets[match[1]] = audit.canonical_sha256(sorted(inputs))
    return audit.canonical_sha256(targets)


def compare_headers(arch, root, summary, headers, comments, baseline):
    """Accept exactly two reviewed substitutions across the entire dependency set."""
    if set(summary) != set(SUBSTITUTIONS):
        raise RuntimeError("Unexpected combined header set")
    restored = headers.copy()
    for name, pin in SUBSTITUTIONS.items():
        row = summary[name]
        cache = row["cacheObservation"]
        path = pin["headerPath"]
        for key, expected in pin.items():
            value = cache.get(key) if key == "recordCount" else row.get(key)
            if value != expected:
                raise RuntimeError(f"Unexpected {name} {key}")
        manifests = cache["manifestPaths"]
        if len(manifests) != pin["recordCount"] or len(set(manifests)) != len(manifests):
            raise RuntimeError(f"Unexpected cache manifest coverage for {name}")
        records = cache["headerRecords"]
        if (not records or cache["unexpectedHeaderPaths"] or
                any(r["path"] not in {path, str(root / path)} or
                    r["bytes"] != pin["replacementHeaderBytes"] for r in records)):
            raise RuntimeError(f"Unexpected cache record for {name}")
        new = {"bytes": pin["replacementHeaderBytes"], "sha256": pin["replacementHeaderSha256"]}
        if headers.get(path) != new or (name == "stdarg-llvm" and headers.get(LLVM_STDARG) != new):
            raise RuntimeError(f"Unverified Ninja dependency for {name}")
        restored[path] = {"bytes": pin["originalHeaderBytes"], "sha256": pin["originalHeaderSha256"]}
    if (len(restored) != baseline["headerCount"] or
            audit.canonical_sha256(restored) != baseline["headersSha256"]):
        raise RuntimeError("Other Ninja header inputs differ from the original replay")
    comments_sha = audit.canonical_sha256(comments)
    if (len(comments), comments_sha) != COMMENT_PINS[arch]:
        raise RuntimeError("Combined header comments or paths differ from the reviewed substitution")
    return {"substitutions": SUBSTITUTIONS, "headerCount": len(headers),
            "headersSha256": audit.canonical_sha256(headers),
            "headerNoticeCount": len(comments), "headerNoticesSha256": comments_sha,
            "baselineHeadersSha256": baseline["headersSha256"]}


def audit_candidate(arch, root, candidate, out, report, commit, build_work):
    """Build a distinct unsigned predicate while the disposable headers are installed."""
    data = candidate.read_bytes()
    if (audit.canonical_sha256(sbom.load_unique_json((out / "observation.json").read_bytes()))
            != audit.canonical_sha256(report)):
        raise RuntimeError("Combined report differs from the recorded observation")
    if (report["arch"] != arch or report["variant"] != "combined" or report["sourceCommit"] != commit
            or report["outcome"] != "exact-byte-match" or report["builderExitCode"] != 0
            or report["unchangedLibraryFileCount"] != 18098
            or (report["bytes"], report["sha256"]) != sbom.BUILD.PINNED[arch]):
        raise RuntimeError("Combined report differs from the expected candidate")
    imports = sbom.BUILD.verify(candidate, arch)
    sbom.NOTICES.verify_notices(ROOT.parent)
    created = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    requirements = (ROOT / "z3-windows-build-requirements.txt").read_bytes()
    doc = sbom.document(data, arch, imports, commit, created, sbom.sha(requirements))
    packages = {p["SPDXID"]: p for p in doc["packages"]}
    historical = json.loads(packages["SPDXRef-StaticRuntime"]["comment"])
    deps = out / "variant-ninja-deps.txt"
    graph = dependency_graph(deps, root, build_work, arch)
    if graph != GRAPH_PINS[arch]:
        raise RuntimeError("Unexpected Ninja dependency graph")
    headers, comments = audit.header_inventory(deps, root)
    audit.write_json(out / "combined-headers.json", headers)
    audit.write_json(out / "combined-comments.json", comments)
    evidence = compare_headers(arch, root, report["headers"], headers, comments, historical)
    verify_cache_archive(out / "variant-cache-manifests.tar.gz", report["headers"], arch)
    evidence.update({"dependencyGraphSha256": graph, "cacheInputsSha256": CACHE_PINS[arch],
                     "ninjaDepsSha256": audit.digest(deps),
                     "cacheManifestsSha256": audit.digest(out / "variant-cache-manifests.tar.gz"),
                     "observationSha256": audit.digest(out / "observation.json")})
    pins = sbom.load_unique_json((ROOT / "z3-link-audit-pins.json").read_bytes())
    audit.replay_link(sbom.BUILD, arch, build_work, out, candidate, len(headers), pins, commit,
                      root=root, variant="combined")
    evidence["linkReplaySha256"] = {name: audit.digest(out / name) for name in (
        "driver.log", "link.trace", "link.map", "link.lldmap", "observed-link.json",
        "runtime-ranges.json", "runtime-input-sections.json", "runtime-data-sections.json",
        "runtime-archive-objects.json", "runtime-archive-inventory.json")}
    zig = packages["SPDXRef-ZigToolchain"]
    claims = json.loads(zig["comment"])
    claims["originalWheelSourceSha256"] = claims.pop("auditedSourceSha256")
    claims["combinedHeaderAudit"] = evidence
    zig["comment"] = json.dumps(claims, sort_keys=True)
    doc["name"] += " (unsigned combined header experiment)"
    doc["documentNamespace"] = doc["documentNamespace"].replace("/z3-candidate/", "/z3-combined-audit/")
    doc["comment"] = ("Unsigned combined experiment. Static archive selection refers to the original "
                      "byte-identical replay. The toolchain comment binds the separate combined replay. "
                      "No publication or redistribution approval.")
    audit.write_json(out / "combined.spdx.json", doc)
