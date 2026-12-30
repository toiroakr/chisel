"""Observed SPDX for the exact Zig 0.15.2 Windows Z3 candidate, not clearance."""
import argparse
import datetime
import hashlib
import importlib.util
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent
REQUIREMENTS_SHA = "d428dcea0c1400066c678667a123794a117ba99385d75d33b36ca08ae42fa3fc"
SCOPE = ("Exact candidate PE, pinned source archive, conservatively audited Zig/MinGW/LLVM "
         "source inputs and full notice hashes, and observed system DLL imports. "
         "Not a complete attribution of retained static code or headers, not legal clearance.")


def module(name, filename):
    spec = importlib.util.spec_from_file_location(name, ROOT / filename)
    if not spec or not spec.loader:
        raise RuntimeError(f"Cannot load checked-in audit helper {filename}")
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


BUILD = module("z3_build", "build-z3-windows.py")
PUBLISH = module("z3_publish", "publish-z3-windows.py")
NOTICES = module("z3_notices", "verify-z3-windows-notices.py")


def sha(data, algorithm="sha256"):
    return hashlib.new(algorithm, data).hexdigest()


def package(identifier, name, comment, version=None, digest=None, location="NOASSERTION"):
    out = {"SPDXID": identifier, "name": name, "downloadLocation": location,
           "filesAnalyzed": False, "licenseConcluded": "NOASSERTION", "licenseDeclared": "NOASSERTION",
           "copyrightText": "NOASSERTION", "comment": comment}
    if version:
        out["versionInfo"] = version
    if digest:
        out["checksums"] = [{"algorithm": "SHA256", "checksumValue": digest}]
    return out


def verify_notice_assets(files, notice_pins):
    for source_path, expected in notice_pins.items():
        name = pathlib.PurePosixPath(source_path).name
        if name not in files or sha(files[name].read_bytes()) != expected:
            raise ValueError(f"Candidate notice differs from independent audited pin: {name}")


# These are the subjects of the historical link audit. A new production pin
# needs a new observation even if the toolchain and notice names are unchanged.
LINK_SUBJECTS = {
    "x64": "fa86ed7f18bc4e89f40cf8a4a6f0d4dca6672edc183265b3f838a666d73536f0",
    "arm64": "c1598fdaf3cbf8f319745b55ae73a1e6ae913a23b3fdb1ad190030fe4e534aa0",
}
LINK_INVENTORY_SHA = "7f5aba506a7e0c270059594af5573d9ce48ebf91f49c942f1543d9f9e3161f7a"
HEADER_INDEX_SHA = "baba118ede14485c8af5a26e7c6a42ed9d5a7c9dd7440afd97bc689a37b81e4a"


def reviewed_json(path, expected):
    value = load_unique_json(path.read_bytes())
    canonical = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    if sha(canonical) != expected:
        raise ValueError(f"Changed reviewed link-audit evidence: {path.name}")
    return value


def link_evidence(arch, digest):
    """Project the independent, historical replay onto its exact PE subject."""
    if LINK_SUBJECTS.get(arch) != digest:
        raise ValueError("No reviewed link audit for this candidate")
    pins = reviewed_json(ROOT / "z3-link-audit-pins.json", LINK_INVENTORY_SHA)
    reviewed_json(ROOT.parent / "docs/audit/windows-z3-observed-header-comments.json", HEADER_INDEX_SHA)
    target = pins["architectures"][arch]
    ryu = target["runtimeDataMatches"]["libcxxRyuData"]
    if NOTICES.SOURCES.get("lib/" + ryu["source"]) != ryu["sourceSha256"]:
        raise ValueError("Inconsistent Ryu header digest")
    for table in target["runtimeDataMatches"]["libcxxDecimalTables"]:
        source = table["source"]
        expected = NOTICES.SOURCES.get("lib/" + source)
        if expected is not None and expected != table["sourceSha256"]:
            raise ValueError(f"Inconsistent decimal table source digest for {source}")
    mapped = target["mappedArchiveSources"]
    inputs = set(mapped.values()) | set(pins["runtimeSourceCandidates"])
    sources = {}
    for path in sorted(inputs):
        source_hash = pins["sources"][path]["sha256"]
        # The notice inventory is wheel-relative. The replay is lib/-relative.
        if NOTICES.SOURCES.get("lib/" + path, source_hash) != source_hash:
            raise ValueError(f"Inconsistent source digest for {path}")
        sources[path] = source_hash
    return {
        "scope": ("Historical exact-byte Zig 0.15.2 replay. Selected records include import members. "
                  "Archive map rows identify symbol locations for selected implementation objects. "
                  "Runtime ranges cover exact matches to exception record starts only. "
                  "Runtime input sections measure linked text including possible padding and inlined code. "
                  "Data sections separate file-backed contributions from virtual zero-fill storage. "
                  "Runtime matches compare selected data with source constants and code with separately "
                  "assembled context-save and stack-probe instructions. They overlap the section summaries. "
                  "Runtime references record MinGW stdio accessors and their storage, CRT exit code "
                  "and, on x64, the exp reference and two half constant locations. "
                  "Outside counts refer to distinct label addresses beyond the reviewed ranges. "
                  "Source objects record the count and SHA-256 of the ordered list of Z3 C++ "
                  "object paths and file hashes. "
                  "The direct CRT startup address matches the PE entry point. Runtime candidates "
                  "and headers are conservative inputs. Selection does not establish final section "
                  "retention, complete attribution or redistribution clearance."),
        "architecture": arch,
        "observedRun": pins["observedRun"],
        "headerNoticeObservedRun": pins["headerNoticeObservedRun"],
        "sourceObjectsObservedRun": pins["sourceObjectsObservedRun"],
        "directCrtObservedRun": pins["directCrtObservedRun"],
        "runtimeMatchesObservedRun": pins["runtimeMatchesObservedRun"],
        "runtimeDataMatchesObservedRun": pins["runtimeDataMatchesObservedRun"],
        "runtimeReferencesObservedRun": pins["runtimeReferencesObservedRun"],
        "runtimeRangesObservedRun": pins["runtimeRangesObservedRun"],
        "runtimeDataSectionsObservedRun": pins["runtimeDataSectionsObservedRun"],
        "runtimeInputSectionsObservedRun": pins["runtimeInputSectionsObservedRun"],
        "archiveMapObservedRun": pins["archiveMapObservedRun"],
        "linkInventoryCanonicalSha256": LINK_INVENTORY_SHA,
        "headerIndexCanonicalSha256": HEADER_INDEX_SHA,
        "zigSourceCommit": pins["zigSourceCommit"],
        "runtimeSourceCandidates": pins["runtimeSourceCandidates"],
        "sourceSha256RelativeToZigLib": sources,
        "headersWithoutMatchedComments": pins["headersWithoutMatchedComments"],
        **target,
    }


def candidate_hashes(files):
    verify_notice_assets(files, NOTICES.NOTICES)
    if files["README-licenses.md"].read_bytes() != (ROOT.parent / "licenses/README.md").read_bytes():
        raise ValueError("Candidate README-licenses.md differs from the source checkout")
    assets = {name: sha(path.read_bytes()) for name, path in files.items()}
    for arch, pin in BUILD.PINNED.items():
        name = f"z3-{BUILD.VERSION}-windows-{arch}.exe"
        if (files[name].stat().st_size, assets[name]) != pin:
            raise ValueError(f"Candidate size/hash differs from independently verified build: {name}")
    return assets


def document(data, arch, imports, commit, created, requirements_digest, *, candidate_assets=None):
    if not re.fullmatch(r"[0-9a-f]{40}", commit) or requirements_digest != REQUIREMENTS_SHA:
        raise ValueError("Expected exact source commit and build requirements digest")
    digest = sha(data)
    if (len(data), digest) != BUILD.PINNED[arch]:
        raise ValueError("Candidate size/hash differs from independently verified build")
    name = f"z3-{BUILD.VERSION}-windows-{arch}.exe"
    if not imports or imports != sorted(set(imports)) or any(
            entry not in BUILD.SYSTEM_DLLS and not entry.startswith(("api-ms-win-crt-", "api-ms-win-core-"))
            for entry in imports):
        raise ValueError("Missing or unexpected system DLL imports")
    root = package("SPDXRef-Binary", name, SCOPE, BUILD.VERSION, digest)
    if candidate_assets is not None:
        root["comment"] = json.dumps({"scope": SCOPE, "candidateAssetSha256": candidate_assets}, sort_keys=True)
    root.update(filesAnalyzed=True, packageVerificationCode={"packageVerificationCodeValue": sha(sha(data, "sha1").encode(), "sha1")})
    source = package("SPDXRef-Z3Source", "Z3 source archive", "Pinned upstream source archive; source licenses/attributions are separately preserved.",
                     BUILD.VERSION, BUILD.SOURCE_SHA256, BUILD.SOURCE_URL)
    source["licenseDeclared"] = "MIT"
    zig = package("SPDXRef-ZigToolchain", "Zig 0.15.2 build and bundled runtime inputs",
                  json.dumps({"requirementsSha256": requirements_digest, "auditedSourceSha256": NOTICES.SOURCES,
                              "noticeSha256": NOTICES.NOTICES,
                              "scope": "Conservatively audited inputs, not an exact retained archive-member or header attribution."}, sort_keys=True),
                  "0.15.2")
    cmake = package("SPDXRef-CMake", "CMake", "Pinned build tool, not shipped.", "4.5.1")
    ninja = package("SPDXRef-Ninja", "Ninja", "Pinned build tool, not shipped.", "1.13.2")
    runtime = package("SPDXRef-StaticRuntime", "Windows Z3 static runtime archive inputs",
                      json.dumps(link_evidence(arch, digest), sort_keys=True))
    packages = [root, source, zig, cmake, ninja, runtime]
    relations = [
        {"spdxElementId": "SPDXRef-DOCUMENT", "relationshipType": "DESCRIBES", "relatedSpdxElement": root["SPDXID"]},
        {"spdxElementId": root["SPDXID"], "relationshipType": "CONTAINS", "relatedSpdxElement": "SPDXRef-Executable"},
        {"spdxElementId": root["SPDXID"], "relationshipType": "GENERATED_FROM", "relatedSpdxElement": source["SPDXID"]},
        {"spdxElementId": root["SPDXID"], "relationshipType": "STATIC_LINK", "relatedSpdxElement": runtime["SPDXID"]},
        {"spdxElementId": zig["SPDXID"], "relationshipType": "BUILD_DEPENDENCY_OF", "relatedSpdxElement": root["SPDXID"]},
        {"spdxElementId": cmake["SPDXID"], "relationshipType": "BUILD_DEPENDENCY_OF", "relatedSpdxElement": root["SPDXID"]},
        {"spdxElementId": ninja["SPDXID"], "relationshipType": "BUILD_DEPENDENCY_OF", "relatedSpdxElement": root["SPDXID"]},
    ]
    for i, dll in enumerate(imports):
        external = package(f"SPDXRef-SystemDLL-{i}", dll, "System DLL import, not a bundled copy or an asserted installed version.")
        packages.append(external)
        relations.append({"spdxElementId": root["SPDXID"], "relationshipType": "DYNAMIC_LINK", "relatedSpdxElement": external["SPDXID"]})
    return {"spdxVersion": "SPDX-2.3", "dataLicense": "CC0-1.0", "SPDXID": "SPDXRef-DOCUMENT",
            "name": name + " candidate observed inventory",
            "documentNamespace": f"https://github.com/toiroakr/chisel/spdx/z3-candidate/{commit}/{arch}/{digest}/{sha(created.encode())}",
            "creationInfo": {"created": created, "creators": ["Tool: Chisel-z3-native-sbom"]},
            "documentDescribes": [root["SPDXID"]], "packages": packages, "relationships": relations,
            "files": [{"SPDXID": "SPDXRef-Executable", "fileName": "./"+name,
                       "checksums": [{"algorithm": "SHA1", "checksumValue": sha(data, "sha1")},
                                     {"algorithm": "SHA256", "checksumValue": digest}],
                       "licenseConcluded": "NOASSERTION", "licenseInfoInFiles": ["NOASSERTION"],
                       "copyrightText": "NOASSERTION", "fileTypes": ["BINARY"]}],
            "comment": SCOPE}


def generate(candidate, out, commit, created=None):
    files = PUBLISH.verify_checksums(candidate)
    assets = candidate_hashes(files)
    requirements = ROOT / "z3-windows-build-requirements.txt"
    requirements_bytes = requirements.read_bytes()
    if sha(requirements_bytes) != REQUIREMENTS_SHA:
        raise ValueError("Only the audited Zig 0.15.2 build is supported")
    if created is None:
        created = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    else:
        if not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", created):
            raise ValueError("Expected an SPDX UTC timestamp in YYYY-MM-DDTHH:MM:SSZ format")
        datetime.datetime.strptime(created, "%Y-%m-%dT%H:%M:%SZ")
    documents = {}
    for arch in ("x64", "arm64"):
        filename = f"z3-{BUILD.VERSION}-windows-{arch}.exe"
        path = files[filename]
        imports = BUILD.verify(path, arch)
        documents[filename + ".spdx.json"] = document(path.read_bytes(), arch, imports, commit, created, sha(requirements_bytes),
                                                       candidate_assets=assets)
    out.mkdir(parents=True, exist_ok=False)
    for name, data in documents.items():
        (out / name).write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def load_unique_json(raw):
    """Reject ambiguous objects and non-standard numeric constants at the JSON boundary."""
    def unique_pairs(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate JSON key: {key}")
            result[key] = value
        return result

    def reject_constant(value):
        raise ValueError(f"Invalid JSON constant: {value}")

    return json.loads(raw, object_pairs_hook=unique_pairs, parse_constant=reject_constant)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    create = commands.add_parser("create")
    create.add_argument("--candidate", type=pathlib.Path, required=True)
    create.add_argument("--commit", required=True)
    create.add_argument("--out", type=pathlib.Path, required=True)
    create.add_argument("--created", help="UTC timestamp of the unsigned schema-validated inventory")
    verify = commands.add_parser("verify-predicate")
    verify.add_argument("--candidate", type=pathlib.Path, help="Also verify the complete candidate directory")
    verify.add_argument("--binary", type=pathlib.Path, required=True)
    verify.add_argument("--spdx", type=pathlib.Path, required=True)
    verify.add_argument("--verification", type=pathlib.Path, required=True)
    args = parser.parse_args()
    if args.command == "create":
        generate(args.candidate, args.out, args.commit, args.created)
    else:
        from windows_spdx import verify_executable

        results = load_unique_json(args.verification.read_text())
        doc = load_unique_json(args.spdx.read_text())
        version = BUILD.VERSION
        pins = [(arch, f"z3-{version}-windows-{arch}.exe", size, digest)
                for arch, (size, digest) in BUILD.PINNED.items()]
        verify_executable(results, doc, args.binary, version, pins, " candidate observed inventory", "z3-candidate/")
        if args.candidate is not None:
            root, = [p for p in doc["packages"] if p["SPDXID"] == "SPDXRef-Binary"]
            expected = load_unique_json(root["comment"])["candidateAssetSha256"]
            if expected != candidate_hashes(PUBLISH.verify_checksums(args.candidate)):
                raise ValueError("Candidate assets differ from signed inventory")


if __name__ == "__main__":
    main()
