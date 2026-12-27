"""Evidence-bound SPDX for exact Windows Manyan executables.

This is an observed component inventory, not a license clearance. Inlined
header attribution and complete upstream source maps remain separate audits.
"""
import argparse
from collections import Counter
import datetime
import hashlib
import json
import os
import pathlib
import re
import struct
import stat

ROOT = pathlib.Path(__file__).resolve().parents[1]
SCOPE = ("Observed exact-byte relink, selected static archive members, direct CRT "
         "and Zig runtime map records. Unwind ranges cover exact starts only. Source hash inventory is conservative; "
         "it does not prove every listed source survives or all inline/header "
         "attribution is covered. License conclusions are not asserted.")


def digest(data, algo="sha256"):
    return hashlib.new(algo, data).hexdigest()


def package(identifier, name, version, comment, declared="NOASSERTION", checksums=None):
    result = {"SPDXID": identifier, "name": name,
              "downloadLocation": "NOASSERTION", "filesAnalyzed": False,
              "licenseConcluded": "NOASSERTION", "licenseDeclared": declared,
              "copyrightText": "NOASSERTION", "comment": comment}
    if version is not None:
        result["versionInfo"] = version
    if checksums:
        result["checksums"] = checksums
    return result


def runtime_ranges(binary, arch, members, link_map):
    import pe_runtime

    selected = {key.removesuffix(")").replace(".lib(", ":") for key in members
                if key.startswith("libmingw32.lib(")}
    selected.update(("crt2.obj", "zigc:zigc_zcu.obj", "compiler_rt:compiler_rt_zcu.obj"))
    marker = re.compile(r"(?:^|\s)(?:libmingw32:|compiler_rt:|zigc:|crt2\.obj\b)", re.I)
    rows = pe_runtime.map_rows(binary, arch, link_map, marker, selected)
    return pe_runtime.runtime_ranges(binary, arch, rows)


def verify_observed(arch, binary, inventory, evidence, trace, link_map, parse, fingerprint, lld_map):
    import manyan_zig_text

    expected = {name: item["trigger"] for name, item in inventory["targets"][arch].items()}
    expected_runtime = inventory["runtime"]["mapSymbols"][arch]
    if (evidence.get("binarySha256") != digest(binary)
            or evidence.get("traceSha256") != digest(trace)
            or evidence.get("mapSha256") != digest(link_map)
            or evidence.get("lldMapSha256") != digest(lld_map)
            or evidence.get("initializedData") != inventory["initializedData"][arch]
            or evidence.get("selectedStaticMembers") != expected
            or parse(trace.decode()) != expected
            or evidence.get("gdtoa") != inventory["gdtoa"][arch]
            or evidence.get("mingwText") != inventory["mingwText"][arch]
            or evidence.get("zigText") != inventory["zigText"][arch]
            or evidence.get("runtimeMapSymbols") != expected_runtime
            or fingerprint(link_map.decode()) != expected_runtime
            or mingw_map(binary, arch, expected, link_map.decode()) != inventory["mingwMap"][arch]):
        raise ValueError("Binary, selected archive evidence or runtime map does not match audited pins")
    _, rows = manyan_zig_text.mingw_rows(binary, arch, link_map.decode(), expected)
    manyan_zig_text.verify_mingw(binary, rows, evidence["mingwText"])
    manyan_zig_text.verify_gdtoa(binary, rows, evidence["gdtoa"])
    if manyan_zig_text.initialized_data(binary, lld_map) != inventory["initializedData"][arch]:
        raise ValueError("Initialized data differs from the reviewed input sections")
    summary, _ = runtime_ranges(binary, arch, expected, link_map.decode())
    if summary != inventory["runtimeRanges"][arch]:
        raise ValueError("Unwind intervals differ from the reviewed runtime evidence")


def pe_layout(binary, machine):
    pe = struct.unpack_from("<I", binary, 60)[0]
    if binary[:2] != b"MZ" or binary[pe:pe+4] != b"PE\0\0":
        raise ValueError("Not a PE")
    actual, count, _, _, _, optsize, _ = struct.unpack_from("<HHIIIHH", binary, pe+4)
    optional = pe + 24
    if actual != machine or struct.unpack_from("<H", binary, optional)[0] != 0x20b or optsize < 224:
        raise ValueError("Unexpected PE architecture or optional header")
    if struct.unpack_from("<II", binary, optional + 112 + 13*8) != (0, 0):
        raise ValueError("Unexpected delay imports; audit before changing coverage")
    base = struct.unpack_from("<Q", binary, optional + 24)[0]
    imports = struct.unpack_from("<II", binary, optional + 112 + 8)
    sections = [struct.unpack_from("<8sIIII", binary, optional + optsize + 40*i) for i in range(count)]
    return base, sections, imports


def mingw_map(binary, arch, members, link_map):
    base, sections, _ = pe_layout(binary, {"x64": 0x8664, "arm64": 0xaa64}[arch])
    selected = {key.removeprefix("libmingw32.lib(").removesuffix(")") for key in members
                if key.startswith("libmingw32.lib(")}
    rows = []
    backed, zero = Counter(), Counter()
    for line in link_map.splitlines():
        if "libmingw32:" not in line.lower():
            continue
        match = re.fullmatch(r"\s*([0-9a-fA-F]{4}):([0-9a-fA-F]{8})\s+(\S+)\s+"
                             r"([0-9a-fA-F]{16})\s+libmingw32:(\S+\.obj)\s*", line)
        if not match:
            raise ValueError("Malformed MinGW map row")
        index, offset, symbol, address, member = match.groups()
        number, relative = int(index, 16), int(offset, 16)
        if member not in selected or not 1 <= number <= len(sections):
            raise ValueError("Unselected MinGW member or invalid section")
        name, size, start, raw_size, raw = sections[number-1]
        rva = start + relative
        if (relative >= size or int(address, 16) != base + rva or raw + raw_size > len(binary)
                or sum(va <= rva < va + length for _, length, va, _, _ in sections) != 1):
            raise ValueError("MinGW symbol does not match the PE layout")
        section = name.rstrip(b"\0").decode("ascii")
        file_offset = raw + relative if relative < raw_size else None
        counts = backed if file_offset is not None else zero
        counts[section] += 1
        rows.append([member, symbol, number, section, relative, rva, file_offset])
    if not rows:
        raise ValueError("No MinGW symbols in link map")
    mapped = {row[0] for row in rows}
    return {"symbols": len(rows), "distinctRvas": len({row[5] for row in rows}),
            "fileBacked": dict(backed), "zeroFilled": dict(zero),
            "mappedMembers": len(mapped), "unmappedMembers": sorted(selected - mapped),
            "sha256": digest(json.dumps(sorted(rows), separators=(",", ":")).encode())}


def system_imports(binary, machine):
    """Record external system dependencies without treating DLL bytes as shipped."""
    _, sections, (rva, size) = pe_layout(binary, machine)
    def locate(address, length):
        matches = [raw + address-va for _, _, va, rawsize, raw in sections if va <= address and address+length <= va+rawsize]
        if len(matches) != 1 or matches[0]+length > len(binary):
            raise ValueError("Invalid PE RVA")
        return matches[0]
    if not rva or not size or size % 20:
        raise ValueError("Unexpected import table")
    names = []
    for offset in range(0, size, 20):
        at = locate(rva+offset, 20)
        desc = binary[at:at+20]
        if not any(desc):
            if offset != size-20 or not names:
                raise ValueError("Malformed import terminator")
            return sorted(set(names))
        name_rva = struct.unpack_from("<I", desc, 12)[0]
        name = bytearray()
        for i in range(256):
            b = binary[locate(name_rva+i, 1)]
            if not b:
                break
            name.append(b)
        else:
            raise ValueError("Unterminated DLL name")
        dll = name.decode("ascii").lower()
        if not (dll == "kernel32.dll" or re.fullmatch(r"api-ms-win-crt-[a-z0-9-]+\.dll", dll)):
            raise ValueError(f"Unexpected external DLL: {dll}")
        names.append(dll)
    raise ValueError("Missing import terminator")


CACHE_INVENTORY = "de44ca024a98e04f46c09853e700dc1c73c127b6f0d550f40cd126cfb72e3fc4"


def cache_notices(root, tag):
    path = root / "src/manyan-notices.json"
    if path.parent.is_symlink() or not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError("Invalid Manyan notice manifest path")
    manifest = load_unique_json(path.read_bytes(), "notice manifest")
    if (not isinstance(manifest, dict) or set(manifest) != {"releaseTag", "windows"}
            or not isinstance(tag, str) or not tag or manifest["releaseTag"] != tag
            or not isinstance(manifest["windows"], list)):
        raise ValueError("Mismatched Manyan notice manifest")
    fields = ("source", "cacheName", "size", "sha256")
    rows = manifest["windows"]
    if any(not isinstance(row, dict) or set(row) != set(fields) for row in rows):
        raise ValueError("Invalid Manyan notice row")
    tuples = [[row[k] for k in fields] for row in rows]
    if digest(json.dumps(tuples, separators=(",", ":")).encode()) != CACHE_INVENTORY:
        raise ValueError("Unreviewed Manyan notice inventory")
    for row in rows:
        file = root / row["source"]
        if file.parent.is_symlink() or not stat.S_ISREG(file.lstat().st_mode):
            raise ValueError("Invalid Manyan notice path")
        data = file.read_bytes()
        if len(data) != row["size"] or digest(data) != row["sha256"]:
            raise ValueError(f"Unexpected Manyan notice bytes in {file.name}")
    return {**manifest, "inventorySha256": CACHE_INVENTORY,
            "scope": "Windows cache notices supplied by the Chisel package, separate from release assets."}


def document(arch, binary, manifest, inventory, evidence, source_commit, created):
    if not re.fullmatch(r"[0-9a-f]{40}", source_commit):
        raise ValueError("Expected exact workflow commit")
    target = manifest["targets"][arch]
    sha = digest(binary)
    if len(binary) != target["size"] or sha != target["sha256"] or evidence["binarySha256"] != sha:
        raise ValueError("Unexpected executable size/hash")
    if inventory["zigVersion"] != manifest["zigVersion"]:
        raise ValueError("Zig version differs")
    expected = {name: item["trigger"] for name, item in inventory["targets"][arch].items()}
    if evidence["selectedStaticMembers"] != expected or evidence["runtimeMapSymbols"] != inventory["runtime"]["mapSymbols"][arch]:
        raise ValueError("Evidence differs from pinned audit")
    from manyan_header_audit import header_supplement
    supplement = {"name": "manyan-header-notices.txt", "sha256": digest(header_supplement(ROOT)),
                  "scope": "Candidate supplemental attribution for observed headers on both architectures. "
                           "Separate review artifact, not part of the historical release."}
    root = package("SPDXRef-Binary", target["name"], manifest["version"], SCOPE,
                   checksums=[{"algorithm": "SHA256", "checksumValue": sha}])
    root.update(filesAnalyzed=True, packageVerificationCode={"packageVerificationCodeValue": digest(digest(binary, "sha1").encode(), "sha1")})
    manyan = package("SPDXRef-Manyan", "Manyan (patched C sources)", manifest["version"],
                     json.dumps({"sourceCommit": manifest["sourceCommit"], "sourceSha256": manifest["sources"],
                                 "patchedManyanSha256": manifest["patchedManyanSha256"]}, sort_keys=True), "MIT")
    manyan["downloadLocation"] = "https://github.com/soasme/manyan/tree/" + manifest["sourceCommit"]
    mingw = package("SPDXRef-MinGW", "MinGW-w64 selected static archive members and direct CRT", None,
                    "MinGW version not independently identified; bundled in Zig wheel "+manifest["zigVersion"]+". " +
                    json.dumps({k: v for k, v in inventory["targets"][arch].items() if k.startswith("libmingw32.lib(")}, sort_keys=True))
    zig = package("SPDXRef-ZigRuntime", "Zig libc and compiler runtime (including musl-derived code)", manifest["zigVersion"],
                  json.dumps({"mappedRelocationFreeText": evidence["zigText"],
                              "runtimeMap": evidence["runtimeMapSymbols"], "selected": {k:v for k,v in expected.items() if not k.startswith("libmingw32.lib(")},
                              "auditedSourceSha256": inventory["runtime"]["sourceSha256"],
                              "zigLicenseSha256": inventory["runtime"]["zigLicenseSha256"]}, sort_keys=True))
    # No claim that a whole Windows SDK/OS is packaged or that header exceptions apply.
    packages = [root, manyan, mingw, zig]
    external = [package(f"SPDXRef-External-{i}", dll, None, "Windows system DLL import; not included in the executable.")
                for i, dll in enumerate(system_imports(binary, target["machine"]))]
    packages.extend(external)
    relations = [{"spdxElementId": "SPDXRef-DOCUMENT", "relationshipType": "DESCRIBES", "relatedSpdxElement": "SPDXRef-Binary"},
                 {"spdxElementId": "SPDXRef-Binary", "relationshipType": "CONTAINS", "relatedSpdxElement": "SPDXRef-Executable"}]
    relations.extend({"spdxElementId": "SPDXRef-Binary", "relationshipType": "STATIC_LINK", "relatedSpdxElement": p["SPDXID"]}
                     for p in (mingw, zig))
    relations.append({"spdxElementId": "SPDXRef-Binary", "relationshipType": "GENERATED_FROM", "relatedSpdxElement": manyan["SPDXID"]})
    relations.extend({"spdxElementId": "SPDXRef-Binary", "relationshipType": "DYNAMIC_LINK", "relatedSpdxElement": p["SPDXID"]}
                     for p in external)
    mingw_summary = inventory["mingwMap"][arch]
    ranges = inventory["runtimeRanges"][arch]
    notices = cache_notices(ROOT, manifest["releaseTag"])
    audit = {"cacheNotices": notices, "headerSupplement": supplement,
             "gdtoa": evidence["gdtoa"], "mingwText": evidence["mingwText"],
             "initializedData": evidence["initializedData"], "lldMapSha256": evidence["lldMapSha256"],
             "mingwMap": mingw_summary, "runtimeRanges": ranges,
             "traceSha256": evidence["traceSha256"], "mapSha256": evidence["mapSha256"]}
    identity = digest(json.dumps({"created": created, "evidence": evidence, "audit": audit},
                                 sort_keys=True).encode())
    return {"spdxVersion": "SPDX-2.3", "dataLicense": "CC0-1.0", "SPDXID": "SPDXRef-DOCUMENT",
            "name": target["name"] + " observed native inventory",
            "documentNamespace": f"https://github.com/toiroakr/chisel/spdx/{source_commit}/{arch}/{sha}/{identity}",
            "creationInfo": {"created": created, "creators": ["Tool: Chisel-native-sbom"]},
            "documentDescribes": ["SPDXRef-Binary"], "packages": packages,
            "files": [{"SPDXID": "SPDXRef-Executable", "fileName": "./" + target["name"],
                       "checksums": [{"algorithm": "SHA1", "checksumValue": digest(binary, "sha1")},
                                     {"algorithm": "SHA256", "checksumValue": sha}],
                       "licenseConcluded": "NOASSERTION", "licenseInfoInFiles": ["NOASSERTION"],
                       "copyrightText": "NOASSERTION", "fileTypes": ["BINARY"]}],
            "relationships": relations,
            "comment": SCOPE + " Audit evidence: " + json.dumps(audit, sort_keys=True)}


def verify_replicas(records, source, run, attempt):
    identities = [record.get("buildIdentity") for record in records]
    if len(identities) != 2 or not isinstance(run, str) or not re.fullmatch(r"[1-9][0-9]*", run):
        raise ValueError("Expected two build identities from one workflow run")
    if not isinstance(attempt, str) or not re.fullmatch(r"[1-9][0-9]*", attempt):
        raise ValueError("Expected current workflow attempt")
    for label, value in zip(("a", "b"), identities):
        if (not isinstance(value, dict) or set(value) != {"replica", "execution", "source", "run", "attempt"}
                or value["replica"] != label or value["run"] != run or value["source"] != source
                or value["attempt"] != attempt
                or not isinstance(value["execution"], str) or not re.fullmatch(r"[0-9a-f]{32}", value["execution"])):
            raise ValueError("Missing or mismatched build identity")
    if identities[0]["execution"] == identities[1]["execution"]:
        raise ValueError("Copied build evidence")
    return identities


def load_unique_json(raw, label="JSON"):
    def unique_pairs(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate {label} key: {key}")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=unique_pairs)


def load_manifest(raw):
    manifest = load_unique_json(raw, "manifest")
    targets = manifest.get("targets") if isinstance(manifest, dict) else None
    if not isinstance(targets, dict) or set(targets) != {"x64", "arm64"}:
        raise ValueError("Expected exact Windows architecture set")
    names = set()
    for arch, machine, suffix in (("x64", 0x8664, "x86_64"), ("arm64", 0xaa64, "arm64")):
        target = targets[arch]
        if not isinstance(target, dict):
            raise ValueError("Invalid target")
        name = target.get("name")
        if (not isinstance(name, str) or not re.fullmatch(r"manyan-[0-9]+\.[0-9]+\.[0-9]+-windows-" + suffix + r"\.exe", name)
                or name != f"manyan-{manifest.get('version')}-windows-{suffix}.exe"
                or target.get("machine") != machine or name in names):
            raise ValueError("Invalid or duplicate Windows asset name or machine")
        names.add(name)
    return manifest


def check_candidate(candidate, manifest):
    entries = list(candidate.iterdir())
    expected = {target["name"] for target in manifest["targets"].values()}
    if (len(entries) != 2 or {p.name for p in entries} != expected
            or any(p.is_symlink() or not p.is_file() for p in entries)):
        raise ValueError("Unexpected candidate asset set")


def read_validated(path):
    """Read only a bounded regular schema-validated artifact, never execute it."""
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode) or not 0 < info.st_size <= 1024 * 1024:
            raise ValueError("Invalid validated SPDX artifact")
        raw = stream.read(1024 * 1024 + 1)
        if len(raw) != info.st_size:
            raise ValueError("Validated SPDX artifact size changed")
    doc = load_unique_json(raw)
    if not isinstance(doc, dict) or doc.get("spdxVersion") != "SPDX-2.3":
        raise ValueError("Invalid validated SPDX version")
    created = doc.get("creationInfo", {}).get("created")
    if not isinstance(created, str) or not re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", created):
        raise ValueError("Invalid validated SPDX timestamp")
    datetime.datetime.strptime(created, "%Y-%m-%dT%H:%M:%SZ")
    return created, raw


def require_validated_exact(raw, result):
    if raw != (json.dumps(result, sort_keys=True, indent=2) + "\n").encode():
        raise ValueError("Regenerated SPDX differs from schema-validated document")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    create = commands.add_parser("create")
    create.add_argument("--candidate", required=True, type=pathlib.Path)
    create.add_argument("--audit-a", required=True, type=pathlib.Path)
    create.add_argument("--audit-b", required=True, type=pathlib.Path)
    create.add_argument("--commit", required=True)
    create.add_argument("--out", required=True, type=pathlib.Path)
    create.add_argument("--validated-dir", type=pathlib.Path, help="Regenerate and byte-compare both schema-validated documents")
    verify = commands.add_parser("verify-predicate")
    verify.add_argument("--binary", required=True, type=pathlib.Path)
    verify.add_argument("--spdx", required=True, type=pathlib.Path)
    verify.add_argument("--verification", required=True, type=pathlib.Path)
    args = parser.parse_args()
    if args.command == "verify-predicate":
        from windows_spdx import verify_executable

        results = load_unique_json(args.verification.read_text())
        doc = load_unique_json(args.spdx.read_text())
        manifest = load_manifest((ROOT / "src/manyan-windows.json").read_text())
        pins = [(arch, t["name"], t["size"], t["sha256"]) for arch, t in manifest["targets"].items()]
        version = manifest["version"]
        verify_executable(results, doc, args.binary, version, pins, " observed native inventory", "")
        return
    import manyan_link_audit as audit
    manifest = load_manifest((ROOT / "src/manyan-windows.json").read_text())
    inv = audit.INVENTORY
    check_candidate(args.candidate, manifest)
    outputs = {}
    executions = None
    if args.validated_dir is not None:
        names = {target["name"] + ".spdx.json" for target in manifest["targets"].values()}
        if args.validated_dir.is_symlink() or {p.name for p in args.validated_dir.iterdir()} != names:
            raise ValueError("Unexpected validated SPDX artifact set")
    for arch, target in manifest["targets"].items():
        data = (args.candidate / target["name"]).read_bytes()
        verified = []
        for replica in (args.audit_a, args.audit_b):
            path = replica / arch
            evidence = load_unique_json((path / "selected.json").read_text())
            link_map = (path / "link.map").read_bytes()
            verify_observed(arch, data, inv, evidence, (path / "link.trace").read_bytes(),
                            link_map, audit.parse_static_members, audit.runtime_map_fingerprint,
                            (path / "link.lldmap").read_bytes())
            audit.verify_initenv(data, arch, link_map.decode())
            verified.append(evidence)
        if args.audit_a.resolve() == args.audit_b.resolve():
            raise ValueError("Independent audit replica directories required")
        identities = verify_replicas(verified, args.commit, os.environ.get("GITHUB_RUN_ID"),
                                     os.environ.get("GITHUB_RUN_ATTEMPT"))
        if executions is not None and executions != identities:
            raise ValueError("Architecture evidence came from different executions")
        executions = identities
        filename = target["name"] + ".spdx.json"
        if args.validated_dir is not None:
            created, validated = read_validated(args.validated_dir / filename)
        else:
            created = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        result = document(arch, data, manifest, inv, verified[0], args.commit, created)
        result["comment"] += " Independent replica B: " + json.dumps({
            key: verified[1][key] for key in ("traceSha256", "mapSha256", "lldMapSha256")}, sort_keys=True)
        result["comment"] += " Build identities: " + json.dumps(identities, sort_keys=True)
        if args.validated_dir is not None:
            require_validated_exact(validated, result)
        outputs[filename] = result
    args.out.mkdir(parents=True, exist_ok=False)
    for filename, result in outputs.items():
        (args.out / filename).write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
