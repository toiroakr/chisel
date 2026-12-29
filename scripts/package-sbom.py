"""Build an SPDX inventory for the exact registry tarball and its tagged lock.

The trusted workflow must first successfully execute npm audit signatures. This
module checks the resulting verified report's subject and source, not a second
implementation of Sigstore signature verification.
"""
import argparse
import base64
import copy
import hashlib
import io
import json
import pathlib
import re
import subprocess
import tarfile
import tempfile
import time
import sys

NAME = "@toiroakr/chisel"
REPO = "https://github.com/toiroakr/chisel"
PROVENANCE = "https://slsa.dev/provenance/v1"
PUBLISH = "https://github.com/npm/attestation/tree/main/specs/publish/v0.1"
MAX_BYTES = 64 * 1024 * 1024
MAX_UNPACKED = 128 * 1024 * 1024


def sha(data, algorithm):
    return hashlib.new(algorithm, data).hexdigest()


def matches_metadata(expected, actual):
    # At v0.9.0 the source and tarball manifests are byte-independent but
    # structurally identical. Fail closed on any changed or added field
    # (including bin/exports/type/scripts); review future npm normalization.
    if not isinstance(expected, dict) or not isinstance(actual, dict) or expected != actual:
        raise ValueError("Published package metadata differs from the verified source tag")


def registry_filename(version):
    return f"chisel-{version}.tgz"


def verify_registry(registry, version, tarball):
    if registry.get("name") != NAME or registry.get("version") != version:
        raise ValueError("Wrong registry package identity")
    dist = registry["dist"]
    expected_url = f"https://registry.npmjs.org/@toiroakr/chisel/-/{registry_filename(version)}"
    if dist.get("tarball") != expected_url:
        raise ValueError("Unexpected registry tarball location")
    integrity = "sha512-" + base64.b64encode(hashlib.sha512(tarball).digest()).decode("ascii")
    if dist.get("integrity") != integrity:
        raise ValueError("Registry tarball integrity mismatch")
    return expected_url


class IncompleteAttestation(ValueError):
    pass


def audit_consumer(directory, version, commit, tarball):
    for attempt in range(4):
        with tempfile.TemporaryDirectory(prefix="chisel-npm-audit-") as cache:
            raw = subprocess.check_output(
                ["npm", "audit", "signatures", "--json", "--include-attestations", "--prefer-online",
                 "--cache", cache],
                cwd=directory, timeout=60)
        try:
            verify_report(load_unique_json(raw), version, commit, tarball)
            return raw
        except IncompleteAttestation as error:
            if attempt == 3:
                raise
            print(f"{error}. Rechecking both predicates in 30 seconds", file=sys.stderr)
            time.sleep(30)


def verify_report(report, version, commit, tarball):
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("Invalid source commit")
    if report.get("invalid") != [] or report.get("missing") != []:
        raise ValueError("npm signature audit did not report a clean verification")
    entries = [item for item in report["verified"] if item.get("name") == NAME
               and item.get("version") == version]
    if len(entries) != 1:
        raise ValueError("Missing or ambiguous verified package attestation")
    entry = entries[0]
    if entry.get("registry") != "https://registry.npmjs.org/":
        raise ValueError("Wrong verified registry")
    digest = sha(tarball, "sha512")
    subject = [{"name": f"pkg:npm/%40toiroakr/chisel@{version}", "digest": {"sha512": digest}}]
    predicates = {}
    for item in entry["attestationBundles"]:
        kind = item["predicateType"]
        if kind not in (PUBLISH, PROVENANCE):
            continue
        if kind in predicates:
            raise ValueError("Ambiguous verified attestation predicate")
        payload = item["bundle"]["dsseEnvelope"]["payload"]
        statement = load_unique_json(base64.b64decode(payload, validate=True))
        if statement.get("predicateType") != kind or statement.get("subject") != subject:
            raise ValueError("Verified attestation subject does not match exact tarball")
        predicates[kind] = statement["predicate"]
    if PUBLISH in predicates:
        pub = predicates[PUBLISH]
        if pub.get("name") != NAME or pub.get("version") != version or pub.get("registry") != "https://registry.npmjs.org":
            raise ValueError("Wrong publish predicate identity")
    if PROVENANCE in predicates:
        verify_source(predicates[PROVENANCE], commit)
    if len(predicates) == 1 and len(entry["attestationBundles"]) == 1:
        missing = "publish" if PUBLISH not in predicates else "provenance"
        raise IncompleteAttestation(f"Missing verified {missing} predicate")
    if predicates.keys() != {PUBLISH, PROVENANCE}:
        raise ValueError("Missing verified publish or provenance predicate")


def verify_source(provenance, commit):
    definition = provenance["buildDefinition"]
    github = definition["internalParameters"]["github"]
    builder = provenance.get("runDetails", {}).get("builder", {})
    if (definition.get("buildType") != "https://slsa-framework.github.io/github-actions-buildtypes/workflow/v1"
            or builder.get("id") != "https://github.com/actions/runner/github-hosted"
            or github.get("repository_id") != "1375054096" or github.get("repository_owner_id") != "3090700"):
        raise ValueError("Unexpected npm publisher identity or build environment")
    workflow = definition["externalParameters"]["workflow"]
    if workflow != {"ref": "refs/heads/main", "repository": REPO, "path": ".github/workflows/release.yml"}:
        raise ValueError("Unexpected source workflow")
    if github["event_name"] != "push":
        raise ValueError("Unexpected publishing event")
    source = [dep for dep in definition["resolvedDependencies"]
              if dep.get("uri") == f"git+{REPO}@refs/heads/main"]
    if len(source) != 1 or source[0].get("digest", {}).get("gitCommit") != commit:
        raise ValueError("Verified provenance does not match the immutable package tag commit")


def inspect_tarball(path):
    with path.open("rb") as stream:
        return inspect_stream(stream)


def inspect_stream(stream):
    files = {}
    package = None
    total = 0
    with tarfile.open(fileobj=stream, mode="r:gz") as tar:
        for member in tar:
            name = pathlib.PurePosixPath(member.name)
            if (name.is_absolute() or len(name.parts) < 2 or name.parts[0] != "package"
                    or ".." in name.parts or str(name) != member.name or member.name in files):
                raise ValueError(f"Unexpected npm tar path: {member.name}")
            if not member.isfile() or member.size < 0:
                raise ValueError(f"Unexpected nonregular npm member: {member.name}")
            total += member.size
            if total > MAX_UNPACKED or len(files) >= 10000:
                raise ValueError("Unpacked tarball exceeds inventory limits")
            data = tar.extractfile(member).read(member.size + 1)
            if len(data) != member.size:
                raise ValueError("Truncated npm member")
            files[member.name] = (sha(data, "sha1"), sha(data, "sha256"))
            if member.name == "package/package.json":
                package = load_unique_json(data)
    if not files or not isinstance(package, dict):
        raise ValueError("Missing package.json or file inventory")
    return package, files


# Only the exact historical source of v0.9.0 predates the Chisel LICENSE.
LEGACY_COMMIT = "c548e8222a3a8477dade9e39b19cf0c8b126e331"
LEGACY_NOTICES = {"licenses/" + name for name in (
    "README.md", "manyan.txt", "mingw-w64.txt", "z3.txt", "zig-libcxx.txt",
    "zig-libcxxabi.txt", "zig-libunwind.txt", "zig.txt",
)}
V091_COMMIT = "05dce66f49831bcd69865ad9bd4cd92c4bed3526"
V091_NOTICES = LEGACY_NOTICES | {
    "LICENSE", "licenses/z3-windows-source.txt", "licenses/zig-libcxx-ryu.txt",
    "licenses/zig-libcxx-unicode.txt", "licenses/zig-mingw-pthread.txt",
    "licenses/zig-mingw-stdarg.txt", "licenses/zig-windows-runtime.txt",
    "licenses/zig-0.17.1-manyan-crt-stdarg.txt", "licenses/zig-0.17.1-manyan-mingw-selected.txt",
    "licenses/zig-0.17.1-manyan-musl.txt",
}
V092_COMMIT = "84929a2c85ff53c0a929df207a1b663d2df4b32b"
V093_COMMIT = "6b74b718143cbd962862cf455359acd79185cf74"
V092_NOTICES = V091_NOTICES | {
    "licenses/zig-0.15.2-z3-header-notices.txt",
    "licenses/zig-0.17.1-manyan-headers.txt",
    "licenses/zig-0.17.1-manyan-mingw-references.txt",
    "licenses/emscripten-7.0.0-manyan-wasm.txt",
}
V094_NOTICES = V092_NOTICES | {"licenses/manyan-linux-runtime.txt"}
V098_NOTICES = V094_NOTICES | {"licenses/z3-linux-arm64-runtime.txt", "licenses/z3-linux-x64-runtime.txt"}
V099_NOTICES = V098_NOTICES | {"licenses/zig-0.17.1-manyan-llvm.txt"}
V0925_NOTICES = V099_NOTICES | {"licenses/mingw-w64-widl.txt"}
V0928_NOTICES = V0925_NOTICES | {"licenses/zig-0.17.1-manyan-musl-math.txt"}
# Later sources no longer install Z3 or build its Windows executable.
REQUIRED_NOTICES = V0928_NOTICES - {"licenses/" + name for name in (
    "z3.txt", "z3-windows-source.txt", "z3-linux-arm64-runtime.txt", "z3-linux-x64-runtime.txt",
    "zig-0.15.2-z3-header-notices.txt", "zig-libcxx-ryu.txt", "zig-libcxx-unicode.txt",
    "zig-libcxxabi.txt", "zig-libunwind.txt", "zig-mingw-pthread.txt", "zig-mingw-stdarg.txt",
    "zig-windows-runtime.txt",
)}


def tagged_notices(commit):
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("Expected exact source commit")
    # Use Git objects, never follow a source symlink or extract untrusted tar paths.
    entries = subprocess.check_output(["git", "ls-tree", "-rz", "--full-tree", commit,
                                      "--", "LICENSE", "licenses"])
    result = {}
    for entry in entries.split(b"\0"):
        if not entry:
            continue
        meta, name = entry.decode().split("\t", 1)
        mode, kind, oid = meta.split()
        if mode != "100644" or kind != "blob" or not re.fullmatch(r"[0-9a-f]{40}", oid):
            raise ValueError(f"Unexpected notice object: {name}")
        data = subprocess.check_output(["git", "cat-file", "blob", oid])
        if not data.strip():
            raise ValueError(f"Empty notice: {name}")
        result[name] = sha(data, "sha256")
    return result


def verify_notices(files, expected, commit):
    historical = {
        LEGACY_COMMIT: LEGACY_NOTICES,
        V091_COMMIT: V091_NOTICES,
        V092_COMMIT: V092_NOTICES,
        V093_COMMIT: V092_NOTICES,
        "336014e0957d35dd894a98f74114dd3bbd4110e8": V094_NOTICES,
        "52a6eb51a916a6ad5b0acb383cf8960721cdb126": V094_NOTICES,
        "f6a06e5115c82381c9648894b8fe6e6080097d91": V094_NOTICES,
        "f190808654a617fdad279f5d70293608cab8d810": V094_NOTICES,
        "b6502c06e77b8b57e1ecad6e2298e7fd3e67622b": V098_NOTICES,
        "0169c6660cfe83ffcf3fe6498cb23b2af14e036f": V099_NOTICES,
        "0b8c500486c64f84d3ed62b2581688e4384b9a00": V099_NOTICES,
        "e7a599f7698aa7a0e469d47941d0a530973fd3fb": V099_NOTICES,
        "9fd3dd5b86ebd16e5340c77fcc59c84ffe948e8d": V099_NOTICES,
        "f9dac8c93d2b58300e483422518cba2f31efe31a": V099_NOTICES,
        "6f8ef50b5e436fbdc8e3628a88d954f17bea049f": V099_NOTICES,
        "4f91e9b62989925810057972de67a9e4390254ac": V099_NOTICES,
        "5946de6bc26a9b64d5d7162fe81c1c68f8cb4b20": V099_NOTICES,
        "d11583c6e056a7c5b9c26571c626596ba326209e": V099_NOTICES,
        "013d5d44449e406764a3498de95639c31bdda127": V099_NOTICES,
        "87b0a6491e1ce2741f45f3a9784be8f6a5f99e42": V099_NOTICES,
        "77b6d13b57abfba94de626684c2ce062066318aa": V099_NOTICES,
        "c5b8e3e414a4b87fa3d04734779c48754761b2aa": V099_NOTICES,
        "3101c8bd463e0cb250aa6bf7f0c8a619d2a0633c": V099_NOTICES,
        "6a34bfd476f2db6b014955432f77395c6ea27fd1": V099_NOTICES,
        "865c1d9d073e4f970393ffe07fcb55b0a459aa77": V099_NOTICES,
        "16a27cece7c051963224f965005d507ca6c0ee58": V0925_NOTICES,
        "963a26f51ec1d78db18cbc82636caeb41346d098": V0925_NOTICES,
        "25c97ec75f2247d28001e69419f63878e257544f": V0925_NOTICES,
        "eda2781d5944559bbb464af513b644c4ae49cc75": V0928_NOTICES,
        "6bbeb7bbe6110883a0d3be0461e5c17145041c90": V0928_NOTICES,
        "743cbb1b3801566f6b300414bc84b981148f82c9": V0928_NOTICES,
        "ae2003c7a4031c8049942c5b12705b5eab231fff": V0928_NOTICES,
        "62b030614f178f28ff7ce61d40dab5e624abcaeb": V0928_NOTICES,
        "9c2d8e84cc0dfd587782c04399ecd80954d1929e": V0928_NOTICES,
        "1b6c172450a2dc21d7685377898c26a6a2d99658": V0928_NOTICES,
        "ee98cc229d9fc90844caf310ad5bfc895aab265a": V0928_NOTICES,
        "9af63d8804930d104c17540abf4cc98473d795f7": V0928_NOTICES,
    }
    required = historical.get(commit, REQUIRED_NOTICES)
    missing = required.difference(expected)
    if missing:
        raise ValueError(f"Missing source notices: {sorted(missing)}")
    actual = {name.removeprefix("package/"): hashes[1] for name, hashes in files.items()
              if name == "package/LICENSE" or name.startswith("package/licenses/")}
    if actual != expected:
        different = [key for key in actual.keys() | expected.keys() if actual.get(key) != expected.get(key)]
        raise ValueError(f"Tarball notice inventory differs from source: {sorted(different)}")


def runtime_edges(selected, packages):
    """Resolve exact lock paths, including scoped names and hoisted peers."""
    edges = {}
    for path, entry in selected.items():
        dependencies = entry.get("dependencies", {})
        optional = entry.get("optionalDependencies", {})
        peers = entry.get("peerDependencies", {})
        for name in sorted(dependencies.keys() | optional.keys() | peers.keys()):
            peer = name in peers and name not in dependencies and name not in optional
            peer_optional = peer and entry.get("peerDependenciesMeta", {}).get(name, {}).get("optional") is True
            # A peer must be resolved beside or above the consumer, never
            # from its private node_modules. Root peers use the project root.
            prefix = path + "/" if path else ""
            if peer:
                prefix = prefix.rpartition("node_modules/")[0]
            while True:
                target = prefix + "node_modules/" + name
                if target in selected:
                    break
                if not prefix:
                    target = None
                    break
                prefix = prefix.rpartition("node_modules/")[0]
            if target is None:
                if name in optional or peer_optional:
                    continue
                raise ValueError(f"Missing required runtime dependency {name} from {path}")
            if name in optional or peer_optional:
                kind = "OPTIONAL_DEPENDENCY_OF"
            elif peer:
                kind = "PREREQUISITE_FOR"
            else:
                kind = "DEPENDENCY_OF"
            pair = packages[target]["SPDXID"], packages[path]["SPDXID"]
            # npm emits DEPENDENCY_OF for installed optional peers. Emit the
            # optional classification from the lock in the signed document.
            edges[pair] = (kind, peer_optional)
    return edges


def verify_package_claims(document, root, manifest):
    if "snippets" in document or any("hasFiles" in p for p in document["packages"]):
        raise ValueError("Unexpected alternate file inventory")
    if (document.get("name") != f"{NAME}@{manifest['version']}" or
            not manifest.get("license") or root.get("licenseDeclared") != manifest["license"]):
        raise ValueError("SPDX name or declared license differs from the package manifest")
    identifier = r"[0-9A-Za-z-]+"
    suffix = rf"{identifier}(?:\.{identifier})*"
    version_pattern = rf"[0-9]+\.[0-9]+\.[0-9]+(?:-{suffix})?(?:\+{suffix})?"
    for p in document["packages"]:
        name, version = p.get("name"), p.get("versionInfo")
        part = r"[a-z0-9~-][a-z0-9._~-]*"
        if (not isinstance(name, str) or not re.fullmatch(rf"(?:@{part}/)?{part}", name) or
                not isinstance(version, str) or not re.fullmatch(version_pattern, version)):
            raise ValueError("Unexpected npm name or version for package URL")
        locator = f"pkg:npm/{name.replace('@', '%40')}@{version}"
        if p.get("externalRefs") != [{"referenceCategory": "PACKAGE-MANAGER", "referenceType": "purl",
                                      "referenceLocator": locator}]:
            raise ValueError("SPDX package URL differs from package identity")
        if p is root:
            continue
        if (p.get("filesAnalyzed") is not False or "packageVerificationCode" in p or
                "licenseInfoFromFiles" in p):
            raise ValueError("Unexpected file claims on a source lock dependency")
        checksums = p.get("checksums")
        if not isinstance(checksums, list) or len(checksums) != 1 or not isinstance(checksums[0], dict):
            raise ValueError("Expected a single dependency integrity checksum")
        checksum, = checksums
        lengths = {"SHA1": 40, "SHA256": 64, "SHA384": 96, "SHA512": 128}
        algorithm, value = checksum.get("algorithm"), checksum.get("checksumValue")
        if (not isinstance(algorithm, str) or not isinstance(value, str) or
                len(value) != lengths.get(algorithm) or not re.fullmatch(r"[0-9a-f]+", value)):
            raise ValueError("Malformed dependency integrity checksum")


def spdx_document(full, lock, package, files, tarball, url, commit):
    # npm sbom --omit=dev has omitted direct shared dependencies in observed
    # npm v11 output. Generate from the complete lock and require exact coverage
    # of every conservatively non-dev lock path, including optional platforms.
    document = copy.deepcopy(full)
    if document.get("spdxVersion") != "SPDX-2.3" or document.get("SPDXID") != "SPDXRef-DOCUMENT":
        raise ValueError("Unexpected npm SPDX format")
    selected = {p: v for p, v in lock["packages"].items() if not v.get("dev", False)}
    if not selected or "" not in selected:
        raise ValueError("Missing runtime lock root")
    if selected[""].get("name") != NAME or selected[""].get("version") != package["version"]:
        raise ValueError("Wrong lock root identity")
    for key in ("dependencies", "optionalDependencies", "peerDependencies", "peerDependenciesMeta"):
        if selected[""].get(key, {}) != package.get(key, {}):
            raise ValueError("Source lock dependencies do not match package metadata")
    packages = {}
    for p in document["packages"]:
        path = p.get("packageFileName")
        if path not in selected:
            continue
        expected_name = selected[path].get("name") or path.rsplit("node_modules/", 1)[-1]
        if (path in packages or p.get("versionInfo") != selected[path].get("version")
                or p.get("name") != expected_name):
            raise ValueError(f"Ambiguous or mismatched SPDX lock entry: {path}")
        if path and selected[path].get("license") and p.get("licenseDeclared") != selected[path]["license"]:
            raise ValueError(f"SPDX declared license differs from lock metadata: {path}")
        if path:
            if not selected[path].get("integrity"):
                raise ValueError(f"Missing runtime lock integrity: {path}")
            # npm-generated dependency checksums refer to dependency tarballs,
            # not to files physically bundled in this Chisel tarball.
            integrity = selected[path]["integrity"]
            algorithm, value = integrity.split("-", 1)
            expected = {"algorithm": algorithm.upper(), "checksumValue": base64.b64decode(value, validate=True).hex()}
            if p.get("checksums") != [expected]:
                raise ValueError(f"Missing exact dependency integrity in SPDX: {path}")
        p.setdefault("licenseConcluded", "NOASSERTION")
        p.setdefault("copyrightText", "NOASSERTION")
        packages[path] = p
    if packages.keys() != selected.keys():
        raise ValueError(f"Missing runtime lock entries: {sorted(selected.keys() - packages.keys())}; "
                         "npm SPDX may collapse identical name/version paths; exact path coverage is required")
    ids = {p["SPDXID"] for p in packages.values()}
    if len(ids) != len(packages):
        raise ValueError("Ambiguous runtime SPDX IDs")
    root = packages[""]
    root_id = root["SPDXID"]
    if document.get("documentDescribes") != [root_id]:
        raise ValueError("Wrong SPDX root")
    if "SPDXRef-DOCUMENT" in ids:
        raise ValueError("Runtime package ID collides with document")
    ids.add("SPDXRef-DOCUMENT")
    relations = [r for r in document["relationships"]
                 if r["spdxElementId"] in ids and r["relatedSpdxElement"] in ids]
    # SPDX encodes npm dependencies in inverse direction (dependency OF
    # depender). Traverse only the document's exact root and runtime edges,
    # not arbitrary relationships, DEV_DEPENDENCY_OF, or disconnected cycles.
    graph = {ident: set() for ident in ids}
    describes = [r for r in relations if r["relationshipType"] == "DESCRIBES"]
    if describes != [{"spdxElementId": "SPDXRef-DOCUMENT", "relationshipType": "DESCRIBES",
                      "relatedSpdxElement": root_id}]:
        raise ValueError("Missing or ambiguous document-to-root relationship")
    graph["SPDXRef-DOCUMENT"].add(root_id)
    expected = runtime_edges(selected, packages)
    observed = {}
    for relation in relations:
        a, b, kind = (relation["spdxElementId"], relation["relatedSpdxElement"],
                      relation["relationshipType"])
        if kind in {"DESCRIBES", "DEV_DEPENDENCY_OF"}:
            continue
        if kind == "DEPENDS_ON":
            a, b, kind = b, a, "DEPENDENCY_OF"
        if kind not in {"DEPENDENCY_OF", "OPTIONAL_DEPENDENCY_OF", "PREREQUISITE_FOR"}:
            raise ValueError("Unsupported runtime relationship in SPDX")
        if (a, b) in observed:
            raise ValueError("Duplicate runtime lock edge in SPDX")
        observed[a, b] = kind
        graph[b].add(a)
    reached = {"SPDXRef-DOCUMENT"}
    frontier = ["SPDXRef-DOCUMENT"]
    while frontier:
        for dependency in graph[frontier.pop()] - reached:
            reached.add(dependency)
            frontier.append(dependency)
    if reached != ids:
        raise ValueError("Unreachable runtime lock entries in SPDX graph")
    if observed.keys() != expected.keys():
        raise ValueError("SPDX dependency graph differs from runtime lock edges")
    relations = list(describes)
    for (a, b), (kind, peer_optional) in expected.items():
        if observed[a, b] != kind and not (peer_optional and observed[a, b] == "DEPENDENCY_OF"):
            raise ValueError("Wrong runtime lock edge type in SPDX")
        relations.append({"spdxElementId": a, "relationshipType": kind, "relatedSpdxElement": b})
    filename = registry_filename(package["version"])
    metadata, spdx_files, contains = archive_inventory(root_id, files, tarball, filename, url, ids)
    root.update(metadata)
    root["comment"] = ("Exact published tarball files; dependency packages describe a conservative "
                       "non-dev source lock inventory, not bundled dependency contents or a consumer's final resolution. "
                       "Managed native downloads are separate artifacts with separate audit evidence. "
                       f"Verified immutable source tag commit: {commit}.")
    document.update(packages=list(packages.values()), files=spdx_files, relationships=relations + contains)
    verify_package_claims(document, root, package)
    return document


def archive_inventory(root_id, files, tarball, filename, url, ids):
    metadata = dict(packageFileName=filename, downloadLocation=url, filesAnalyzed=True,
                    checksums=[{"algorithm": "SHA256", "checksumValue": sha(tarball, "sha256")},
                               {"algorithm": "SHA512", "checksumValue": sha(tarball, "sha512")}],
                    packageVerificationCode={"packageVerificationCodeValue":
                        sha("".join(sorted(value[0] for value in files.values())).encode(), "sha1")},
                    licenseConcluded="NOASSERTION", licenseInfoFromFiles=["NOASSERTION"],
                    copyrightText="NOASSERTION")
    contains = []
    spdx_files = []
    for i, (name, (sha1, sha256)) in enumerate(sorted(files.items()), 1):
        ident = f"SPDXRef-ChiselFile-{i}"
        if ident in ids:
            raise ValueError("SPDX file identifier collision")
        spdx_files.append({"SPDXID": ident, "fileName": "./" + name,
                           "checksums": [{"algorithm": "SHA1", "checksumValue": sha1},
                                         {"algorithm": "SHA256", "checksumValue": sha256}],
                           "licenseConcluded": "NOASSERTION", "licenseInfoInFiles": ["NOASSERTION"],
                           "copyrightText": "NOASSERTION"})
        contains.append({"spdxElementId": root_id, "relationshipType": "CONTAINS", "relatedSpdxElement": ident})
    return metadata, spdx_files, contains


def verify_archive(document, tarball):
    package, files = inspect_stream(io.BytesIO(tarball))
    version = package.get("version")
    if package.get("name") != NAME or not isinstance(version, str) or not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version):
        raise ValueError("Unexpected tarball identity")
    filename = registry_filename(version)
    url = f"https://registry.npmjs.org/@toiroakr/chisel/-/{filename}"
    if not isinstance(document, dict) or document.get("SPDXID") != "SPDXRef-DOCUMENT":
        raise ValueError("Invalid SPDX document")
    for key in ("packages", "files", "relationships"):
        if not isinstance(document.get(key), list) or not all(isinstance(row, dict) for row in document[key]):
            raise ValueError(f"Missing or malformed SPDX {key}")
    if not all(isinstance(p.get("SPDXID"), str) for p in document["packages"]):
        raise ValueError("Missing SPDX package identifier")
    described = document.get("documentDescribes")
    if not isinstance(described, list) or len(described) != 1 or not isinstance(described[0], str):
        raise ValueError("Expected a single SPDX package")
    root_id = described[0]
    ids = {p["SPDXID"] for p in document["packages"]}
    if "SPDXRef-DOCUMENT" in ids or len(ids) != len(document["packages"]):
        raise ValueError("Ambiguous SPDX identifiers")
    root, = [p for p in document["packages"] if p["SPDXID"] == root_id]
    metadata, entries, contains = archive_inventory(root_id, files, tarball, filename, url, ids)
    metadata.update(name=NAME, versionInfo=version)
    if any(root.get(key) != value for key, value in metadata.items()) or root.get("filesAnalyzed") is not True:
        raise ValueError("SPDX package differs from the tarball")
    verify_package_claims(document, root, package)
    links = []
    for relation in document["relationships"]:
        if not all(isinstance(relation.get(key), str) for key in ("spdxElementId", "relatedSpdxElement", "relationshipType")):
            raise ValueError("Malformed SPDX relationship")
        kind = relation["relationshipType"]
        if kind in ("DESCRIBES", "CONTAINS"):
            links.append(relation)
        elif (kind not in ("DEPENDENCY_OF", "OPTIONAL_DEPENDENCY_OF", "PREREQUISITE_FOR") or
              relation["spdxElementId"] not in ids or relation["relatedSpdxElement"] not in ids):
            raise ValueError("Unexpected relationship in archive inventory")
    describes = {"spdxElementId": "SPDXRef-DOCUMENT", "relationshipType": "DESCRIBES", "relatedSpdxElement": root_id}
    if document["files"] != entries or links != [describes, *contains]:
        raise ValueError("SPDX inventory differs from tarball files")
    return filename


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


def verify_predicate(results, expected, subject_sha, filename):
    """Bind successful gh verification output to the exact local SPDX document."""
    if not isinstance(results, list) or not re.fullmatch(r"[0-9a-f]{64}", subject_sha):
        raise ValueError("Invalid verified attestation result")
    if not isinstance(expected, dict) or expected.get("spdxVersion") != "SPDX-2.3":
        raise ValueError("Invalid expected SPDX document")
    canonical = lambda value: json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
    for result in results:
        verified = result.get("verificationResult") if isinstance(result, dict) else None
        statement = verified.get("statement") if isinstance(verified, dict) else None
        if not isinstance(statement, dict):
            continue
        subjects = statement.get("subject")
        if (statement.get("_type") == "https://in-toto.io/Statement/v1"
                and statement.get("predicateType") == "https://spdx.dev/Document/v2.3"
                and canonical(statement.get("predicate")) == canonical(expected)
                and subjects == [{"name": filename, "digest": {"sha256": subject_sha}}]):
            return
    raise ValueError("No verified attestation contains the exact SPDX document and tarball SHA256")


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "verify-notices":
        verify = argparse.ArgumentParser()
        verify.add_argument("--tarball", type=pathlib.Path, required=True)
        verify.add_argument("--commit", required=True)
        verify.add_argument("--check-lock-graph", type=pathlib.Path)
        args = verify.parse_args(sys.argv[2:])
        if args.tarball.stat().st_size > MAX_BYTES:
            raise ValueError("Tarball exceeds inventory size limit")
        packed, files = inspect_tarball(args.tarball)
        notices = tagged_notices(args.commit)
        verify_notices(files, notices, args.commit)
        print(f"Verified {len(notices)} exact npm notices against {args.commit}")
        if args.check_lock_graph:
            package = load_unique_json(pathlib.Path("package.json").read_text())
            matches_metadata(package, packed)
            # Exercise the real lock graph on PRs without publishing a document.
            model = spdx_document(load_unique_json(args.check_lock_graph.read_text()),
                                  load_unique_json(pathlib.Path("package-lock.json").read_text()),
                                  package, files, args.tarball.read_bytes(),
                                  "NOASSERTION", args.commit)
            print(f"Checked {len(model['packages'])} non-dev package entries against npm SPDX")
        return
    if len(sys.argv) > 1 and sys.argv[1] == "verify-predicate":
        verify = argparse.ArgumentParser()
        verify.add_argument("--tarball", type=pathlib.Path, required=True)
        verify.add_argument("--spdx", type=pathlib.Path, required=True)
        verify.add_argument("--verification", type=pathlib.Path, required=True)
        args = verify.parse_args(sys.argv[2:])
        if args.tarball.stat().st_size > MAX_BYTES:
            raise ValueError("Tarball exceeds inventory size limit")
        results = load_unique_json(args.verification.read_text())
        document = load_unique_json(args.spdx.read_text())
        tarball = args.tarball.read_bytes()
        filename = verify_archive(document, tarball)
        verify_predicate(results, document, sha(tarball, "sha256"), filename)
        print("Verified signed exact SPDX predicate and tarball SHA-256")
        return
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-dir", type=pathlib.Path, required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--registry", type=pathlib.Path, required=True)
    parser.add_argument("--signatures", type=pathlib.Path, required=True)
    parser.add_argument("--audit-consumer", type=pathlib.Path)
    parser.add_argument("--tarball", type=pathlib.Path, required=True)
    parser.add_argument("--full-spdx", type=pathlib.Path, required=True)
    parser.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args()
    package = load_unique_json((args.source_dir / "package.json").read_text())
    version = package["version"]
    if package["name"] != NAME or not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version):
        raise ValueError("Unexpected stable package identity")
    if args.tarball.stat().st_size > MAX_BYTES:
        raise ValueError("Tarball exceeds inventory size limit")
    tarball = args.tarball.read_bytes()
    url = verify_registry(load_unique_json(args.registry.read_text()), version, tarball)
    if args.audit_consumer is not None:
        args.signatures.write_bytes(audit_consumer(args.audit_consumer, version, args.commit, tarball))
    else:
        verify_report(load_unique_json(args.signatures.read_text()), version, args.commit, tarball)
    published, files = inspect_tarball(args.tarball)
    matches_metadata(package, published)
    verify_notices(files, tagged_notices(args.commit), args.commit)
    document = spdx_document(load_unique_json(args.full_spdx.read_text()),
                             load_unique_json((args.source_dir / "package-lock.json").read_text()),
                             package, files, tarball, url, args.commit)
    args.out.write_text(json.dumps(document, indent=2) + "\n")
    print(f"Verified exact tarball SHA-256 {sha(tarball, 'sha256')}; {len(files)} files, "
          f"{len(document['packages'])} conservatively non-dev locked package entries")


if __name__ == "__main__":
    main()
