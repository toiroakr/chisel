"""Compare successful gh verification results with a pinned Windows executable."""
import hashlib
import json
import re


def verify_predicate(results, expected, subject_sha, name):
    if not isinstance(expected, dict) or expected.get("spdxVersion") != "SPDX-2.3":
        raise ValueError("Invalid expected SPDX-2.3 document")
    if not isinstance(results, list) or not re.fullmatch(r"[0-9a-f]{64}", subject_sha):
        raise ValueError("Invalid verified attestation result")
    canonical = lambda value: json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
    for result in results:
        verified = result.get("verificationResult") if isinstance(result, dict) else None
        statement = verified.get("statement") if isinstance(verified, dict) else None
        if (isinstance(statement, dict) and statement.get("_type") == "https://in-toto.io/Statement/v1"
                and statement.get("predicateType") == "https://spdx.dev/Document/v2.3"
                and statement.get("subject") == [{"name": name, "digest": {"sha256": subject_sha}}]
                and canonical(statement.get("predicate")) == canonical(expected)):
            return
    raise ValueError("No verified attestation contains the exact SPDX document and named subject SHA256")


def verify_executable(results, doc, path, version, pins, title_suffix, prefix):
    with path.open("rb") as stream:
        binary = stream.read(max(size for _, _, size, _ in pins) + 1)
    sha = hashlib.sha256(binary).hexdigest()
    matches = [(arch, name) for arch, name, size, digest in pins if (size, digest) == (len(binary), sha)]
    if len(matches) != 1:
        raise ValueError("Expected exactly one pinned Windows executable")
    (arch, name), = matches
    verify_predicate(results, doc, sha, name)
    if (doc.get("name") != name + title_suffix or doc.get("SPDXID") != "SPDXRef-DOCUMENT"
            or doc.get("documentDescribes") != ["SPDXRef-Binary"]):
        raise ValueError("Unexpected SPDX document root")
    namespace = doc.get("documentNamespace")
    start = "https://github.com/toiroakr/chisel/spdx/" + prefix
    pattern = re.escape(start) + r"[0-9a-f]{40}/" + arch + "/" + sha + r"/[0-9a-f]{64}"
    if not isinstance(namespace, str) or not re.fullmatch(pattern, namespace):
        raise ValueError("SPDX namespace differs from the executable")
    for field in ("packages", "files", "relationships"):
        if not isinstance(doc.get(field), list) or not all(isinstance(v, dict) for v in doc[field]):
            raise ValueError(f"Unexpected SPDX {field}")
    ids = [p.get("SPDXID") for p in doc["packages"]]
    if ("snippets" in doc or not all(isinstance(i, str) for i in ids) or len(ids) != len(set(ids))
            or {"SPDXRef-DOCUMENT", "SPDXRef-Executable"}.intersection(ids)
            or any("hasFiles" in p for p in doc["packages"])):
        raise ValueError("Ambiguous SPDX package inventory")
    root, = [p for p in doc["packages"] if p["SPDXID"] == "SPDXRef-Binary"]
    sha1 = hashlib.sha1(binary).hexdigest()
    code = hashlib.sha1(sha1.encode()).hexdigest()
    checksum = {"algorithm": "SHA256", "checksumValue": sha}
    if (root.get("name") != name or root.get("versionInfo") != version or root.get("filesAnalyzed") is not True
            or root.get("packageFileName", name) != name or root.get("downloadLocation") != "NOASSERTION"
            or root.get("checksums") != [checksum]
            or root.get("packageVerificationCode") != {"packageVerificationCodeValue": code}):
        raise ValueError("SPDX package differs from the executable")
    file, = doc["files"]
    if (file.get("SPDXID") != "SPDXRef-Executable" or file.get("fileName") != "./" + name
            or file.get("fileTypes") != ["BINARY"]
            or file.get("checksums") != [{"algorithm": "SHA1", "checksumValue": sha1}, checksum]):
        raise ValueError("SPDX file differs from the executable")
    links = []
    for edge in doc["relationships"]:
        kind = edge.get("relationshipType")
        if kind in ("DESCRIBES", "CONTAINS"):
            links.append((edge.get("spdxElementId"), kind, edge.get("relatedSpdxElement")))
        elif (kind not in ("BUILD_DEPENDENCY_OF", "DYNAMIC_LINK", "GENERATED_FROM", "STATIC_LINK")
              or edge.get("spdxElementId") not in ids or edge.get("relatedSpdxElement") not in ids):
            raise ValueError("Unexpected SPDX dependency relationship")
    if links != [("SPDXRef-DOCUMENT", "DESCRIBES", "SPDXRef-Binary"),
                 ("SPDXRef-Binary", "CONTAINS", "SPDXRef-Executable")]:
        raise ValueError("Unexpected SPDX executable relationships")
