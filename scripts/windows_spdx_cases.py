import copy
import hashlib
import json
import pathlib
import sys
import tempfile
from unittest.mock import patch


def check_executable(case, main, data, doc):
    name = doc["packages"][0]["name"]
    with tempfile.TemporaryDirectory() as tmp:
        binary, spdx, report = (pathlib.Path(tmp) / f for f in ("renamed.exe", "spdx", "verified"))
        args = ["sbom", "verify-predicate", "--binary", str(binary), "--spdx", str(spdx),
                "--verification", str(report)]

        def check(document, subject=name, content=data):
            statement = {"_type": "https://in-toto.io/Statement/v1", "predicate": document,
                         "predicateType": "https://spdx.dev/Document/v2.3",
                         "subject": [{"name": subject, "digest": {"sha256": hashlib.sha256(content).hexdigest()}}]}
            binary.write_bytes(content)
            spdx.write_text(json.dumps(document))
            report.write_text(json.dumps([{"verificationResult": {"statement": statement}}]))
            with patch.object(sys, "argv", args):
                main()

        check(doc)
        with case.subTest(case="misnamed"), case.assertRaises(ValueError):
            check(doc, "other.exe")
        with case.subTest(case="unpinned"), case.assertRaises(ValueError):
            check(doc, content=data + b"x")
        for field in ("name", "versionInfo", "checksums", "packageVerificationCode", "packageFileName", "downloadLocation"):
            wrong = copy.deepcopy(doc)
            wrong["packages"][0][field] = "other"
            with case.subTest(field=field), case.assertRaises(ValueError):
                check(wrong)
        for field in ("fileName", "checksums", "fileTypes"):
            wrong = copy.deepcopy(doc)
            wrong["files"][0][field] = "other"
            with case.subTest(field=field), case.assertRaises(ValueError):
                check(wrong)
        wrong = dict(doc, relationships=[r for r in doc["relationships"] if r["relationshipType"] != "CONTAINS"])
        with case.subTest(case="missing containment"), case.assertRaises(ValueError):
            check(wrong)
        namespace = doc["documentNamespace"].replace("/x64/", "/arm64/")
        for field, value in (("name", "another.exe"), ("documentDescribes", []),
                             ("snippets", [{"SPDXID": "SPDXRef-Binary"}]), ("documentNamespace", namespace),
                             ("packages", doc["packages"] * 2), ("files", doc["files"] * 2)):
            with case.subTest(field=field), case.assertRaises(ValueError):
                check({**doc, field: value})
