"""Offline negative cases for the metadata binding and artifact inventory."""
import base64
import copy
import hashlib
import importlib.util
import io
import json
import pathlib
import tarfile
import tempfile
import sys
import subprocess
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("package_sbom", pathlib.Path(__file__).with_name("package-sbom.py"))
sbom = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sbom)
VERSION = "0.9.0"
COMMIT = "a" * 40
URL = f"https://registry.npmjs.org/@toiroakr/chisel/-/chisel-{VERSION}.tgz"


def integrity(data):
    return "sha512-" + base64.b64encode(hashlib.sha512(data).digest()).decode()


def report(data):
    subject = [{"name": f"pkg:npm/%40toiroakr/chisel@{VERSION}", "digest": {"sha512": hashlib.sha512(data).hexdigest()}}]
    predicates = {
        "https://github.com/npm/attestation/tree/main/specs/publish/v0.1": {"name": "@toiroakr/chisel", "version": VERSION, "registry": "https://registry.npmjs.org"},
        "https://slsa.dev/provenance/v1": {"runDetails": {
            "builder": {"id": "https://github.com/actions/runner/github-hosted"},
        }, "buildDefinition": {
            "buildType": "https://slsa-framework.github.io/github-actions-buildtypes/workflow/v1",
            "externalParameters": {"workflow": {"ref": "refs/heads/main", "repository": "https://github.com/toiroakr/chisel",
                                                 "path": ".github/workflows/release.yml"}},
            "internalParameters": {"github": {"event_name": "push", "repository_id": "1375054096",
                                              "repository_owner_id": "3090700"}},
            "resolvedDependencies": [{"uri": "git+https://github.com/toiroakr/chisel@refs/heads/main", "digest": {"gitCommit": COMMIT}}],
        }},
    }
    bundles = []
    for kind, predicate in predicates.items():
        statement = {"predicateType": kind, "subject": subject, "predicate": predicate}
        bundles.append({"predicateType": kind, "bundle": {"dsseEnvelope": {
            "payload": base64.b64encode(json.dumps(statement).encode()).decode()}}})
    return {"invalid": [], "missing": [], "verified": [{"name": "@toiroakr/chisel", "version": VERSION,
             "registry": "https://registry.npmjs.org/", "attestationBundles": bundles}]}


class TestPackageSbom(unittest.TestCase):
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
            args = ["sbom", "verify-predicate", "--tarball", str(subject),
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

    def setUp(self):
        self.pkg = {"name": "@toiroakr/chisel", "version": VERSION, "license": "MIT", "dependencies": {"dep": "^1.0.0"}}
        self.lock = {"packages": {"": copy.deepcopy(self.pkg), "node_modules/dep": {
            "version": "1.0.0", "license": "MIT", "optionalDependencies": {"optional": "2"}, "integrity": integrity(b"dependency")},
            "node_modules/optional": {"version": "2.0.0", "license": "MIT", "optional": True,
                                      "integrity": integrity(b"platform optional")},
            "node_modules/dev": {"version": "1.0.0", "dev": True}}}
        self.full = {"spdxVersion": "SPDX-2.3", "SPDXID": "SPDXRef-DOCUMENT",
                     "documentDescribes": ["SPDXRef-root"], "packages": [
            {"SPDXID": "SPDXRef-root", "packageFileName": "", "name": "@toiroakr/chisel", "versionInfo": VERSION},
            {"SPDXID": "SPDXRef-dep", "packageFileName": "node_modules/dep", "name": "dep", "versionInfo": "1.0.0",
             "licenseDeclared": "MIT", "checksums": [{"algorithm": "SHA512", "checksumValue": hashlib.sha512(b"dependency").hexdigest()}]},
            {"SPDXID": "SPDXRef-optional", "packageFileName": "node_modules/optional", "name": "optional",
             "versionInfo": "2.0.0", "licenseDeclared": "MIT",
             "checksums": [{"algorithm": "SHA512", "checksumValue": hashlib.sha512(b"platform optional").hexdigest()}]},
            {"SPDXID": "SPDXRef-dev", "packageFileName": "node_modules/dev", "name": "dev", "versionInfo": "1.0.0"},
        ], "relationships": [
            {"spdxElementId": "SPDXRef-DOCUMENT", "relationshipType": "DESCRIBES", "relatedSpdxElement": "SPDXRef-root"},
            {"spdxElementId": "SPDXRef-dep", "relationshipType": "DEPENDENCY_OF", "relatedSpdxElement": "SPDXRef-root"},
            {"spdxElementId": "SPDXRef-optional", "relationshipType": "OPTIONAL_DEPENDENCY_OF", "relatedSpdxElement": "SPDXRef-dep"},
            {"spdxElementId": "SPDXRef-dev", "relationshipType": "DEV_DEPENDENCY_OF", "relatedSpdxElement": "SPDXRef-root"},
        ]}
        self.full["name"] = f"@toiroakr/chisel@{VERSION}"
        self.full["packages"][0]["licenseDeclared"] = "MIT"
        for package in self.full["packages"]:
            package["filesAnalyzed"] = False
            name = package["name"].replace("@", "%40")
            package["externalRefs"] = [{"referenceCategory": "PACKAGE-MANAGER", "referenceType": "purl",
                                        "referenceLocator": f"pkg:npm/{name}@{package['versionInfo']}"}]
        self.files = {"package/package.json": (hashlib.sha1(b"file").hexdigest(), hashlib.sha256(b"file").hexdigest())}

    def inventory(self, full=None, lock=None):
        return sbom.spdx_document(self.full if full is None else full,
                                  self.lock if lock is None else lock, self.pkg, self.files,
                                  b"tarball", URL, COMMIT)

    def conflicting_claims(self):
        return {
            "snippet ID": lambda d: d.update(snippets=[{"SPDXID": "SPDXRef-root"}]),
            "document name": lambda d: d.update(name="other@1.0.0"),
            "root purl": lambda d: d["packages"][0]["externalRefs"][0].update(referenceLocator="pkg:npm/other@1"),
            "root license": lambda d: d["packages"][0].update(licenseDeclared="ISC"),
            "dependency purl": lambda d: d["packages"][1].update(externalRefs=d["packages"][0]["externalRefs"]),
            "malformed checksum": lambda d: d["packages"][1].update(checksums=[None]),
            "truncated checksum": lambda d: d["packages"][1]["checksums"][0].update(checksumValue="abcd"),
            "second checksum": lambda d: d["packages"][1]["checksums"].append(
                {"algorithm": "SHA512", "checksumValue": "f" * 128}),
            "dependency files": lambda d: d["packages"][1].update(filesAnalyzed=True),
            "verification code": lambda d: d["packages"][1].update(
                packageVerificationCode={"packageVerificationCodeValue": "0" * 40}),
            "alternate ownership": lambda d: d["packages"][1].update(hasFiles=["SPDXRef-ChiselFile-1"]),
        }

    def test_generation_rejects_conflicting_package_and_file_claims(self):
        for case, change in self.conflicting_claims().items():
            full = copy.deepcopy(self.full)
            change(full)
            with self.subTest(case=case), self.assertRaises(ValueError):
                self.inventory(full=full)

    def test_exact_registry(self):
        registry = {"name": "@toiroakr/chisel", "version": VERSION, "dist": {"tarball": URL, "integrity": integrity(b"bytes")}}
        self.assertEqual(sbom.verify_registry(registry, VERSION, b"bytes"), URL)
        with self.assertRaises(ValueError):
            sbom.verify_registry(registry, VERSION, b"changed")
        registry["dist"]["tarball"] = "https://example.com/chisel.tgz"
        with self.assertRaises(ValueError):
            sbom.verify_registry(registry, VERSION, b"bytes")

    def test_verified_subject_and_source(self):
        data = b"bytes"
        sbom.verify_report(report(data), VERSION, COMMIT, data)
        for commit, tarball in [("b" * 40, data), (COMMIT, b"changed")]:
            with self.assertRaises(ValueError):
                sbom.verify_report(report(data), VERSION, commit, tarball)
        for i in (0, 1):
            missing = report(data)
            missing["verified"][0]["attestationBundles"].pop(i)
            with self.assertRaises(ValueError):
                sbom.verify_report(missing, VERSION, COMMIT, data)
        for key, value in [("name", "wrong"), ("version", "9.9.9")]:
            wrong = report(data)
            wrong["verified"][0][key] = value
            with self.assertRaises(ValueError):
                sbom.verify_report(wrong, VERSION, COMMIT, data)
        for kind in ("https://example.com/publish", "https://example.com/provenance"):
            wrong = report(data)
            index = int(kind.endswith("provenance"))
            wrong["verified"][0]["attestationBundles"][index]["predicateType"] = kind
            with self.assertRaises(ValueError):
                sbom.verify_report(wrong, VERSION, COMMIT, data)
        failed = report(data)
        failed["invalid"] = ["invalid"]
        with self.assertRaises(ValueError):
            sbom.verify_report(failed, VERSION, COMMIT, data)

    def test_rejects_provenance_from_a_different_or_unidentified_publisher(self):
        for path, value in (
            ("buildDefinition.buildType", "other"),
            ("runDetails.builder.id", "https://github.com/actions/runner/self-hosted"),
            ("buildDefinition.internalParameters.github.repository_id", "1"),
            ("buildDefinition.internalParameters.github.repository_owner_id", "2"),
        ):
            for replacement in (value, None):
                with self.subTest(path=path, value=replacement):
                    wrong = report(b"bytes")
                    item = wrong["verified"][0]["attestationBundles"][1]
                    envelope = item["bundle"]["dsseEnvelope"]
                    statement = json.loads(base64.b64decode(envelope["payload"]))
                    target = statement["predicate"]
                    *keys, field = path.split(".")
                    for key in keys:
                        target = target[key]
                    if replacement is None:
                        del target[field]
                    else:
                        target[field] = replacement
                    envelope["payload"] = base64.b64encode(json.dumps(statement).encode()).decode()
                    with self.assertRaisesRegex(ValueError, "publisher"):
                        sbom.verify_report(wrong, VERSION, COMMIT, b"bytes")

    def test_incomplete_audit_repeats_the_entire_verification_without_combining_reports(self):
        complete = report(b"bytes")
        partial = []
        for index in (0, 1):
            one = copy.deepcopy(complete)
            one["verified"][0]["attestationBundles"].pop(index)
            partial.append(json.dumps(one).encode())
        with patch.object(sbom.subprocess, "check_output", side_effect=partial + [json.dumps(complete).encode()]) as audit, \
                patch.object(sbom.time, "sleep") as sleep:
            actual = sbom.audit_consumer("consumer", VERSION, COMMIT, b"bytes")
        self.assertEqual(json.loads(actual), complete)
        self.assertEqual(audit.call_count, 3)
        self.assertEqual(sleep.call_count, 2)
        caches = []
        for call in audit.call_args_list:
            args = call.args[0]
            self.assertEqual(args[:-1], [
                "npm", "audit", "signatures", "--json", "--include-attestations", "--prefer-online", "--cache"])
            caches.append(pathlib.Path(args[-1]))
        self.assertEqual(len(set(caches)), 3)
        self.assertFalse(any(cache.exists() for cache in caches))
        self.assertEqual(audit.call_args.kwargs["cwd"], "consumer")

    def test_consumer_audit_discards_the_cache_after_an_npm_failure(self):
        caches = []

        def fail(args, **kwargs):
            cache = pathlib.Path(args[args.index("--cache") + 1])
            self.assertEqual(list(cache.iterdir()), [])
            (cache / "partial").write_text("incomplete")
            caches.append(cache)
            raise subprocess.CalledProcessError(1, args)

        with patch.object(sbom.subprocess, "check_output", side_effect=fail):
            with self.assertRaises(subprocess.CalledProcessError):
                sbom.audit_consumer("consumer", VERSION, COMMIT, b"bytes")
        self.assertEqual(len(caches), 1)
        self.assertFalse(caches[0].exists())

    def test_persistently_incomplete_audit_fails_closed(self):
        one = report(b"bytes")
        one["verified"][0]["attestationBundles"].pop()
        with patch.object(sbom.subprocess, "check_output", return_value=json.dumps(one).encode()) as audit, \
                patch.object(sbom.time, "sleep") as sleep:
            with self.assertRaisesRegex(ValueError, "Missing verified"):
                sbom.audit_consumer("consumer", VERSION, COMMIT, b"bytes")
        self.assertEqual(audit.call_count, 4)
        self.assertEqual(sleep.call_count, 3)

    def test_failed_or_invalid_audit_is_never_retried(self):
        incomplete = report(b"bytes")
        incomplete["verified"][0]["attestationBundles"].pop(0)
        invalid = report(b"bytes")
        invalid["invalid"] = ["bad"]
        empty = report(b"bytes")
        empty["verified"][0]["attestationBundles"] = []
        for bad, commit, data in [(incomplete, "b" * 40, b"bytes"), (incomplete, COMMIT, b"changed"),
                                  (empty, COMMIT, b"bytes"), (invalid, COMMIT, b"bytes")]:
            with patch.object(sbom.subprocess, "check_output", return_value=json.dumps(bad).encode()) as audit, \
                    patch.object(sbom.time, "sleep") as sleep:
                with self.assertRaises(ValueError):
                    sbom.audit_consumer("consumer", VERSION, commit, data)
                audit.assert_called_once()
                sleep.assert_not_called()
        with patch.object(sbom.subprocess, "check_output", side_effect=subprocess.CalledProcessError(1, "npm")) as audit:
            with self.assertRaises(subprocess.CalledProcessError):
                sbom.audit_consumer("consumer", VERSION, COMMIT, b"bytes")
            audit.assert_called_once()

    def test_exact_published_manifest(self):
        sbom.matches_metadata(self.pkg, copy.deepcopy(self.pkg))
        for key, value in (("license", "ISC"), ("dependencies", {}), ("bin", {"chisel": "changed.js"}),
                           ("exports", "./other.js"), ("type", "commonjs"), ("scripts", {"postinstall": "unexpected"})):
            changed = copy.deepcopy(self.pkg)
            changed[key] = value
            with self.subTest(field=key), self.assertRaises(ValueError):
                sbom.matches_metadata(self.pkg, changed)

    def test_dependency_build_metadata_is_part_of_the_package_url(self):
        for version in ("1.0.0+build", "1.0.0-rc.1+build.019", "1.0.0+alpha-beta"):
            with self.subTest(version=version):
                self.lock["packages"]["node_modules/dep"]["version"] = version
                dep = self.full["packages"][1]
                dep["versionInfo"] = version
                ref = dep["externalRefs"][0]
                ref["referenceLocator"] = f"pkg:npm/dep@{version}"
                actual = self.inventory()["packages"][1]
                self.assertEqual(actual["externalRefs"][0]["referenceLocator"], ref["referenceLocator"])
                ref["referenceLocator"] = "pkg:npm/dep@1.0.0"
                with self.assertRaisesRegex(ValueError, "package URL differs"):
                    self.inventory()

    def test_runtime_lock_coverage(self):
        result = self.inventory()
        self.assertEqual([p["name"] for p in result["packages"]], ["@toiroakr/chisel", "dep", "optional"])
        self.assertEqual(result["files"][0]["fileName"], "./package/package.json")
        self.assertEqual(result["packages"][0]["checksums"][0]["checksumValue"], hashlib.sha256(b"tarball").hexdigest())
        for field, value in [("name", "wrong"), ("versionInfo", "2.0.0"),
                             ("licenseDeclared", "ISC"), ("checksums", [])]:
            changed = copy.deepcopy(self.full)
            changed["packages"][1][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.inventory(full=changed)
        for i in (1, 2):
            missing = copy.deepcopy(self.full)
            missing["packages"].pop(i)
            with self.assertRaises(ValueError):
                self.inventory(full=missing)
        mismatch = copy.deepcopy(self.lock)
        mismatch["packages"][""]["dependencies"] = {"dep": "^2.0.0"}
        with self.assertRaisesRegex(ValueError, "Source lock dependencies"):
            self.inventory(lock=mismatch)
        missing = copy.deepcopy(self.lock)
        del missing["packages"]["node_modules/dep"]["integrity"]
        with self.assertRaises(ValueError):
            self.inventory(lock=missing)

    def test_runtime_graph_requires_directed_reachability_from_document_root(self):
        # Every selected package still has an edge in this disconnected cycle.
        cycle = copy.deepcopy(self.full)
        cycle["relationships"][1]["relatedSpdxElement"] = "SPDXRef-optional"
        with self.assertRaisesRegex(ValueError, "Unreachable runtime"):
            self.inventory(full=cycle)
        for kind in ("DEV_DEPENDENCY_OF", "OTHER"):
            wrong = copy.deepcopy(self.full)
            wrong["relationships"][1]["relationshipType"] = kind
            with self.assertRaisesRegex(ValueError, "Unreachable runtime|Unsupported runtime"):
                self.inventory(full=wrong)
        wrong = copy.deepcopy(self.full)
        wrong["relationships"].pop(0)
        with self.assertRaisesRegex(ValueError, "document-to-root"):
            self.inventory(full=wrong)
        wrong = copy.deepcopy(self.full)
        wrong["relationships"][0]["relatedSpdxElement"] = "SPDXRef-dep"
        with self.assertRaisesRegex(ValueError, "document-to-root"):
            self.inventory(full=wrong)
        forward = copy.deepcopy(self.full)
        forward["relationships"][1] = {"spdxElementId": "SPDXRef-root",
                                      "relationshipType": "DEPENDS_ON",
                                      "relatedSpdxElement": "SPDXRef-dep"}
        self.inventory(full=forward)

    def test_reachable_but_wrong_graph(self):
        # Each mutation still leaves all package IDs reachable from the root.
        for change in ("reparent", "extra", "wrong-kind", "duplicate"):
            full = copy.deepcopy(self.full)
            edges = full["relationships"]
            if change == "reparent":
                edges[2]["relatedSpdxElement"] = "SPDXRef-root"
            elif change == "extra":
                edges.append({**edges[2], "relatedSpdxElement": "SPDXRef-root"})
            elif change == "wrong-kind":
                edges[2]["relationshipType"] = "DEPENDENCY_OF"
            else:
                edges.append(edges[2])
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "lock edge"):
                self.inventory(full=full)
        lock = copy.deepcopy(self.lock)
        lock["packages"]["node_modules/dep"]["dependencies"] = {"unresolved": "1"}
        with self.assertRaisesRegex(ValueError, "Missing required"):
            self.inventory(lock=lock)

    def test_all_hoisted_peer_edges_are_required_even_if_already_reachable(self):
        lock = copy.deepcopy(self.lock)
        lock["packages"]["node_modules/optional"]["peerDependencies"] = {"dep": "1", "absent": "1"}
        lock["packages"]["node_modules/optional"]["peerDependenciesMeta"] = {"absent": {"optional": True}}
        with self.assertRaisesRegex(ValueError, "lock edge"):
            self.inventory(lock=lock)
        full = copy.deepcopy(self.full)
        full["relationships"].append({"spdxElementId": "SPDXRef-dep", "relationshipType": "PREREQUISITE_FOR",
                                      "relatedSpdxElement": "SPDXRef-optional"})
        self.inventory(full=full, lock=lock)
        lock["packages"]["node_modules/optional"]["peerDependenciesMeta"]["dep"] = {"optional": True}
        full["relationships"][-1]["relationshipType"] = "DEPENDENCY_OF"
        result = self.inventory(full=full, lock=lock)
        self.assertIn({**full["relationships"][-1], "relationshipType": "OPTIONAL_DEPENDENCY_OF"},
                      result["relationships"])

    def test_collapsed_duplicate_lock_paths_fail_closed(self):
        duplicate = copy.deepcopy(self.lock)
        duplicate["packages"]["node_modules/optional/node_modules/dep"] = copy.deepcopy(
            duplicate["packages"]["node_modules/dep"])
        with self.assertRaisesRegex(ValueError, "npm SPDX may collapse identical name/version paths"):
            self.inventory(lock=duplicate)
        full = copy.deepcopy(self.full)
        distinct = copy.deepcopy(full["packages"][1])
        distinct.update(SPDXID="SPDXRef-nested-dep", packageFileName="node_modules/optional/node_modules/dep")
        duplicate["packages"]["node_modules/optional"]["dependencies"] = {"dep": "1"}
        full["packages"].append(distinct)
        full["relationships"].append({"spdxElementId": "SPDXRef-optional",
                                      "relationshipType": "OPTIONAL_DEPENDENCY_OF",
                                      "relatedSpdxElement": "SPDXRef-nested-dep"})
        full["relationships"].append({"spdxElementId": "SPDXRef-nested-dep",
                                      "relationshipType": "DEPENDENCY_OF",
                                      "relatedSpdxElement": "SPDXRef-optional"})
        result = self.inventory(full=full, lock=duplicate)
        self.assertIn("node_modules/optional/node_modules/dep",
                      [p["packageFileName"] for p in result["packages"]])
        distinct["SPDXID"] = "SPDXRef-dep"
        with self.assertRaisesRegex(ValueError, "Ambiguous runtime SPDX IDs"):
            self.inventory(full=full, lock=duplicate)

    def test_consumer_rechecks_signed_inventory(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp)
            subject, spdx, verification = (path / name for name in ("renamed.tgz", "spdx", "verified"))
            with tarfile.open(subject, "w:gz") as archive:
                for name, data in [("package.json", json.dumps(self.pkg).encode()), ("LICENSE", b"license")]:
                    header = tarfile.TarInfo("package/" + name)
                    header.size = len(data)
                    archive.addfile(header, io.BytesIO(data))
            package, files = sbom.inspect_tarball(subject)
            data = subject.read_bytes()
            filename = f"chisel-{VERSION}.tgz"
            doc = sbom.spdx_document(self.full, self.lock, package, files, data, URL, COMMIT)
            args = ["sbom", "verify-predicate", "--tarball", str(subject),
                    "--spdx", str(spdx), "--verification", str(verification)]

            def check(document, name=filename):
                statement = {"_type": "https://in-toto.io/Statement/v1",
                             "predicateType": "https://spdx.dev/Document/v2.3", "predicate": document,
                             "subject": [{"name": name, "digest": {"sha256": hashlib.sha256(data).hexdigest()}}]}
                spdx.write_text(json.dumps(document))
                verification.write_text(json.dumps([{"verificationResult": {"statement": statement}}]))
                with patch.object(sys, "argv", args):
                    sbom.main()

            for name, version, locator in (
                ("%40scope/foo", "1.0.0", "pkg:npm/%40scope/foo@1.0.0"),
                ("dep", "1.0.0+", "pkg:npm/dep@1.0.0+"),
                ("dep", "1.0.0+a..b", "pkg:npm/dep@1.0.0+a..b"),
                ("dep", "1.0.0+a+b", "pkg:npm/dep@1.0.0+a+b"),
                ("dep", "1.0.0+build#sub", "pkg:npm/dep@1.0.0+build#sub"),
                ("dep", "1.0.0#sub", "pkg:npm/dep@1.0.0#sub"),
                ("dep", "1.0.0?key=value", "pkg:npm/dep@1.0.0?key=value"),
                ("@scope/../foo", "1.0.0", "pkg:npm/%40scope/../foo@1.0.0"),
            ):
                wrong = copy.deepcopy(doc)
                dep = wrong["packages"][1]
                dep.update(name=name, versionInfo=version)
                dep["externalRefs"][0]["referenceLocator"] = locator
                with self.subTest(locator=locator), self.assertRaises(ValueError):
                    check(wrong)
            for field in ("packages", "files", "relationships"):
                wrong = copy.deepcopy(doc)
                del wrong[field]
                with self.subTest(field=field), self.assertRaises(ValueError):
                    check(wrong)
            check(doc)
            for case, change in self.conflicting_claims().items():
                wrong = copy.deepcopy(doc)
                change(wrong)
                with self.subTest(case=case), self.assertRaises(ValueError):
                    check(wrong)
            with self.subTest(name="other.tgz"), self.assertRaises(ValueError):
                check(doc, "other.tgz")
            for field, value in [("name", "other"), ("versionInfo", "1.0.0"), ("packageFileName", "other.tgz"),
                                 ("downloadLocation", "https://example.com"), ("checksums", []),
                                 ("packageVerificationCode", {})]:
                wrong = copy.deepcopy(doc)
                wrong["packages"][0][field] = value
                with self.subTest(field=field), self.assertRaises(ValueError):
                    check(wrong)
            for mutate in [
                lambda d: d["packages"].append(d["packages"][0]),
                lambda d: d["documentDescribes"].clear(),
                lambda d: d["files"].pop(),
                lambda d: d["files"][0].update(fileName="./package/other"),
                lambda d: d["files"][0]["checksums"][1].update(checksumValue="0" * 64),
                lambda d: d["relationships"].pop(),
                lambda d: d["relationships"].append({"relationshipType": "DEPENDENCY_OF",
                    "spdxElementId": d["files"][0]["SPDXID"], "relatedSpdxElement": "SPDXRef-dep"}),
                lambda d: d["packages"][1].update(hasFiles=["SPDXRef-ChiselFile-0"]),
                lambda d: d["relationships"].append({"relationshipType": "CONTAINED_BY",
                    "spdxElementId": "SPDXRef-ChiselFile-0", "relatedSpdxElement": "SPDXRef-dep"}),
                lambda d: d["relationships"].append({"relationshipType": "DESCRIBED_BY",
                    "spdxElementId": "SPDXRef-dep", "relatedSpdxElement": "SPDXRef-DOCUMENT"}),
                lambda d: d["relationships"].append({"relationshipType": "DEPENDENCY_OF",
                    "spdxElementId": "SPDXRef-ChiselFile-0", "relatedSpdxElement": "SPDXRef-dep"}),
            ]:
                wrong = copy.deepcopy(doc)
                mutate(wrong)
                with self.subTest(document=mutate), self.assertRaises(ValueError):
                    check(wrong)

    def test_registry_filename_is_independent_of_local_name(self):
        root = self.inventory()["packages"][0]
        self.assertEqual(root["packageFileName"], f"chisel-{VERSION}.tgz")

    def test_signed_predicate_binding(self):
        expected = self.inventory()
        subject_sha = hashlib.sha256(b"tarball").hexdigest()
        statement = {"_type": "https://in-toto.io/Statement/v1",
                     "predicateType": "https://spdx.dev/Document/v2.3", "predicate": copy.deepcopy(expected),
                     "subject": [{"name": f"chisel-{VERSION}.tgz", "digest": {"sha256": subject_sha}}]}
        result = [{"verificationResult": {"statement": statement}}]
        sbom.verify_predicate(result, expected, subject_sha, f"chisel-{VERSION}.tgz")
        for extra_digest in (subject_sha, "b" * 64):
            extra = {"name": "other.tgz", "digest": {"sha256": extra_digest}}
            mixed = {**statement, "subject": [*statement["subject"], extra]}
            with self.subTest(extra_digest=extra_digest), self.assertRaises(ValueError):
                sbom.verify_predicate([{"verificationResult": {"statement": mixed}}], expected, subject_sha, f"chisel-{VERSION}.tgz")
        for wrong_type in ("https://spdx.dev/Document", "https://spdx.dev/Document/v2.2"):
            statement = result[0]["verificationResult"]["statement"]
            wrong = [{"verificationResult": {"statement": {**statement, "predicateType": wrong_type}}}]
            with self.subTest(predicate_type=wrong_type), self.assertRaises(ValueError):
                sbom.verify_predicate(wrong, expected, subject_sha, f"chisel-{VERSION}.tgz")
        for mutation in ("statement_type", "predicate", "type", "digest", "unverified", "empty"):
            actual = copy.deepcopy(result)
            actual_statement = actual[0]["verificationResult"]["statement"]
            if mutation == "statement_type":
                actual_statement["_type"] = "https://example.com"
            elif mutation == "predicate":
                actual_statement["predicate"]["packages"][0]["name"] = "unexpected"
            elif mutation == "type":
                actual_statement["predicateType"] = "https://example.com"
            elif mutation == "digest":
                actual_statement["subject"][0]["digest"]["sha256"] = "f" * 64
            elif mutation == "unverified":
                actual = [{"statement": actual_statement}]
            else:
                actual = []
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                sbom.verify_predicate(actual, expected, subject_sha, f"chisel-{VERSION}.tgz")

    def test_notices_must_match_every_tagged_file(self):
        legacy = {
            "licenses/README.md", "licenses/manyan.txt", "licenses/mingw-w64.txt", "licenses/z3.txt",
            "licenses/zig-libcxx.txt", "licenses/zig-libcxxabi.txt", "licenses/zig-libunwind.txt",
            "licenses/zig.txt",
        }
        v091 = legacy | {
            "LICENSE", "licenses/z3-windows-source.txt", "licenses/zig-libcxx-ryu.txt",
            "licenses/zig-libcxx-unicode.txt", "licenses/zig-mingw-pthread.txt",
            "licenses/zig-mingw-stdarg.txt", "licenses/zig-windows-runtime.txt",
            "licenses/zig-0.17.1-manyan-crt-stdarg.txt", "licenses/zig-0.17.1-manyan-mingw-selected.txt",
            "licenses/zig-0.17.1-manyan-musl.txt",
        }
        self.assertEqual(sbom.LEGACY_COMMIT, "c548e8222a3a8477dade9e39b19cf0c8b126e331")
        self.assertEqual(sbom.LEGACY_NOTICES, legacy)
        self.assertEqual(sbom.V091_COMMIT, "05dce66f49831bcd69865ad9bd4cd92c4bed3526")
        self.assertEqual(sbom.V091_NOTICES, v091)
        v092 = v091 | {
            "licenses/zig-0.15.2-z3-header-notices.txt",
            "licenses/zig-0.17.1-manyan-headers.txt",
            "licenses/zig-0.17.1-manyan-mingw-references.txt",
            "licenses/emscripten-7.0.0-manyan-wasm.txt",
        }
        v094 = v092 | {"licenses/manyan-linux-runtime.txt"}
        v098 = v094 | {"licenses/z3-linux-arm64-runtime.txt", "licenses/z3-linux-x64-runtime.txt"}
        v099 = v098 | {"licenses/zig-0.17.1-manyan-llvm.txt"}
        v0925 = v099 | {"licenses/mingw-w64-widl.txt"}
        v0928 = v0925 | {"licenses/zig-0.17.1-manyan-musl-math.txt"}
        required = {
            "LICENSE", "licenses/README.md", "licenses/emscripten-7.0.0-manyan-wasm.txt",
            "licenses/manyan-linux-runtime.txt", "licenses/manyan.txt", "licenses/mingw-w64-widl.txt",
            "licenses/mingw-w64.txt", "licenses/zig-0.17.1-manyan-crt-stdarg.txt",
            "licenses/zig-0.17.1-manyan-headers.txt", "licenses/zig-0.17.1-manyan-llvm.txt",
            "licenses/zig-0.17.1-manyan-mingw-references.txt", "licenses/zig-0.17.1-manyan-mingw-selected.txt",
            "licenses/zig-0.17.1-manyan-musl-math.txt", "licenses/zig-0.17.1-manyan-musl.txt",
            "licenses/zig-libcxx.txt", "licenses/zig.txt",
        }
        with_z3 = {name: "1" * 64 for name in v0928}
        with_z3_files = {"package/" + name: ("", value) for name, value in with_z3.items()}
        for commit in ("eda2781d5944559bbb464af513b644c4ae49cc75", "9af63d8804930d104c17540abf4cc98473d795f7"):
            sbom.verify_notices(with_z3_files, with_z3, commit)
            without = {name: value for name, value in with_z3.items() if name != "licenses/z3.txt"}
            with self.assertRaisesRegex(ValueError, "z3.txt"):
                sbom.verify_notices({"package/" + name: ("", value) for name, value in without.items()}, without, commit)
        widl = {name: "1" * 64 for name in v0925}
        widl_files = {"package/" + name: ("", value) for name, value in widl.items()}
        for commit in ("16a27cece7c051963224f965005d507ca6c0ee58",
                       "963a26f51ec1d78db18cbc82636caeb41346d098",
                       "25c97ec75f2247d28001e69419f63878e257544f"):
            sbom.verify_notices(widl_files, widl, commit)
        with self.assertRaisesRegex(ValueError, "musl-math"):
            sbom.verify_notices(widl_files, widl, COMMIT)
        prior = {name: "1" * 64 for name in v099}
        prior_files = {"package/" + name: ("", value) for name, value in prior.items()}
        for commit in ("0169c6660cfe83ffcf3fe6498cb23b2af14e036f", "865c1d9d073e4f970393ffe07fcb55b0a459aa77"):
            sbom.verify_notices(prior_files, prior, commit)
        with self.assertRaises(ValueError):
            sbom.verify_notices(prior_files, prior, COMMIT)
        earlier = {name: "1" * 64 for name in v098}
        earlier_files = {"package/" + name: ("", value) for name, value in earlier.items()}
        sbom.verify_notices(earlier_files, earlier, "b6502c06e77b8b57e1ecad6e2298e7fd3e67622b")
        with self.assertRaises(ValueError):
            sbom.verify_notices(earlier_files, earlier, COMMIT)
        previous = {name: "1" * 64 for name in v094}
        previous_files = {"package/" + name: ("", value) for name, value in previous.items()}
        for commit in ("336014e0957d35dd894a98f74114dd3bbd4110e8", "52a6eb51a916a6ad5b0acb383cf8960721cdb126",
                       "f6a06e5115c82381c9648894b8fe6e6080097d91", "f190808654a617fdad279f5d70293608cab8d810"):
            with self.subTest(commit=commit):
                sbom.verify_notices(previous_files, previous, commit)
                missing = "licenses/manyan-linux-runtime.txt"
                with self.assertRaises(ValueError):
                    sbom.verify_notices({k: v for k, v in previous_files.items() if k != "package/" + missing},
                                        {k: v for k, v in previous.items() if k != missing}, commit)
        self.assertEqual(sbom.REQUIRED_NOTICES, required)
        historical = {name: "1" * 64 for name in v092}
        historical_files = {"package/" + name: ("", value) for name, value in historical.items()}
        for commit in ("84929a2c85ff53c0a929df207a1b663d2df4b32b", "6b74b718143cbd962862cf455359acd79185cf74"):
            with self.subTest(commit=commit):
                sbom.verify_notices(historical_files, historical, commit)
                missing = "licenses/emscripten-7.0.0-manyan-wasm.txt"
                with self.assertRaises(ValueError):
                    sbom.verify_notices({k: v for k, v in historical_files.items() if k != "package/" + missing},
                                        {k: v for k, v in historical.items() if k != missing}, commit)
        notices = {name: "1" * 64 for name in required}
        notices["licenses/new-release-only.txt"] = "2" * 64
        files = {**self.files, **{"package/" + name: ("", value) for name, value in notices.items()}}
        sbom.verify_notices(files, notices, COMMIT)
        for name in notices:
            path = "package/" + name
            for variant in (None, ("", "0" * 64)):
                with self.subTest(path=path, variant=variant), self.assertRaises(ValueError):
                    altered = dict(files)
                    if variant is None:
                        del altered[path]
                    else:
                        altered[path] = variant
                    sbom.verify_notices(altered, notices, COMMIT)
        for name in required:
            with self.subTest(missing_source=name), self.assertRaises(ValueError):
                sbom.verify_notices({k: v for k, v in files.items() if k != "package/" + name},
                                    {k: v for k, v in notices.items() if k != name}, COMMIT)
        with self.assertRaises(ValueError):
            sbom.verify_notices({**files, "package/licenses/extra.txt": ("", "a" * 64)}, notices, COMMIT)
        published = {name: "1" * 64 for name in v091}
        published_files = {"package/" + k: ("", v) for k, v in published.items()}
        sbom.verify_notices(published_files, published, sbom.V091_COMMIT)
        with self.assertRaises(ValueError):
            sbom.verify_notices(published_files, published, COMMIT)
        for name in v091:
            with self.subTest(v091_missing=name), self.assertRaises(ValueError):
                sbom.verify_notices({k: v for k, v in published_files.items() if k != "package/" + name},
                                    {k: v for k, v in published.items() if k != name}, sbom.V091_COMMIT)
        old = {name: "1" * 64 for name in legacy}
        legacy_files = {"package/" + k: ("", v) for k, v in old.items()}
        sbom.verify_notices(legacy_files, old, sbom.LEGACY_COMMIT)
        with self.assertRaises(ValueError):
            sbom.verify_notices(legacy_files, old, COMMIT)
        with self.assertRaises(ValueError):
            sbom.verify_notices({}, {}, sbom.LEGACY_COMMIT)

    def test_tar_member_validation(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "package.tgz"
            def write(extra=None):
                with tarfile.open(path, "w:gz") as tar:
                    data = json.dumps(self.pkg).encode()
                    header = tarfile.TarInfo("package/package.json")
                    header.size = len(data)
                    tar.addfile(header, io.BytesIO(data))
                    if extra is not None:
                        tar.addfile(extra)
            write()
            metadata, files = sbom.inspect_tarball(path)
            self.assertEqual(metadata, self.pkg)
            self.assertEqual(set(files), {"package/package.json"})
            for name in ("../escape", "package/../escape", "package/package.json"):
                with self.subTest(name=name):
                    write(tarfile.TarInfo(name))
                    with self.assertRaises(ValueError):
                        sbom.inspect_tarball(path)
            link = tarfile.TarInfo("package/link")
            link.type = tarfile.SYMTYPE
            link.linkname = "../../outside"
            write(link)
            with self.assertRaises(ValueError):
                sbom.inspect_tarball(path)


if __name__ == "__main__":
    unittest.main()
