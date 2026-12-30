import importlib.util
import pathlib
import json
import tempfile
from unittest.mock import patch
import unittest

path = pathlib.Path(__file__).with_name("audit-native-advisories.py")
spec = importlib.util.spec_from_file_location("audit_native_advisories", path)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class Tests(unittest.TestCase):
    def test_actual_inputs_include_runtime_and_build_versions(self):
        entries = audit.identities(audit.ROOT)
        expected = [
            ("runtime", "@soasme/manyan", {"package": {"ecosystem": "npm", "name": "@soasme/manyan"}, "version": "0.33.2"}),
            ("runtime", "Manyan upstream", {"commit": "0f482cce8e8aba5f0dd517e79735b25f690c8a8f"}),
            ("runtime", "manyan", {"package": {"ecosystem": "PyPI", "name": "manyan"}, "version": "0.38.2"}),
            ("runtime", "Manyan upstream", {"commit": "dfffbf1244656137db61029758a6ca32bcaa7fd1"}),
            ("wasm-toolchain", "Emscripten upstream", {"commit": "777e6e5db7b4990bcaeb1b9998ed642cc84e6629"}),
            ("runtime", "z3-solver", {"package": {"ecosystem": "PyPI", "name": "z3-solver"}, "version": "5.5.0.0"}),
            ("runtime", "Z3 upstream", {"commit": "a73b5d76aeb833b3e5a7cc4be0d5d4a300994b6c"}),
            ("build-tool", "ziglang", {"package": {"ecosystem": "PyPI", "name": "ziglang"}, "version": "0.17.1"}),
            ("build-tool", "ziglang", {"package": {"ecosystem": "PyPI", "name": "ziglang"}, "version": "0.15.2"}),
            ("compiler-and-runtime", "Zig upstream", {"commit": "be248cc1fdc3cc654f9ec8ba68514bcb93b204fe"}),
            ("compiler-and-runtime", "Zig upstream", {"commit": "e4cbd752c8c05f131051f8c873cff7823177d7d3"}),
            ("audit-tool", "pyelftools", {"package": {"ecosystem": "PyPI", "name": "pyelftools"}, "version": "0.32"}),
            ("build-tool", "cmake", {"package": {"ecosystem": "PyPI", "name": "cmake"}, "version": "4.5.1"}),
            ("build-tool", "ninja", {"package": {"ecosystem": "PyPI", "name": "ninja"}, "version": "1.13.2"}),
        ]
        self.assertCountEqual(entries, [{"scope": scope, "name": name, "query": query} for scope, name, query in expected])

    def test_wasm_pins_must_match_both_observations(self):
        workflow = (audit.ROOT / ".github/workflows/security-audit.yml").read_text()
        read = pathlib.Path.read_text
        sdk = "777e6e5db7b4990bcaeb1b9998ed642cc84e6629"
        manyan = "0f482cce8e8aba5f0dd517e79735b25f690c8a8f"
        expected = [item["query"] for item in audit.identities(audit.ROOT) if item["scope"] != "wasm-toolchain"]
        for script, pin in (("observe-manyan-wasm.py", manyan), ("observe-manyan-wasm.py", sdk),
                            ("verify-manyan-wasm-attribution.py", sdk)):
            def changed(path, script=script, pin=pin):
                text = read(path)
                return text.replace(pin, "a" * 40) if path.name == script else text
            with self.subTest(script=script, pin=pin), patch.object(pathlib.Path, "read_text", changed):
                seen = []
                report = audit.scan(audit.ROOT, lambda query: seen.append(query) or {})
                failure, = [item for item in report if "error" in item]
                self.assertIn(script, failure["error"])
                self.assertEqual(failure["scope"], "wasm-toolchain")
                self.assertEqual(failure["query"], {})
                self.assertNotIn("advisories", failure)
                self.assertEqual(seen, expected)
                self.assertEqual([item["query"] for item in report if item.get("advisories") == []], expected)
            self.assertEqual(workflow.count(f'      - "scripts/{script}"\n'), 2)

    def test_source_pin_requires_a_single_literal_assignment(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "input.py"
            original = 'VERSION = "5.5.0"\n'
            for code in ("", 'VERSION = read_version()', original * 2, original + 'VERSION: str = "other"',
                         original + 'if enabled: VERSION = "other"', original + "del VERSION",
                         original + "from version import VERSION", original + "import version as VERSION",
                         original + "from version import *", original + "def VERSION(): pass"):
                with self.subTest(code=code), self.assertRaisesRegex(ValueError, "input.py VERSION"):
                    path.write_text(code)
                    audit.check_pins(path, VERSION="5.5.0")

    def test_pattern_and_exception_bindings_can_replace_a_pin(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "input.py"
            original = 'SDK_REVISION = "expected"\n'
            path.write_text(original)
            audit.check_pins(path, SDK_REVISION="expected")
            for code in ("match value:\n    case SDK_REVISION: pass",
                         "match value:\n    case [*SDK_REVISION]: pass",
                         "match value:\n    case {**SDK_REVISION}: pass",
                         "try: pass\nexcept Exception as SDK_REVISION: pass"):
                with self.subTest(code=code), self.assertRaisesRegex(ValueError, "input.py SDK_REVISION"):
                    path.write_text(original + code)
                    audit.check_pins(path, SDK_REVISION="expected")

    def test_elf_reader_is_required_and_shared_by_both_linux_audits(self):
        name = "elf-audit-requirements.txt"
        parse = audit.pinned_requirements
        for replacement in ([], [("other", "0.32", {"0" * 64})]):
            def changed(path):
                return replacement if path.name == name else parse(path)
            with patch.object(audit, "pinned_requirements", changed), self.assertRaisesRegex(ValueError, name):
                audit.identities(audit.ROOT)
        for workflow in ("manyan-linux-runtime-audit.yml", "z3-linux-runtime.yml"):
            text = (audit.ROOT / ".github/workflows" / workflow).read_text()
            self.assertIn(f"      - scripts/{name}\n", text)
            self.assertIn(f"--only-binary=:all: --no-deps --require-hashes -r scripts/{name}\n", text)
            self.assertNotIn("pyelftools==", text)

    def test_requirement_syntax_rejects_malformed_or_unhashed_pins(self):
        valid = "--hash=sha256:" + "a" * 64
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "requirements.txt"
            path.write_text("ziglang==0.17.1 " + valid + "\n")
            self.assertEqual(list(audit.pinned_requirements(path)), [("ziglang", "0.17.1", {"a" * 64})])
            for bad in ("ziglang==0.17.1", "ziglang==0.17.1 bogus " + valid,
                        "ziglang==0.17.1x " + valid, "ziglang==0.17.1 --hash=sha256:a",
                        "ziglang==0.17.1 " + valid + " " + valid,
                        valid, "ziglang==0.17.1 " + chr(92),
                        "ziglang==0.17.1 " + chr(92) + "\n# interrupted\n" + valid):
                with self.subTest(bad=bad):
                    path.write_text(bad)
                    with self.assertRaises(ValueError):
                        list(audit.pinned_requirements(path))

    def test_missing_zig_source_or_canonical_wheel_stops_scan(self):
        parse = audit.pinned_requirements
        for version in ("0.15.2", "0.17.1"):
            for problem in ("source", "wheel"):
                def altered(path):
                    for name, pin, hashes in parse(path):
                        if name == "ziglang" and pin == version and problem == "wheel":
                            hashes = {"a" * 64}
                        yield name, pin, hashes
                with self.subTest(version=version, problem=problem), patch.dict(audit.SOURCE_COMMITS):
                    if problem == "source":
                        audit.SOURCE_COMMITS.pop(("zig", version), None)
                    with patch.object(audit, "pinned_requirements", altered), self.assertRaisesRegex(
                            ValueError, "reviewed Zig"):
                        audit.identities(audit.ROOT)

    def test_malformed_manyan_version_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "scripts").mkdir()
            (root / "scripts/manyan-source.json").write_text(json.dumps({
                "version": "not-a-version", "sourceCommit": "a" * 40}))
            with self.assertRaisesRegex(ValueError, "invalid version"):
                audit.identities(root)

    def test_unreviewed_windows_manyan_stops_the_scan(self):
        read = pathlib.Path.read_text
        for new, message in (('manyanWindowsVersion = "0.38.3"', "invalid commit"), ("manyanWindowsVersion = other", "one Windows")):
            def changed(path, new=new):
                text = read(path)
                return text.replace('manyanWindowsVersion = "0.38.2"', new) if path.name == "manyan-download.ts" else text
            with self.subTest(new=new), patch.object(pathlib.Path, "read_text", changed), \
                    self.assertRaisesRegex(ValueError, message):
                audit.identities(audit.ROOT)

    def test_cli_gate_and_report_on_all_outcomes(self):
        clean = [{"scope": "runtime", "name": "example", "query": {}, "advisories": []}]
        hit = [{**clean[0], "advisories": ["OSV-example"]}]
        failure = [{"scope": "runtime", "name": "example", "query": {}, "error": "service unavailable"}]
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "report.json"
            with patch("sys.argv", ["audit", "--out", str(path)]):
                for items, status in ((clean, 0), (hit, 1), (failure, 1)):
                    with self.subTest(status=status), patch.object(audit, "scan", return_value=items):
                        self.assertEqual(audit.main(), status)
                        self.assertEqual(json.loads(path.read_text())["queries"], items)
                with patch.object(audit, "scan", side_effect=ValueError("bad pin")):
                    self.assertEqual(audit.main(), 1)
                    self.assertEqual(json.loads(path.read_text())["queries"][0]["error"], "bad pin")

    def test_pagination_and_advisories(self):
        seen = []
        def get(query):
            seen.append(query)
            if "page_token" not in query:
                return {"vulns": [{"id": "A"}], "next_page_token": "next"}
            return {"vulns": [{"id": "B"}, {"id": "A"}]}
        self.assertEqual(audit.query_one({"commit": "a" * 40}, get), ["A", "B"])
        self.assertEqual(seen[1], {"commit": "a" * 40, "page_token": "next"})
        self.assertEqual(audit.query_one({}, lambda _: {}), [])

    def test_bad_response_and_repeated_page_fail_closed(self):
        for bad in (None, [], {"error": "bad"}, {"vulns": None}, {"vulns": [{}]},
                    {"vulns": [{"id": ""}]}, {"next_page_token": "repeat"}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                audit.query_one({}, lambda _: bad)

    def test_transport_error_is_not_reported_as_no_advisories(self):
        def unavailable(_):
            raise TimeoutError("service unavailable")
        report = audit.scan(audit.ROOT, unavailable)
        self.assertTrue(report)
        self.assertTrue(all("error" in x and "advisories" not in x for x in report))


if __name__ == "__main__":
    unittest.main()
