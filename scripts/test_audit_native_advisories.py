import importlib.util
import pathlib
import unittest

path = pathlib.Path(__file__).with_name("audit-native-advisories.py")
spec = importlib.util.spec_from_file_location("audit_native_advisories", path)
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class Tests(unittest.TestCase):
    def test_actual_inputs_include_runtime_and_build_versions(self):
        entries = audit.identities(audit.ROOT)
        names = {(x["scope"], x["name"]) for x in entries}
        self.assertTrue({("runtime", "@soasme/manyan"), ("runtime", "Manyan upstream"),
                         ("runtime", "z3-solver"), ("runtime", "Z3 upstream"),
                         ("build-tool", "ziglang"), ("compiler-and-runtime", "Zig upstream"),
                         ("build-tool", "cmake"), ("build-tool", "ninja")} <= names)
        self.assertEqual({x["query"]["version"] for x in entries if x["name"] == "ziglang"},
                         {"0.15.2", "0.17.1"})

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
