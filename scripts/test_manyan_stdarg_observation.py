import importlib.util
import pathlib
import struct
import unittest

spec = importlib.util.spec_from_file_location("experiment", pathlib.Path(__file__).with_name("observe-manyan-stdarg.py"))
experiment = importlib.util.module_from_spec(spec)
spec.loader.exec_module(experiment)


class StdargEvidenceTests(unittest.TestCase):
    def test_pinned_binary_manifest_format(self):
        def entry(size, path, flags):
            return struct.pack("<QQq16sB", size, 1, 2, bytes(range(16)), flags) + path.encode() + b"\0"
        data = entry(4456, "libc/include/any-windows-any/stdarg.h", 4) + entry(2497, "include/stdarg.h", 4) + b"\0"
        observed = experiment.parse_manifest(data)
        self.assertEqual(observed, [
            ("libc/include/any-windows-any/stdarg.h", 4456, bytes(range(16)).hex(), 4),
            ("include/stdarg.h", 2497, bytes(range(16)).hex(), 4)])
        self.assertEqual(experiment.parse_manifest(b""), [])
        for broken in (data[:-1], data[:-2], data[:30]):
            with self.assertRaises(ValueError):
                experiment.parse_manifest(broken)

    def test_exact_selected_size_and_consistent_manifest_digest(self):
        def records(size, digest):
            return [{"size": size, "digest": digest, "cache": "global", "manifest": str(i)} for i in range(189)]
        original = records(4456, "3604edf3dd94a926ded41727b6ace962")
        replacement = records(2497, "330f52a3f70034ed545aaa01393382c8")
        experiment.check_observation(original, 4456)
        experiment.check_observation(replacement, 2497)
        for entries in ([], original, replacement[:188], replacement[:188] + replacement[:1],
                        replacement[:188] + original[:1], replacement[:188] + [{**replacement[-1], "digest": "x"}]):
            with self.assertRaises(RuntimeError):
                experiment.check_observation(entries, 2497)

    def test_only_one_expected_library_mutation(self):
        original = {"libc/include/any-windows-any/stdarg.h": experiment.ORIGINAL[1], "other": "x"}
        changed = {**original, "libc/include/any-windows-any/stdarg.h": experiment.sha(b"replacement")}
        experiment.assert_inventory(original, changed, b"replacement")
        for mutant in (original, {**changed, "other": "y"}, {**changed, "extra": "x"}):
            with self.assertRaises(RuntimeError):
                experiment.assert_inventory(original, mutant, b"replacement")


if __name__ == "__main__":
    unittest.main()
