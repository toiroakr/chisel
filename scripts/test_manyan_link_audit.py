import hashlib
import pathlib
import tempfile
import unittest
from unittest.mock import patch

import manyan_link_audit as audit


class LinkAuditTests(unittest.TestCase):
    def test_distinguishes_imports_and_static_members(self):
        trace = "\n".join([
            "lld-link: Loaded libmingw32.lib(misc.obj) for __Balloc_D2A",
            "lld-link: Loaded kernel32.lib(kernel32.dll) for __imp_GetLastError",
        ])
        self.assertEqual(audit.parse_static_members(trace), {"libmingw32.lib(misc.obj)": "__Balloc_D2A"})
        for invalid in ["lld-link: Loaded wrong", "lld-link: Loaded other.lib(member.bc) for name", "", trace + "\n" + trace]:
            with self.subTest(invalid=invalid), self.assertRaises(RuntimeError):
                audit.parse_static_members(invalid)

    def test_refuses_missing_extra_misidentified_and_changed_source(self):
        path = "libc/mingw/gdtoa/misc.c"
        blob = b"fixture source"
        name = "libmingw32.lib(misc.obj)"
        trace = f"lld-link: Loaded {name} for __Balloc_D2A"
        inventory = {"targets": {"x64": {name: {
            "trigger": "__Balloc_D2A", "source": path, "sha256": hashlib.sha256(blob).hexdigest(),
        }}}}
        with tempfile.TemporaryDirectory() as tmp, patch.object(audit, "INVENTORY", inventory):
            root = pathlib.Path(tmp)
            file = root / path
            file.parent.mkdir(parents=True)
            file.write_bytes(blob)
            self.assertEqual(audit.check_inventory(trace, "x64", root), {name: "__Balloc_D2A"})
            for wrong in [trace.replace("__Balloc_D2A", "_pthread_time_in_ms"),
                          trace + "\nlld-link: Loaded other.lib(extra.obj) for x", ""]:
                with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                    audit.check_inventory(wrong, "x64", root)
            file.write_bytes(b"different")
            with self.assertRaisesRegex(RuntimeError, "Audited source changed"):
                audit.check_inventory(trace, "x64", root)

    def test_full_notice_blocks_are_reproducible_and_deduplicated(self):
        content = b"/* Copyright Example. Permission to copy. */\nint value;\n"
        digest = hashlib.sha256(content).hexdigest()
        inventory = {"targets": {"x64": {
            "one": {"source": "a.c", "sha256": digest},
            "two": {"source": "b.c", "sha256": digest},
        }}}
        with tempfile.TemporaryDirectory() as tmp, patch.object(audit, "INVENTORY", inventory):
            root = pathlib.Path(tmp)
            for path in ["a.c", "b.c"]:
                (root / path).write_bytes(content)
            notice = audit.selected_source_notices(root)
            self.assertIn("lib/a.c\nlib/b.c", notice)
            self.assertEqual(notice.count("/* Copyright Example. Permission to copy. */"), 1)
            self.assertNotIn("int value;", notice)
            (root / "b.c").write_bytes(b"changed")
            with self.assertRaisesRegex(RuntimeError, "Audited source changed"):
                audit.selected_source_notices(root)

    def test_replay_preserves_original_args_except_output_and_audit_flags(self):
        driver = 'lld-link -BREPRO -OUT:manyan.exe "cache path/manyan.obj" cache/manyan-std.obj cache/crt2.obj libmingw32.lib'
        self.assertEqual(audit.relink_arguments(driver, "manyan.exe", "relink.exe", "/tmp/map"), [
            "/verbose", "/map:/tmp/map", "-BREPRO", "-OUT:relink.exe", "cache path/manyan.obj",
            "cache/manyan-std.obj", "cache/crt2.obj", "libmingw32.lib",
        ])
        for wrong in [driver + "\n" + driver, driver.replace("manyan.exe", "wrong.exe"),
                      driver + " -OUT:other.exe", driver + " cache/extra.obj", driver + " cache/crt2.obj"]:
            with self.subTest(wrong=wrong), self.assertRaises(RuntimeError):
                audit.relink_arguments(wrong, "manyan.exe", "relink.exe", "/tmp/map")


if __name__ == "__main__":
    unittest.main()
