import hashlib
import json
import pathlib
import tempfile
import unittest
from unittest.mock import patch

import z3_link_audit as audit


def driver():
    objects = [f"src/lib/object-{n}.cpp.obj" for n in range(904)] + ["/cache/crt2.obj"]
    libs = sorted(audit.EXPECTED_LIBRARIES)
    return "lld-link -MACHINE:X64 -OUT:z3.exe -IMPLIB:libz3.dll.a " + " ".join(objects + libs)


class AuditTests(unittest.TestCase):
    def setUp(self):
        # Synthetic fixture uses different direct paths from production.
        paths = sorted(f"src/lib/object-{n}.cpp.obj" for n in range(904))
        fingerprint = hashlib.sha256(json.dumps(paths, separators=(",", ":")).encode()).hexdigest()
        self.addCleanup(patch.stopall)
        patch.object(audit, "EXPECTED_SOURCE_OBJECTS_SHA256", fingerprint).start()

    def test_replay_only_changes_outputs_and_diagnostics(self):
        args, objects, libs = audit.link_arguments(driver(), "x64", pathlib.Path("/tmp/link.map"))
        self.assertEqual(args[:5], ["/verbose", "/map:/tmp/link.map", "-MACHINE:X64",
                                    "-OUT:audit-relink.exe", "-IMPLIB:audit-relink.lib"])
        self.assertEqual(len(objects), 905)
        self.assertEqual(len(libs), 32)
        self.assertEqual(args[5:], objects + libs)

    def test_reject_changed_direct_objects_and_outputs(self):
        for changed in (driver() + " src/unexpected.cpp.obj",
                        driver().replace("src/lib/object-0.cpp.obj", "src/lib/object-1.cpp.obj"),
                        driver().replace("src/lib/object-0.cpp.obj", "src/lib/unexpected.cpp.obj"),
                        driver().replace("c++.lib", "other.lib"),
                        driver() + " -OUT:alternate.exe",
                        driver() + " @response",
                        driver().replace("-MACHINE:X64", "-MACHINE:ARM64"),
                        driver().replace("crt2.obj", "crt1.obj")):
            with self.subTest(changed=changed[-80:]), self.assertRaises(RuntimeError):
                audit.link_arguments(changed, "x64", pathlib.Path("map"))

    def test_archive_member_types_and_duplicates(self):
        trace = ("lld-link: Loaded libmingw32.lib(member.obj) for _symbol\n"
                 "lld-link: Loaded kernel32.lib(KERNEL32.dll) for __imp_Sleep\n")
        members = audit.archive_members(trace)
        self.assertEqual({r["kind"] for r in members}, {"object", "import"})
        for invalid in (trace + trace, trace + "lld-link: Loaded unexplained\n",
                        "lld-link: Loaded kernel32.lib(KERNEL32.dll) for __imp_Sleep\n"):
            with self.assertRaises(RuntimeError):
                audit.archive_members(invalid)

    def test_header_full_hash_notice_and_escape(self):
        with tempfile.TemporaryDirectory() as temp:
            root = pathlib.Path(temp) / "lib"
            root.mkdir()
            h = root / "header.h"
            h.write_text("/* Copyright example\n * Permission to copy\n */\n#define A 1\n")
            deps = pathlib.Path(temp) / "deps"
            deps.write_text(f"  {h}\n  {h}\n")
            hashes, notices = audit.header_inventory(deps, root)
            self.assertEqual(hashes["header.h"]["sha256"], audit.digest(h))
            self.assertEqual(notices[0]["paths"], ["header.h"])
            self.assertIn("Permission to copy", notices[0]["comment"])
            foreign = pathlib.Path(temp) / "foreign"
            foreign.write_text("secret")
            (root / "link.h").symlink_to(foreign)
            deps.write_text(f"  {root / 'link.h'}\n")
            with self.assertRaises(RuntimeError):
                audit.header_inventory(deps, root)


if __name__ == "__main__":
    unittest.main()
