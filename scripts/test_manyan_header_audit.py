import hashlib
from pathlib import Path
import tempfile
import unittest

from manyan_header_audit import TARGET, dependency_paths, inventory


class HeaderAuditTests(unittest.TestCase):
    def test_make_paths(self):
        text = TARGET + ": manyan.c \\\n /tool/space\\ path.h /tool/hash\\#name.h /tool/price$$.h\n"
        self.assertEqual(dependency_paths(text), ["manyan.c", "/tool/space path.h",
                                                  "/tool/hash#name.h", "/tool/price$.h"])
        for malformed in ("wrong: a", TARGET + ": ", TARGET + ": a\nother: b",
                          TARGET + ": \\", TARGET + ": ${VAR}", TARGET + ": a#b"):
            with self.subTest(malformed=malformed), self.assertRaises(RuntimeError):
                dependency_paths(malformed)

    def test_inventory_and_pinned_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            work = base / "project"
            work.mkdir()
            root = base / "toolchain"
            root.mkdir()
            (work / "manyan.c").write_bytes(b"source")
            (root / "header.h").write_bytes(b"/* Copyright Example. */\n")
            pins = {"manyan.c": hashlib.sha256(b"source").hexdigest()}
            rule = f"{TARGET}: manyan.c {root / 'header.h'}"
            observed = inventory(rule, work, root, pins, "manyan.c")
            self.assertEqual(set(observed["project"]), {"manyan.c"})
            self.assertEqual(observed["toolchain"]["header.h"]["sha256"],
                             hashlib.sha256(b"/* Copyright Example. */\n").hexdigest())
            self.assertIn("Copyright Example", observed["noticeObservations"][0]["comment"])
            foreign = base / "foreign.h"
            foreign.write_bytes(b"outside")
            (root / "link.h").symlink_to(foreign)
            (work / "unknown.h").write_bytes(b"unknown")
            for changed in (rule + f" {foreign}", rule + f" {root / 'link.h'}",
                            rule + " unknown.h", f"{TARGET}: {root / 'header.h'}",
                            f"{TARGET}: manyan.c"):
                with self.subTest(changed=changed), self.assertRaises(RuntimeError):
                    inventory(changed, work, root, pins, "manyan.c")
            (work / "manyan.c").write_bytes(b"mutated")
            with self.assertRaisesRegex(RuntimeError, "hash changed"):
                inventory(rule, work, root, pins, "manyan.c")


if __name__ == "__main__":
    unittest.main()
