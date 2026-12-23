import hashlib
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from manyan_header_audit import TARGET, check_reviewed_observation, dependency_paths, inventory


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


    def test_reviewed_observation_requires_per_unit_paths_hashes_and_notices(self):
        units = {
            "manyan.c": {"project": {"manyan.c": {"bytes": 1, "sha256": "a" * 64}},
                         "toolchain": {"header.h": {"bytes": 1, "sha256": "b" * 64}},
                         "noticeObservations": [{"paths": ["header.h"], "comment": "Copyright fixture"}]},
            "manyan-std.c": {"project": {"manyan-std.c": {"bytes": 1, "sha256": "c" * 64}},
                             "toolchain": {"other.h": {"bytes": 1, "sha256": "d" * 64}},
                             "noticeObservations": []},
        }
        digest = hashlib.sha256(json.dumps(units, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        with patch("manyan_header_audit.REVIEWED_TRANSLATION_UNITS", {"x64": digest}):
            self.assertEqual(check_reviewed_observation("x64", units), digest)
            with self.assertRaisesRegex(RuntimeError, "inventory changed"):
                check_reviewed_observation("arm64", units)
            for kind in ("header hash", "header key", "project hash", "notice", "unit assignment"):
                altered = copy.deepcopy(units)
                v = altered["manyan.c"]
                if kind == "header hash":
                    v["toolchain"]["header.h"]["sha256"] = "e" * 64
                elif kind == "header key":
                    v["toolchain"]["new.h"] = v["toolchain"].pop("header.h")
                elif kind == "project hash":
                    v["project"]["manyan.c"]["sha256"] = "f" * 64
                elif kind == "notice":
                    v["noticeObservations"][0]["comment"] += "."
                else:
                    v["toolchain"], altered["manyan-std.c"]["toolchain"] = altered["manyan-std.c"]["toolchain"], v["toolchain"]
                with self.subTest(kind=kind), self.assertRaisesRegex(RuntimeError, "inventory changed"):
                    check_reviewed_observation("x64", altered)


if __name__ == "__main__":
    unittest.main()
