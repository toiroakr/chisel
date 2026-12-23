import copy
import hashlib
import io
import tarfile
import json
import pathlib
import tempfile
import unittest
import uuid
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

    def test_reviewed_production_inventory(self):
        pins = json.loads(pathlib.Path(audit.__file__).with_name("z3-link-audit-pins.json").read_text())
        self.assertEqual(pins["zigSourceCommit"], "e4cbd752c8c05f131051f8c873cff7823177d7d3")
        self.assertEqual(pins["observedRun"], 51413914248)
        self.assertEqual(len(pins["sources"]), 341)
        self.assertEqual(len(pins["runtimeSourceCandidates"]), 234)
        self.assertEqual(len(pins["zeroSizeCompilerRtTestPlaceholders"]), 66)
        self.assertEqual(len({p for a in pins["architectures"].values()
                              for p in a["mappedArchiveSources"].values()}), 107)
        for arch, count, headers, mapped in (("x64", 110, 1200, 106), ("arm64", 107, 1068, 103)):
            expected = pins["architectures"][arch]
            self.assertEqual((expected["selectedMemberCount"], expected["headerCount"],
                              len(expected["mappedArchiveSources"])), (count, headers, mapped))
            self.assertEqual(expected["mappedArchiveSources"]["libmingw32.lib/misc.obj"],
                             "libc/mingw/gdtoa/misc.c")
        self.assertIn("compiler_rt/stack_probe.zig", pins["runtimeSourceCandidates"])
        self.assertIn("libc/mingw/crt/crtexe.c", pins["runtimeSourceCandidates"])

    def test_source_and_observation_pins_fail_closed(self):
        with tempfile.TemporaryDirectory() as temp:
            root = pathlib.Path(temp)
            (root / "member.c").write_bytes(b"a")
            (root / "runtime.zig").write_bytes(b"bc")
            members = [{"archive": "libmingw32.lib", "member": "member.obj",
                        "kind": "object", "trigger": "symbol"}]
            headers = {"header.h": {"sha256": "1" * 64, "bytes": 2}}
            pins = {"architectures": {"x64": {
                "selectedMemberCount": 1, "selectedMembersSha256": audit.canonical_sha256(members),
                "headerCount": 1, "headersSha256": audit.canonical_sha256(headers),
                "mappedArchiveSources": {"libmingw32.lib/member.obj": "member.c"}}},
                "runtimeSourceCandidates": ["runtime.zig"],
                "zeroSizeCompilerRtTestPlaceholders": ["compiler_rt/example_test.zig"],
                "sources": {name: {"sha256": audit.digest(root / name), "bytes": (root / name).stat().st_size}
                            for name in ("member.c", "runtime.zig")}}
            manifests = root / "cache.tar.gz"

            def manifest(data, placeholder=b"0 1 1 hash 1 compiler_rt/example_test.zig\n"):
                data += placeholder
                with tarfile.open(manifests, "w:gz") as archive:
                    entry = tarfile.TarInfo("cache/h/input.txt")
                    entry.size = len(data)
                    archive.addfile(entry, io.BytesIO(data))

            manifest(b"1 1 1 hash 1 member.c\n2 1 1 hash 1 runtime.zig\n")
            def check(m=members, h=headers, p=pins):
                return audit.verify_observed_inputs("x64", m, h, root, manifests, p)
            self.assertEqual(set(check()), {"member.c", "runtime.zig"})
            fixture = b"1 1 1 hash 1 member.c\n2 1 1 hash 1 runtime.zig\n"
            manifest(fixture, b"7 1 1 hash 1 compiler_rt/example_test.zig\n")
            with self.assertRaisesRegex(RuntimeError, "runtime cache inventory"):
                check()
            manifest(fixture, b"0 1 1 hash 1 compiler_rt/example_test.zig\n"
                              b"1 1 1 hash 1 compiler_rt/unexpected.zig\n")
            with self.assertRaisesRegex(RuntimeError, "runtime cache inventory"):
                check()
            manifest(fixture)
            with self.assertRaisesRegex(RuntimeError, "Selected member"):
                check(m=[dict(members[0], trigger="different")])
            with self.assertRaisesRegex(RuntimeError, "header inventory"):
                check(h={"header.h": {"sha256": "2" * 64, "bytes": 2}})
            broken = copy.deepcopy(pins)
            broken["architectures"]["x64"]["mappedArchiveSources"].clear()
            with self.assertRaisesRegex(RuntimeError, "mapping differs"):
                check(p=broken)
            broken = copy.deepcopy(pins)
            del broken["sources"]["runtime.zig"]
            with self.assertRaisesRegex(RuntimeError, "source inventory"):
                check(p=broken)
            manifest(b"1 1 1 hash 1 member.c\n")
            with self.assertRaisesRegex(RuntimeError, "absent from cache"):
                check()
            manifest(b"1 1 1 hash 1 member.c\n3 1 1 hash 1 runtime.zig\n")
            with self.assertRaisesRegex(RuntimeError, "pinned bytes"):
                check()
            manifest(b"1 1 1 hash 1 member.c\n2 1 1 hash 1 runtime.zig\n")
            (root / "runtime.zig").write_bytes(b"bd")
            with self.assertRaisesRegex(RuntimeError, "pinned bytes"):
                check()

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

    def test_notice_comment_paths_and_unmatched_paths_are_pinned(self):
        headers = {"example.h": {}, "unknown.h": {}}
        notices = [{"comment": "/* Copyright X */", "paths": ["example.h"]}]
        pins = {"architectures": {"x64": {"headerNoticeCount": 1,
                  "headerNoticesSha256": audit.canonical_sha256(notices)}},
                "headersWithoutMatchedComments": ["unknown.h"]}
        audit.verify_header_notices("x64", headers, notices, pins)
        for changed in ([], [{"comment": "changed", "paths": ["example.h"]}],
                        [{"comment": "/* Copyright X */", "paths": ["unknown.h"]}]):
            with self.subTest(changed=changed), self.assertRaisesRegex(RuntimeError, "comment blocks"):
                audit.verify_header_notices("x64", headers, changed, pins)
        with self.assertRaisesRegex(RuntimeError, "without matched"):
            audit.verify_header_notices("x64", {**headers, "extra.h": {}}, notices, pins)
        with self.assertRaisesRegex(RuntimeError, "outside"):
            audit.verify_header_notices("x64", {"unknown.h": {}}, notices, pins)

    def test_msxml_pattern_scan_detects_full_guid_and_named_map_matches(self):
        value = "12345678-1234-abcd-ab00-123456789abc"
        guid = uuid.UUID(value)
        with patch.object(audit, "msxml_patterns", return_value=([value], ["WrapperName"])):
            negative = audit.msxml_observation(b"header", b"other bytes", b"map")
            self.assertEqual(negative["guidMatches"], [])
            self.assertEqual(negative["mapWrapperSubstringMatches"], [])
            for pattern in (guid.bytes, guid.bytes_le, str(guid).upper().encode()):
                observed = audit.msxml_observation(b"header", b"prefix" + pattern + b"suffix",
                                                   b"mangled_WrapperName_suffix")
                self.assertEqual(observed["guidMatches"], [value])
                self.assertEqual(observed["mapWrapperSubstringMatches"], ["WrapperName"])
        with self.assertRaisesRegex(RuntimeError, "header changed"):
            audit.msxml_patterns(b"wrong header")



if __name__ == "__main__":
    unittest.main()
