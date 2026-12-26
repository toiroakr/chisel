"""Exercise publication/recovery gates without contacting GitHub or publishing."""
import hashlib
import json
import importlib.util
import pathlib
import re
import shutil
import struct
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location("publisher", pathlib.Path(__file__).with_name("publish-z3-windows.py"))
publisher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publisher)
notice_spec = importlib.util.spec_from_file_location("notices", pathlib.Path(__file__).with_name("verify-z3-windows-notices.py"))
notices = importlib.util.module_from_spec(notice_spec)
notice_spec.loader.exec_module(notices)


guid_spec = importlib.util.spec_from_file_location("guid", pathlib.Path(__file__).with_name("verify-z3-windows-guid-exclusion.py"))
guid = importlib.util.module_from_spec(guid_spec)
guid_spec.loader.exec_module(guid)


class GuidExclusionTests(unittest.TestCase):
    def test_zero_raw_size_requires_empty_section_definition(self):
        # Two sections: one 16-byte GUID and an empty BSS.
        header_size = 20 + 2 * 40
        symptr = header_size + 16
        header = struct.pack("<HHIIIHH", 0x8664, 2, 0, symptr, 4, 0, 0)
        def section(name, size, ptr, flags):
            return struct.pack("<8sIIIIIIHHI", name, 0, 0, size, ptr, 0, 0, 0, 0, flags)
        def symbol(name, number, length):
            return (struct.pack("<8sIhHBB", name, 0, number, 0, 3, 1)
                    + struct.pack("<I", length) + bytes(14))
        value = bytes(range(1, 17))
        def obj(bss_length):
            return (header + section(b".rdata$g", 16, header_size, 0x40)
                    + section(b".bss", 0, 0, 0x80) + value
                    + symbol(b".rdata$g", 1, 16) + symbol(b".bss", 2, bss_length)
                    + struct.pack("<I", 4))
        self.assertEqual(guid.coff_constants(obj(0), 0x8664), {value})
        with self.assertRaisesRegex(RuntimeError, "uninitialized"):
            guid.coff_constants(obj(8), 0x8664)

    def test_only_manyan_accepts_the_reviewed_discardable_codeview_record(self):
        def obj(flags=0x42300040, name=b".debug$S", relocations=0, constant_flags=0x40301040):
            def section(label, size, ptr, attributes, count=0):
                return struct.pack("<8sIIIIIIHHI", label, 0, 0, size, ptr, 0, 0, count, 0, attributes)

            def symbol(label, number, length):
                return struct.pack("<8sIhHBBI14x", label, 0, number, 0, 3, 1, length)

            return (struct.pack("<HHIIIHH", 0x8664, 2, 0, 188, 4, 0, 0)
                    + section(b".rdata$g", 16, 100, constant_flags)
                    + section(name, 72, 116, flags, relocations) + value + debug
                    + symbol(b".rdata$g", 1, 16) + symbol(name, 2, 72) + struct.pack("<I", 4))

        value = bytes(range(16))
        debug = bytes(range(72))
        pin = hashlib.sha256(debug).hexdigest()
        self.assertEqual(guid.coff_constants(obj(), 0x8664, manyan_debug=pin), {value})
        with self.assertRaises(RuntimeError):
            guid.coff_constants(obj(), 0x8664)
        with self.assertRaises(RuntimeError):
            guid.coff_constants(obj(), 0x8664, manyan_debug="0"*64)
        for change in ({"flags": 0x40300040}, {"flags": 0x62300040}, {"relocations": 1},
                       {"constant_flags": 0x60301040}, {"name": b".debug$T"}):
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                guid.coff_constants(obj(**change), 0x8664, manyan_debug=pin)

    def test_no_match(self):
        guid.verify_excluded(b"\0" * 128, {bytes(range(1, 17)), bytes(range(1, 21))})

    def test_property_format_id_is_checked_without_its_numeric_id(self):
        fmtid = bytes(range(1, 17))
        keys = {fmtid + struct.pack("<I", n) for n in (2, 3)}
        for tail in (b"", struct.pack("<I", 99)):
            with self.subTest(tail=tail), self.assertRaisesRegex(RuntimeError, "offset 3"):
                guid.verify_excluded(b"abc" + fmtid + tail, keys)

    def test_null_format_id_does_not_hide_the_complete_property_key(self):
        key = bytes(16) + struct.pack("<I", 3)
        guid.verify_excluded(bytes(48), {key})
        with self.assertRaisesRegex(RuntimeError, "offset 1"):
            guid.verify_excluded(b"X" + key, {key})

    def test_format_ids_are_distinct_sorted_and_bound_to_the_reviewed_set(self):
        a, b = b"a" * 16, b"b" * 16
        keys = {a, b + b"1234", a + b"5678", a + b"4321"}
        with mock.patch.object(guid, "FORMAT_IDS_SHA256", hashlib.sha256(a + b).hexdigest()):
            self.assertEqual(guid.verify_reviewed_exclusions(b"", keys), 2)
            with self.assertRaisesRegex(RuntimeError, "format IDs"):
                guid.verify_reviewed_exclusions(b"", keys - {b + b"1234"})
            with self.assertRaisesRegex(RuntimeError, "offset 0"):
                guid.verify_reviewed_exclusions(b, keys)

    def test_guid_inventory_covers_both_the_original_units_and_the_msxml_changes(self):
        self.assertEqual(set(guid.Z3_GUID_SOURCES), {
            "amstrmid.c", "uuid.c", "strmiids.c", "dxguid.c", "wia-uuid.c", "wmcodecdspuuid.c",
            "dxva-uuid.c", "dmoguids.c", "msxml2.c", "msxml6.c", "wbemuuid.c", "ksuser.c",
        })

    def test_z3_libsrc_inventory_preserves_each_units_values(self):
        self.assertEqual(len(guid.Z3_LIBSRC_EXTRA), 52)
        self.assertFalse(guid.Z3_LIBSRC_EXTRA & guid.Z3_GUID_SOURCES.keys())
        self.assertIn("sensorsapi.c", guid.Z3_LIBSRC_EXTRA)
        self.assertIn("msxml-uuid.c", guid.Z3_LIBSRC_EXTRA)
        first, second = {b"a" * 16}, {b"b" * 16}
        units = {"x.c": first, "y.c": second}
        pin = guid.libsrc_digest(units)
        with mock.patch.object(guid, "Z3_LIBSRC_SHA256", pin):
            self.assertEqual(guid.extra_constants(units), first | second)
            for change in ({"x.c": second, "y.c": first}, {"x.c": first | second},
                           {**units, "z.c": first}, {"y.c": second, "z.c": first}):
                with self.subTest(change=change), self.assertRaisesRegex(RuntimeError, "libsrc"):
                    guid.extra_constants(change)

    def test_extended_z3_scan_checks_format_ids_and_full_keys(self):
        fmtid = bytes(range(1, 17))
        values = {fmtid + b"1234", bytes(16) + b"abcd"}
        pin = hashlib.sha256(fmtid).hexdigest()
        with mock.patch.object(guid, "Z3_FORMAT_IDS_SHA256", pin):
            self.assertEqual(guid.verify_z3_exclusions(b"", values), 1)
            for match in (fmtid + b"xxxx", bytes(16) + b"abcd"):
                with self.assertRaisesRegex(RuntimeError, "offset 3"):
                    guid.verify_z3_exclusions(b"abc" + match, values)
            with self.assertRaisesRegex(RuntimeError, "format IDs"):
                guid.verify_z3_exclusions(b"", {b"x" * 20})

    def test_z3_rejects_changed_inputs_with_the_same_count_and_format_ids(self):
        guids = {n.to_bytes(16, "little") for n in range(1, 6548)}
        fmtid = b"f" * 16
        key = fmtid + b"1234"
        units = {"uuid.c": guids, "dxguid.c": {key}}
        pins = {
            "uuid.c": hashlib.sha256(b"".join(b"\x10" + g for g in sorted(guids))).hexdigest(),
            "dxguid.c": hashlib.sha256(b"\x14" + key).hexdigest(),
        }
        with mock.patch.object(guid, "Z3_GUID_SOURCES", pins):
            self.assertEqual(guid.z3_constants(units), guids | {key})
            with self.assertRaisesRegex(RuntimeError, "dxguid.c"):
                guid.z3_constants({**units, "dxguid.c": {fmtid + b"5678"}})
            with self.assertRaisesRegex(RuntimeError, "uuid.c"):
                guid.z3_constants({"uuid.c": {key}, "dxguid.c": guids})
            with self.assertRaisesRegex(RuntimeError, "GUID sources"):
                guid.z3_constants({"uuid.c": guids | {key}})

    def test_unaligned_match_fails(self):
        for constant in (bytes(range(1, 17)), bytes(range(1, 21))):
            with self.subTest(size=len(constant)), self.assertRaisesRegex(RuntimeError, "offset 3"):
                guid.verify_excluded(b"abc" + constant + b"def", {constant})


class PublicationWorkflowTests(unittest.TestCase):
    def test_pending_candidate_runs_keep_their_place_in_the_tag_queue(self):
        workflow = pathlib.Path(__file__).parents[1] / ".github/workflows/publish-z3-windows.yml"
        policy = workflow.read_text().split("\nconcurrency:\n", 1)[1].split("\n\n", 1)[0]
        self.assertEqual(policy.splitlines(), ["  group: publish-z3-v5.5.0-zig.1", "  queue: max"])

    def test_main_push_refreshes_candidate_when_a_shipped_notice_changes(self):
        root = pathlib.Path(__file__).parents[1]
        workflow = (root / ".github/workflows/publish-z3-windows.yml").read_text()
        push = workflow.split("\n  push:\n", 1)[1].split("\n\n", 1)[0]
        self.assertIn("    branches: [main]\n    paths:\n", push)
        actual = set(re.findall(r"^      - (licenses/[^\s]+)$", push, re.MULTILINE))
        expected = {"licenses/" + name for name in publisher.ASSETS if name.endswith(".txt")}
        self.assertEqual(actual, expected | {"licenses/README.md"})
        self.assertIn("      - src/z3-notices.json\n", push + "\n")

    def test_main_push_refreshes_candidate_for_build_and_verification_inputs(self):
        root = pathlib.Path(__file__).parents[1]
        workflow = (root / ".github/workflows/publish-z3-windows.yml").read_text()
        push = workflow.split("\n  push:\n", 1)[1].split("\n\n", 1)[0]
        paths = set(re.findall(r"^      - (\S+)", push, re.MULTILINE))
        jobs = workflow.split("\njobs:\n", 1)[1]
        direct = set(re.findall(r"\b(?:scripts|test)/[\w./-]+", jobs))
        direct.update(re.findall(r'node-version-file: "([^"]+)"', jobs))
        expected = (direct - {"scripts/spdx/check.sh"}) | {
            "examples/open-machine.spec.ts",
            "src/cli.ts",
            "src/index.ts",
            "src/isolated.ts",
            "src/native-notices.ts",
            "src/smt-machine.ts",
            "src/tla.ts",
            "src/verification.ts",
            "src/world.ts",
            "src/z3-assets.json",
            "src/z3-download.ts",
            "scripts/spdx/**",
            "scripts/windows_spdx.py",
            "scripts/z3-link-audit-pins.json",
            "docs/audit/windows-z3-observed-header-comments.json",
        }
        self.assertTrue(expected <= paths, sorted(expected - paths))

    def test_candidate_has_no_release_writer(self):
        path = pathlib.Path(__file__).parents[1] / ".github/workflows/publish-z3-windows.yml"
        workflow = path.read_text()
        for forbidden in ("contents: write", "create-github-app-token", "secrets.", "permission-contents"):
            with self.subTest(forbidden=forbidden):
                self.assertNotIn(forbidden, workflow)
        self.assertIn("needs: [compare, native]", workflow)
        self.assertIn("python scripts/publish-z3-windows.py check-candidate", workflow)
        for phase in ("publish", "preflight"):
            with self.subTest(phase=phase), mock.patch("sys.argv", ["publisher", phase]), \
                    mock.patch("sys.stderr"), self.assertRaises(SystemExit) as error:
                publisher.main()
            self.assertEqual(error.exception.code, 2)

    def test_candidate_requires_the_serialized_main_workflow(self):
        env = {"GITHUB_REPOSITORY": "owner/repo", "GITHUB_ACTIONS": "true",
               "GITHUB_WORKFLOW_REF": "owner/repo/.github/workflows/publish-z3-windows.yml@refs/heads/main",
               "GITHUB_REF": "refs/heads/main", "Z3_RELEASE_TAG": "z3-v5.5.0-zig.1"}
        publisher.require_candidate_workflow(env)
        for key in env:
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                publisher.require_candidate_workflow({**env, key: ""})
        wrong_values = {
            "GITHUB_REPOSITORY": "other/repo",
            "GITHUB_ACTIONS": "false",
            "GITHUB_WORKFLOW_REF": "owner/repo/.github/workflows/other.yml@refs/heads/main",
            "GITHUB_REF": "refs/heads/other",
            "Z3_RELEASE_TAG": "z3-v5.5.0-zig.2",
        }
        for key, value in wrong_values.items():
            with self.subTest(key=key, value=value), self.assertRaises(RuntimeError):
                publisher.require_candidate_workflow({**env, key: value})


class PublishTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = pathlib.Path(self.tmp.name)
        self.candidate = self.directory / "candidate"
        self.candidate.mkdir()
        self.commit = "a" * 40
        self.tag = "test-tag"
        self.subject = publisher.Publisher("owner/repo", self.tag, self.commit, self.candidate)
        for name in publisher.ASSETS - {"SHA256SUMS"}:
            (self.candidate / name).write_text(name)
        (self.candidate / "SHA256SUMS").write_text("\n".join(
            f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.name}"
            for path in sorted(self.candidate.iterdir())) + "\n")
        self.remote = {}
        self.state = "absent"
        self.target = self.commit
        self.ref = []
        self.tag_objects = {}
        self.starters = {}
        self.immutable_setting = True
        self.release_immutable = True
        self.calls = []
        self.addCleanup(mock.patch.stopall)
        mock.patch.object(self.subject, "api", side_effect=self.api).start()
        mock.patch.object(self.subject, "release", side_effect=self.release).start()
        mock.patch.object(self.subject, "provenance", side_effect=lambda path: self.calls.append(("provenance", path.name))).start()

    def api(self, path, *args):
        if path == "immutable-releases":
            return {"enabled": self.immutable_setting}
        if path.startswith("git/matching-refs/"):
            return self.ref
        if path.startswith("git/tags/"):
            return {"object": self.tag_objects[path.rsplit("/", 1)[1]]}
        if path.startswith("releases?"):
            release = {"tag_name": self.tag, "draft": self.state == "draft", "target_commitish": self.target,
                       "id": 42, "immutable": self.release_immutable, "assets": [{"name": name, "state": "uploaded"} for name in self.remote] + list(self.starters.values())}
            return [[release]] if self.state != "absent" else [[]]
        self.fail(path)

    def release(self, command, tag, *args):
        self.assertEqual(tag, self.tag)
        self.calls.append((command, *args))
        if command == "create":
            self.assertEqual(self.state, "absent")
            self.assertEqual(args[args.index("--target") + 1], self.commit)
            self.assertIn("--draft", args)
            self.target = args[args.index("--target") + 1]
            self.state = "draft"
        elif command == "upload":
            self.assertEqual(self.state, "draft")
            for name in args:
                path = pathlib.Path(name)
                self.assertNotIn(path.name, self.remote)
                self.remote[path.name] = path.read_bytes()
        elif command == "download":
            name = args[args.index("--pattern") + 1]
            path = pathlib.Path(args[args.index("--dir") + 1]) / name
            path.write_bytes(self.remote[name])
        elif command == "edit":
            self.assertEqual(self.state, "draft")
            self.state = "published"
            self.ref = [{"ref": f"refs/tags/{self.tag}", "object": {"type": "commit", "sha": self.commit}}]
        elif command not in ("verify", "verify-asset"):
            self.fail(command)

    def actions(self):
        return [call[0] for call in self.calls]

    def test_create_and_read_only_recovery(self):
        self.subject.publish()
        self.assertEqual(self.state, "published")
        self.assertEqual(set(self.remote), publisher.ASSETS)
        self.assertLess(self.actions().index("provenance"), self.actions().index("create"))
        self.assertLess(self.actions().index("download"), self.actions().index("edit"))
        edit = self.actions().index("edit")
        last_download = max(i for i, action in enumerate(self.actions()[:edit]) if action == "download")
        proven = [call[1] for call in self.calls[last_download + 1:edit] if call[0] == "provenance"]
        self.assertCountEqual(proven, publisher.ASSETS)
        self.calls.clear()
        self.subject.verify()
        self.assertEqual(self.actions().count("verify-asset"), len(publisher.ASSETS))
        self.assertEqual(self.actions().count("provenance"), len(publisher.ASSETS))
        self.assertFalse(set(self.actions()) & {"create", "edit", "upload"})
        with self.assertRaisesRegex(RuntimeError, "Already published"):
            self.subject.publish()

    def test_read_only_inspection_does_not_require_administration(self):
        with mock.patch.object(self.subject, "require_immutable_setting", side_effect=PermissionError("admin unavailable")) as settings:
            self.assertEqual(self.subject.preflight(read_only=True), "absent")
            self.state = "draft"
            self.assertEqual(self.subject.preflight(read_only=True), "draft")
            settings.assert_not_called()
            with self.assertRaises(PermissionError):
                self.subject.preflight()
            self.state = "published"
            self.ref = [{"ref": f"refs/tags/{self.tag}", "object": {"type": "commit", "sha": self.commit}}]
            self.assertEqual(self.subject.preflight(read_only=True), "published")
            self.assertEqual(self.subject.preflight(), "published")
            self.assertEqual(settings.call_count, 1)

    def test_resume_matching_draft_without_replacing_assets(self):
        self.state = "draft"
        name = "z3.txt"
        self.remote[name] = (self.candidate / name).read_bytes()
        self.subject.publish()
        self.assertNotIn("create", self.actions())
        upload = next(call for call in self.calls if call[0] == "upload")
        self.assertNotIn(str(self.candidate / name), upload)
        self.assertEqual(self.state, "published")

    def test_mismatched_or_extra_draft_assets_are_rejected(self):
        self.state = "draft"
        for name, content in (("z3.txt", b"changed"), ("unrecognized", b"bad")):
            self.remote = {name: content}
            with self.assertRaises(RuntimeError):
                self.subject.publish()
            self.assertFalse(set(self.actions()) & {"upload", "edit"})

    def test_candidate_rejects_malformed_inspection_instead_of_reporting_absent(self):
        for refs, pages in (({}, [[]]), ([{}], [[]]), ([{"ref": None}], [[]]),
                            ([{"ref": ""}], [[]]), ([], {}), ([], []), ([], [{}]),
                            ([], [[{}]]), ([], [[{"tag_name": ""}]]), ([], [[{"tag_name": 1}]]),
                            ([], [[{"tag_name": self.tag, "draft": 0}]])):
            with self.subTest(refs=refs, pages=pages), \
                    mock.patch.object(self.subject, "api", side_effect=[refs, pages]), \
                    self.assertRaisesRegex(RuntimeError, "Invalid GitHub"):
                self.subject.check_candidate("absent", "push")

    def test_only_push_can_finish_with_candidate_evidence_alone(self):
        self.assertIn("Publication remains blocked", self.subject.check_candidate("absent", "push"))
        for event in ("workflow_dispatch", "pull_request", ""):
            with self.subTest(event=event), self.assertRaisesRegex(RuntimeError, "#543"):
                self.subject.check_candidate("absent", event)
        self.assertEqual(self.calls, [])

    def test_candidate_rejects_unexpected_release_state(self):
        for initial in ("published", "", "draft"):
            with self.subTest(initial=initial), self.assertRaisesRegex(RuntimeError, "state changed"):
                self.subject.check_candidate(initial, "push")
        self.state = "draft"
        with self.assertRaisesRegex(RuntimeError, "draft"):
            self.subject.check_candidate("absent", "push")
        self.state = "absent"
        self.ref = [{"ref": f"refs/tags/{self.tag}", "object": {"type": "commit", "sha": self.commit}}]
        with self.assertRaisesRegex(RuntimeError, "without a visible release"):
            self.subject.candidate_state()
        self.state = "published"
        with self.assertRaisesRegex(RuntimeError, "state changed"):
            self.subject.check_candidate("absent", "push")
        self.assertEqual(self.calls, [])

    def test_existing_release_always_requires_full_verification(self):
        self.state = "published"
        self.ref = [{"ref": f"refs/tags/{self.tag}", "object": {"type": "commit", "sha": self.commit}}]
        for event in ("push", "workflow_dispatch"):
            with self.subTest(event=event), mock.patch.object(self.subject, "verify") as verify:
                self.subject.check_candidate("published", event)
                verify.assert_called_once_with()
            with mock.patch.object(self.subject, "verify", side_effect=RuntimeError("bad release")):
                with self.assertRaisesRegex(RuntimeError, "bad release"):
                    self.subject.check_candidate("published", event)

    def test_annotated_tag_is_peeled(self):
        self.ref = [{"ref": f"refs/tags/{self.tag}", "object": {"type": "tag", "sha": "b" * 40}}]
        self.tag_objects = {"b" * 40: {"type": "tag", "sha": "c" * 40},
                            "c" * 40: {"type": "commit", "sha": self.commit}}
        self.assertEqual(self.subject.inspect()[0], "absent")
        for obj in ({"type": "commit", "sha": "d" * 40}, {"type": "tree", "sha": "d" * 40},
                    {"type": "tag", "sha": "b" * 40}):
            self.tag_objects["c" * 40] = obj
            with self.assertRaises(RuntimeError):
                self.subject.inspect()

    def test_starter_requires_manual_recovery_without_deletion(self):
        self.state = "draft"
        for size in (0, 1):
            self.starters["z3.txt"] = {"name": "z3.txt", "state": "starter", "size": size, "id": 123}
            with self.assertRaisesRegex(RuntimeError, "Incomplete release asset"):
                self.subject.publish()
            self.assertFalse(set(self.actions()) & {"upload", "edit", "delete-starter"})

    def test_wrong_tag_or_draft_commit_is_rejected(self):
        self.ref = [{"ref": f"refs/tags/{self.tag}", "object": {"type": "commit", "sha": "b" * 40}}]
        with self.assertRaisesRegex(RuntimeError, "tag does not identify"):
            self.subject.publish()
        self.ref = []
        self.state, self.target = "draft", "b" * 40
        with self.assertRaisesRegex(RuntimeError, "different commit"):
            self.subject.publish()
        self.assertFalse(set(self.actions()) & {"create", "upload", "edit"})

    def test_disabled_immutability_or_failed_provenance_prevents_publication(self):
        self.immutable_setting = False
        with self.assertRaisesRegex(RuntimeError, "Immutable releases"):
            self.subject.publish()
        self.immutable_setting = True
        self.subject.provenance.side_effect = RuntimeError("unverified provenance")
        with self.assertRaisesRegex(RuntimeError, "unverified provenance"):
            self.subject.publish()
        self.assertNotIn("create", self.actions())

    def test_snapshot_ignores_download_count_but_detects_asset_changes(self):
        release = {"id": 1, "tag_name": "tag", "draft": True, "assets": [
            {"id": 2, "name": "file", "state": "uploaded", "size": 10, "digest": "sha256:old",
             "created_at": "2026-01-01T00:00:00Z", "updated_at": "2026-01-01T00:00:00Z", "download_count": 0}
        ]}
        before = self.subject.release_snapshot(release)
        asset = release["assets"][0]
        asset["download_count"] = 1
        self.assertEqual(before, self.subject.release_snapshot(release))
        for field, changed in (("digest", "sha256:new"), ("created_at", "2026-01-02T00:00:00Z"),
                               ("updated_at", "2026-01-02T00:00:00Z")):
            with self.subTest(field=field):
                original = asset[field]
                asset[field] = changed
                self.assertNotEqual(before, self.subject.release_snapshot(release))
                asset[field] = original
                self.assertEqual(before, self.subject.release_snapshot(release))

    def test_checksum_requires_all_assets_and_exact_bytes(self):
        (self.candidate / "z3.txt").write_text("tampered")
        with self.assertRaisesRegex(RuntimeError, "SHA256SUMS"):
            self.subject.publish()
        self.assertNotIn("create", self.actions())

    def test_published_nonimmutable_release_is_not_accepted(self):
        self.state = "published"
        self.ref = [{"ref": f"refs/tags/{self.tag}", "object": {"type": "commit", "sha": self.commit}}]
        self.assertTrue(self.immutable_setting)
        self.release_immutable = False
        with self.assertRaisesRegex(RuntimeError, "published immutable"):
            self.subject.verify()
        self.assertFalse(set(self.actions()) & {"create", "upload", "edit"})


class NoticeTests(unittest.TestCase):
    def test_z3_runtime_includes_the_reviewed_mingw_source_groups(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        data = (root / "licenses/zig-windows-runtime.txt").read_bytes()
        prefix, marker, rest = data.partition(b"\nSelected MinGW-w64 sources from the Windows Z3 link audit")
        self.assertEqual(hashlib.sha256(prefix).hexdigest(),
                         "cc34bba87e87929072307677a25eb5687fcdb4a407f109ea06f64c7e4248a948")
        supplement, _ = (marker + rest).split(b"\nLLVM compiler-rt release_80 terms referenced")
        self.assertEqual(supplement.count(b"Source files:\n"), 8)
        self.assertEqual(len(set(re.findall(rb"^ - lib/libc/mingw/.*", supplement, re.M))), 43)
        self.assertEqual(hashlib.sha256(supplement).hexdigest(),
                         "a226be3d551e9b813754a804a759c22219f2e72c9af450d9f144a7f6e790f76a")


    def test_supplement_preserves_exact_attribution_blocks_for_both_architectures(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        index = json.loads((root / "docs/audit/windows-z3-observed-header-comments.json").read_bytes())
        supplement = (root / "licenses/zig-0.15.2-z3-header-notices.txt").read_bytes()
        for header, marker in [
            ("driverspecs.h", "ReactOS DDK"), ("sdkddkver.h", "ReactOS PSDK/DDK"),
            ("corecrt_stdio_config.h", "Wine project"), ("stdint.h", "Danny Smith"),
            ("pthread_compat.h", "Lockless Inc."),
        ]:
            with self.subTest(header=header):
                path = "libc/include/any-windows-any/" + header
                matches = [item["comment"] for item in index["blocks"]
                           if marker in item["comment"] and
                           all(path in item["paths"].get(arch, []) for arch in ("x64", "arm64"))]
                self.assertEqual(len(matches), 1)
                self.assertIn(("lib/" + path + "\n" + matches[0] + "\n").encode(), supplement)

    def test_widl_generation_input_attributions(self):
        root = pathlib.Path(__file__).resolve().parents[1]
        supplement = (root / "licenses/zig-0.15.2-z3-header-notices.txt").read_bytes()
        for name, expected in (
            ("include/dxgiformat.idl", "92b013538509742b635c79c7cda5461bc334877f1f9defea516c00a1ec8fc626"),
            ("include/msxml.idl", "19ac3b303c49f316f5521de6607e4f3fae647762522f8f4a11bd23ed3258ab51"),
            ("include/msxml2did.h", "161cdd2843dba90571bf14b2e2981d85a81dc241cfd9d2fc05755f7d09fa0ab2"),
            ("include/wincodec.idl", "9df640f0b4c946cb4c6c22e0f5b487196ffe4e3d3ea0e674e386c84c4d324c09"),
            ("include/xmldom.idl", "8e1e1311f73d95f35a9d8d6dbf651cd775311238694951c57edca0c4fd343188"),
            ("include/xmldso.idl", "06b7ac95c011ad0c2afbdcb3a0ce884bf8c98679cc73c899a88228fa103c6a82"),
            ("LGPL-2.1", "dc626520dcd53a22f727af3ee42c770e56c97a64fe3adb063799d8ab032fe551"),
        ):
            with self.subTest(name=name):
                start = f"--- BEGIN WIDL input notice {name} ---\n".encode()
                end = f"\n--- END WIDL input notice {name} ---\n".encode()
                self.assertEqual(supplement.count(start), 1)
                self.assertEqual(supplement.count(end), 1)
                content, separator, _ = supplement.split(start, 1)[1].partition(end)
                self.assertTrue(separator)
                self.assertEqual(hashlib.sha256(content).hexdigest(), expected)

    def test_supplement_preserves_referenced_upstream_notices(self):
        supplement = (pathlib.Path(__file__).resolve().parents[1] /
                      "licenses/zig-0.15.2-z3-header-notices.txt").read_bytes()
        # Independent exact v13/v14 upstream Git blobs, not the supplement hash.
        for name, size, sha256 in (
            ("DISCLAIMER", 2245, "039ed6b4f31bb7fb97e733170b58cc435335352e4745734fcfd113877fdaf340"),
            ("DISCLAIMER.PD", 454, "87f33608570312a0f2a9745edcb2527275df813b13982e8c3b3f893d88a4141a"),
            ("AUTHORS", 2398, "8f308316e7a94b8410f871868bd3948f126526dc1775aeee97a0e365f9a0fd9f"),
        ):
            with self.subTest(name=name):
                start = f"--- BEGIN MinGW-w64 {name} ---\n".encode()
                end = f"\n--- END MinGW-w64 {name} ---\n".encode()
                self.assertEqual(supplement.count(start), 1)
                self.assertEqual(supplement.count(end), 1)
                data = supplement.split(start, 1)[1].split(end, 1)[0]
                self.assertEqual(len(data), size)
                self.assertEqual(hashlib.sha256(data).hexdigest(), sha256)

    def test_complete_notice_digests_reject_any_change(self):
        # Independent inventory: a removed pin must fail this test rather than
        # silently disappearing from the fixture and mutation loop.
        expected = {
            "licenses/mingw-w64-widl.txt",
            "licenses/zig-0.15.2-z3-header-notices.txt",
            "licenses/z3-windows-source.txt", "licenses/z3.txt", "licenses/zig.txt",
            "licenses/mingw-w64.txt", "licenses/zig-libcxx.txt", "licenses/zig-libcxxabi.txt",
            "licenses/zig-libunwind.txt", "licenses/zig-mingw-pthread.txt", "licenses/zig-mingw-stdarg.txt",
            "licenses/zig-libcxx-unicode.txt", "licenses/zig-libcxx-ryu.txt", "licenses/zig-windows-runtime.txt",
        }
        self.assertEqual(set(notices.NOTICES), expected)
        self.assertEqual(publisher.ASSETS, {pathlib.Path(path).name for path in expected} | {
            "z3-5.5.0-windows-x64.exe", "z3-5.5.0-windows-arm64.exe", "README-licenses.md", "SHA256SUMS",
        })
        repository = pathlib.Path(__file__).resolve().parent.parent
        notices.verify_notices(repository)
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "licenses").mkdir()
            for relative in expected:
                shutil.copyfile(repository / relative, root / relative)
            notices.verify_notices(root)
            for relative in expected:
                path = root / relative
                original = path.read_bytes()
                path.write_bytes(original + b"\n")
                with self.assertRaisesRegex(RuntimeError, "Unexpected complete notice"):
                    notices.verify_notices(root)
                path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
