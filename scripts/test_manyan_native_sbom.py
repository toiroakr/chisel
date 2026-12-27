import copy
import hashlib
import json
import tempfile
import importlib.util
import pathlib
import struct
import sys
import unittest
from unittest.mock import patch

from windows_spdx import verify_predicate
from windows_spdx_cases import check_executable

import manyan_link_audit as audit
import manyan_zig_text as zig

spec = importlib.util.spec_from_file_location("native_sbom", pathlib.Path(__file__).with_name("manyan-native-sbom.py"))
sbom = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sbom)


# Exact 13 DLL names independently observed in both pinned PE files.
DLLS = (
    "api-ms-win-crt-convert-l1-1-0.dll",
    "api-ms-win-crt-environment-l1-1-0.dll",
    "api-ms-win-crt-filesystem-l1-1-0.dll",
    "api-ms-win-crt-heap-l1-1-0.dll",
    "api-ms-win-crt-locale-l1-1-0.dll",
    "api-ms-win-crt-math-l1-1-0.dll",
    "api-ms-win-crt-private-l1-1-0.dll",
    "api-ms-win-crt-runtime-l1-1-0.dll",
    "api-ms-win-crt-stdio-l1-1-0.dll",
    "api-ms-win-crt-string-l1-1-0.dll",
    "api-ms-win-crt-time-l1-1-0.dll",
    "api-ms-win-crt-utility-l1-1-0.dll",
    "kernel32.dll",
)


def pe_fixture(machine=0x8664):
    data = bytearray(2560)
    data[:2] = b"MZ"
    struct.pack_into("<I", data, 60, 64)
    data[64:68] = b"PE\0\0"
    struct.pack_into("<HHIIIHH", data, 68, machine, 2, 0, 0, 0, 240, 0)
    optional = 88
    struct.pack_into("<H", data, optional, 0x20b)
    struct.pack_into("<II", data, optional+112+8, 0x1000, 20*(len(DLLS)+1))
    struct.pack_into("<8sIIII", data, optional+240, b".rdata", 1536, 0x1000, 1536, 512)
    struct.pack_into("<8sIIII12xI", data, optional+280, b".text", 512, 8192, 512, 2048, 0x60000020)
    struct.pack_into("<I", data, optional+108, 16)
    directory = [8192, 8208, 0x1500] if machine == 0x8664 else [8192, 17]
    struct.pack_into("<II", data, optional+136, 0x1400, len(directory)*4)
    struct.pack_into("<" + "I"*len(directory), data, 1536, *directory)
    cursor = 512 + 20*(len(DLLS)+1)
    for i, dll in enumerate(DLLS):
        name = dll.encode() + b"\0"
        struct.pack_into("<I", data, 512+20*i+12, 0x1000+cursor-512)
        data[cursor:cursor+len(name)] = name
        cursor += len(name)
    return bytes(data)


class ZigTextTests(unittest.TestCase):
    def initenv_fixture(self, arch, *, above=False):
        image = bytearray(pe_fixture(0x8664 if arch == "x64" else 0xaa64))
        image.extend(bytes(64))
        struct.pack_into("<H", image, 70, 3)
        struct.pack_into("<8sIIII12xI", image, 408, b".data", 128, 0x3000, 64, 2560, 0xc0000040)
        base = 0x140000000
        struct.pack_into("<Q", image, 112, base)
        struct.pack_into("<Q", image, 1920, base + 0x3000)
        struct.pack_into("<Q", image, 2560, base + 0x3040)
        reference = 0x5580 if above else 0x1580
        struct.pack_into("<I", image, 340, reference - 0x580)
        if arch == "x64":
            code = "554889e5 488b05 35350000 488b00 5dc3" if above else "554889e5 488b05 35f5ffff 488b00 5dc3"
        else:
            code = "080000f0 08c142f9 000140f9 c0035fd6" if above else "e8fffff0 08c142f9 000140f9 c0035fd6"
        image[2112:2128] = bytes.fromhex(code)
        link = ("0002:00000040 __p___initenv 0000000140002040 libmingw32:__p___initenv.obj\n"
                f"0001:00000580 .refptr.__imp___initenv {base+reference:016x} libmingw32:__p___initenv.obj\n"
                "0003:00000000 __imp___initenv 0000000140003000 libmingw32:__initenv.obj\n"
                "0003:00000040 local__initenv 0000000140003040 libmingw32:__initenv.obj\n")
        return image, link

    def test_initenv_accessor_follows_both_pointers_to_zero_fill(self):
        for arch in ("x64", "arm64"):
            for above in (False, True):
                with self.subTest(arch=arch, above=above):
                    image, link = self.initenv_fixture(arch, above=above)
                    audit.verify_initenv(image, arch, link)
                    for offset in (2112, 2119, 2120, 2127, 1920, 1927, 2560, 2567):
                        changed = image.copy()
                        changed[offset] ^= 1
                        with self.subTest(offset=offset), self.assertRaises(RuntimeError):
                            audit.verify_initenv(changed, arch, link)

    def test_initenv_requires_member_identity_and_complete_zero_fill(self):
        image, link = self.initenv_fixture("arm64")
        for invalid in (link + link, link.splitlines()[0], link.replace("__p___initenv.obj", "__initenv.obj"),
                        link.replace("local__initenv", "other")):
            with self.assertRaises(RuntimeError):
                audit.verify_initenv(image, "arm64", invalid)
        for virtual_size, raw_size in ((71, 64), (128, 72)):
            changed = image.copy()
            changed.extend(bytes(8))
            struct.pack_into("<III", changed, 416, virtual_size, 0x3000, raw_size)
            with self.assertRaises(RuntimeError):
                audit.verify_initenv(changed, "arm64", link)

    def archive(self, stem, *, machine=0x8664, relocations=0, pointer=60, aux=0,
                definitions=1, length=4, reloc_count=None):
        def entry(name, data):
            header = name.ljust(16) + bytes(32) + str(len(data)).encode().ljust(10) + b"`\n"
            return header + data + b"\n" * (len(data) % 2)

        obj = struct.pack("<HHIIIHH", machine, 1, 0, 64, 2 + 2 * definitions, 0, 0)
        obj += struct.pack("<8sIIIIIIHHI", b".text", 0, 0, 4, pointer, 0, 0, relocations, 0, 0x60501020)
        obj += b"code" + struct.pack("<8sIhHBB", b"foo", 0, 1, 32, 3, aux)
        obj += struct.pack("<IIIhHBB", 0, 4, 0, 1, 32, 2, 0)
        definition = struct.pack("<8sIhHBB", b".text", 0, 1, 0, 3, 1)
        definition += struct.pack("<IH12x", length, relocations if reloc_count is None else reloc_count)
        obj += definition * definitions
        obj += struct.pack("<I", 15) + b"long.alias\0"
        names = b"/cache/" + stem.encode() + b"_zcu.obj\0"
        return b"!<arch>\n" + entry(b"/", b"") * 2 + entry(b"//", names) + entry(b"/0", obj)

    def mingw_archive(self, names, **kwargs):
        obj = zig.single_member(self.archive("zigc", **kwargs), "zigc_zcu.obj")
        obj = obj.replace(b".text\0\0\0", b"/15".ljust(8, b"\0"), 1)
        obj = obj.replace(b".text\0\0\0", struct.pack("<II", 0, 15))
        obj = obj[:-15] + struct.pack("<I", 25) + b"long.alias\0.text$foo\0"

        def entry(name, body):
            header = name.ljust(16) + bytes(32) + str(len(body)).encode().ljust(10) + b"`\n"
            return header + body + b"\n" * (len(body) % 2)

        table = members = b""
        for name in names:
            body = obj if name != "misc.obj" or table.count(b"misc.obj") == 0 else b"other"
            members += entry(f"/{len(table)}".encode(), body)
            table += b"/cache/" + name.encode() + b"\0"
        return b"!<arch>\n" + entry(b"/", b"") * 2 + entry(b"//", table) + members

    def test_mingw_subsections_are_matched_by_member_label_and_exact_bytes(self):
        names = ["foo.obj", "misc.obj", "misc.obj"]
        members = {"libmingw32.lib(foo.obj)": "foo", "libmingw32.lib(misc.obj)": "__Balloc_D2A"}
        image = bytearray(pe_fixture())
        image[2048:2056] = b"codecode"
        link = ("0002:00000000 foo 0000000000002000 libmingw32:foo.obj\n"
                "0002:00000004 foo 0000000000002004 libmingw32:misc.obj")
        expected = [["libmingw32:foo.obj", 8192, 4, hashlib.sha256(b"code").hexdigest(), ["foo"]]]
        with tempfile.TemporaryDirectory() as tmp:
            archive = pathlib.Path(tmp, "libmingw32.lib")

            def observe(data):
                archive.write_bytes(data)
                return zig.observe_mingw([str(archive)], image, "x64", link, members, reviewed)

            data = self.mingw_archive(names)
            obj = next(body for name, body in zig.archive_members(data) if name == "misc.obj")
            reviewed = {"objectSha256": sbom.digest(obj), "winpthreadsObjectSha256": sbom.digest(b"other"),
                        "ranges": [[".text", "foo", 60, 4, 8196, sbom.digest(b"code")]]}
            self.assertEqual(observe(data), expected)
            relocated = self.mingw_archive(names, relocations=1)
            relocated_obj = next(zig.archive_members(relocated))[1]
            self.assertEqual(observe(data.replace(obj, relocated_obj, 1)), [])
            for broken in (data[:-1], data.replace(b"/0 ", b"/1 "), self.mingw_archive(names[:-1]),
                           self.mingw_archive(names[1:]), self.mingw_archive(names + ["foo.obj"]),
                           data.replace(b"/15\0", b"/16\0"), data.replace(b"code", b"bad!", 1)):
                with self.assertRaises(ValueError):
                    observe(broken)

    def test_gdtoa_member_uses_both_reviewed_objects_independent_of_order(self):
        target, sibling = b"gdtoa", b"winpthreads"
        pins = {"objectSha256": sbom.digest(target), "winpthreadsObjectSha256": sbom.digest(sibling)}
        self.assertEqual(zig.gdtoa_member([sibling, target], pins), target)
        for invalid in ([target], [target, target], [target, b"changed"], [sibling, b"changed"]):
            with self.assertRaises(ValueError):
                zig.gdtoa_member(invalid, pins)

    def test_gdtoa_requires_matching_input_and_output_bytes_at_the_mapped_location(self):
        image = pe_fixture()
        rows = [["libmingw32:misc.obj", "tens", 1, ".rdata", 1344, 5440, 1856]]
        record = [".rdata", "tens", 1, 4, 5440, sbom.digest(bytes(4))]
        zig.verify_gdtoa(image, rows, {"ranges": [record]}, b"x" + bytes(4))
        for changed in ([], [record, record], [[".text", *record[1:]]],
                        [[record[0], "other", *record[2:]]], [[*record[:4], 5441, record[5]]]):
            with self.assertRaises((ValueError, RuntimeError)):
                zig.verify_gdtoa(image, rows, {"ranges": changed})
        with self.assertRaisesRegex(ValueError, "gdtoa"):
            zig.verify_gdtoa(image, rows, {"ranges": [record]}, b"wrong")

    def test_signing_rechecks_mingw_aliases_and_disjoint_executable_ranges(self):
        image = pe_fixture()
        key = "libmingw32:foo.obj"
        rows = [[key, name, 2, ".text", 0, 8192, 2048] for name in ("foo", "other")]
        record = [key, 8192, 4, hashlib.sha256(bytes(4)).hexdigest(), ["foo", "other"]]
        zig.verify_mingw(image, rows, [record])
        for invalid in ([record, record], [[*record[:-1], ["foo"]]], [[*record[:3], "0"*64, record[-1]]],
                        [["libmingw32:other.obj", *record[1:]]]):
            with self.assertRaises(ValueError):
                zig.verify_mingw(image, rows, invalid)

    def test_zig_archives_require_one_matching_object_and_architecture(self):
        data = self.archive("zigc")
        for malformed in (data[:-3], data + data[8:], data.replace(b"zigc_", b"other")):
            with self.assertRaises(ValueError):
                zig.single_member(malformed, "zigc_zcu.obj")

        def symbols(**kwargs):
            return zig.text_symbols(zig.single_member(self.archive("zigc", **kwargs), "zigc_zcu.obj"), "x64")

        self.assertEqual(symbols(), {"foo": b"code", "long.alias": b"code"})
        self.assertEqual(symbols(relocations=1), {})
        for invalid in (dict(machine=0xaa64), dict(pointer=61), dict(aux=4)):
            with self.assertRaises(ValueError):
                symbols(**invalid)

    def test_zig_text_requires_one_consistent_section_definition(self):
        for invalid in (dict(definitions=0), dict(definitions=2), dict(length=1), dict(reloc_count=1)):
            obj = zig.single_member(self.archive("zigc", **invalid), "zigc_zcu.obj")
            with self.subTest(**invalid), self.assertRaisesRegex(ValueError, "section definition"):
                zig.text_symbols(obj, "x64")

    def test_zig_text_uses_the_entire_mapped_section_and_groups_aliases(self):
        with tempfile.TemporaryDirectory() as tmp:
            args, rows = [], []
            for i, stem in enumerate(("zigc", "compiler_rt")):
                archive = pathlib.Path(tmp, stem + ".lib")
                archive.write_bytes(self.archive(stem))
                args.append(str(archive))
                for label in ("foo", "long.alias"):
                    rows.append(f"0002:{4*i:08x} {label} {8192+4*i:016x} {stem}:{stem}_zcu.obj")
            image = bytearray(pe_fixture())
            image[2048:2056] = b"codecode"
            link_map = "\n".join(rows)
            result = zig.observe(args, image, "x64", link_map)
            self.assertEqual(len(result), 2)
            for record in result.values():
                self.assertEqual((record["sections"], record["bytes"]), (1, 4))
            for paths in (args[1:], [*args, args[1]]):
                with self.assertRaises(ValueError):
                    zig.observe(paths, image, "x64", link_map)
            with self.assertRaisesRegex(RuntimeError, "file-backed"):
                zig.observe(args, image, "x64", link_map.replace("00000000 foo 0000000000002000",
                                                               "000001ff foo 00000000000021ff"))
            image[2055] ^= 1
            with self.assertRaisesRegex(ValueError, "differs"):
                zig.observe(args, image, "x64", link_map)


DATA_MAP = b"00001540 00000004     4         /cache/misc.obj:(.rdata)\n"


class NativeSBOMTests(unittest.TestCase):
    def fixture(self, arch):
        if arch == "x64":
            machine, suffix = 0x8664, "x86_64"
            member, symbol = "foo.obj", "foo"
        else:
            machine, suffix = 0xaa64, "arm64"
            member, symbol = "arm.obj", "arm_entry"
        data = pe_fixture(machine)
        data = data[:1856] + b"tens" + data[1860:2080] + b"code" + data[2084:]
        sha = hashlib.sha256(data).hexdigest()
        members = {f"libmingw32.lib({member})": symbol, "compiler_rt.lib(rt.obj)": "bar",
                   "libmingw32.lib(misc.obj)": "__Balloc_D2A"}
        trace = (f"lld-link: Loaded libmingw32.lib({member}) for {symbol}\n"
                 "lld-link: Loaded libmingw32.lib(misc.obj) for __Balloc_D2A\n"
                 "lld-link: Loaded compiler_rt.lib(rt.obj) for bar\n").encode()
        link_map = (f"0002:00000000 {symbol} 0000000000002000 crt2.obj\n"
                    "0001:00000540 tens 0000000000001540 libmingw32:misc.obj\n"
                    f"0002:00000020 entry_{symbol} 0000000000002020 libmingw32:{member}\n"
                    f"0001:00000020 {symbol} 0000000000001020 libmingw32:{member}\n").encode()
        records = {"crt2.obj": [["0002:00000000", symbol, "0000000000002000"]],
                   "compiler_rt:compiler_rt_zcu.obj": [], "zigc:zigc_zcu.obj": []}
        runtime = {"sha256": hashlib.sha256(json.dumps(records, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
                   "counts": {"crt2.obj": 1, "compiler_rt:compiler_rt_zcu.obj": 0, "zigc:zigc_zcu.obj": 0}}
        inv = {"zigVersion": "0.17.1", "targets": {arch: {
            f"libmingw32.lib({member})": {"trigger": symbol, "source": "libc/mingw/" + member[:-4] + ".c", "sha256": "0"*64},
            "libmingw32.lib(misc.obj)": {"trigger": "__Balloc_D2A"},
            "compiler_rt.lib(rt.obj)": {"trigger": "bar"},
        }}, "runtime": {"mapSymbols": {arch: runtime},
                         "sourceSha256": {"compiler_rt.zig": "2"*64}, "zigLicenseSha256": "3"*64}}
        rows = sorted([["misc.obj", "tens", 1, ".rdata", 1344, 5440, 1856],
                       [member, symbol, 1, ".rdata", 32, 4128, 544],
                       [member, "entry_" + symbol, 2, ".text", 32, 8224, 2080]])
        inv["mingwMap"] = {arch: {
            "sha256": hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest(),
            "symbols": 3, "distinctRvas": 3, "fileBacked": {".rdata": 2, ".text": 1}, "zeroFilled": {},
            "mappedMembers": 2, "unmappedMembers": [],
        }}
        ranges = [[8192, 8208, 2048, hashlib.sha256(bytes(16)).hexdigest(), [["crt2.obj", symbol]]]]
        inv["gdtoa"] = {arch: {"objectSha256": "e"*64, "winpthreadsObjectSha256": "f"*64,
                               "ranges": [[".rdata", "tens", 10, 4, 5440, sbom.digest(b"tens")]]}}
        inv["mingwText"] = {arch: [["libmingw32:" + member, 8224, 4, sbom.digest(data[2080:2084]),
                                   ["entry_" + symbol]]]}
        inv["initializedData"] = {arch: zig.initialized_data(data, DATA_MAP)}
        inv["zigText"] = {arch: {"example": {"sections": 1, "bytes": 4, "sha256": "1"*64}}}
        inv["runtimeRanges"] = {arch: {
            "sha256": hashlib.sha256(json.dumps(ranges, separators=(",", ":")).encode()).hexdigest(),
            "exceptionRecords": 1, "textStarts": 2, "matchedStarts": 1, "bytes": 16,
        }}
        evidence = {"binarySha256": sha, "traceSha256": hashlib.sha256(trace).hexdigest(),
                    "mapSha256": hashlib.sha256(link_map).hexdigest(), "selectedStaticMembers": members,
                    "gdtoa": inv["gdtoa"][arch],
                    "initializedData": inv["initializedData"][arch], "lldMapSha256": sbom.digest(DATA_MAP),
                    "mingwText": inv["mingwText"][arch],
                    "zigText": inv["zigText"][arch], "runtimeMapSymbols": runtime}
        manifest = {"version": "0.33.2", "releaseTag": "manyan-v0.33.2-zig.2", "zigVersion": "0.17.1", "sourceCommit": "4"*40,
                    "sources": {"manyan.c": "5"*64}, "patchedManyanSha256": "6"*64,
                    "targets": {arch: {"name": f"manyan-0.33.2-windows-{suffix}.exe", "size": len(data),
                                       "sha256": sha, "machine": machine}}}
        return data, sha, inv, evidence, manifest, trace, link_map

    def test_cache_notices_bind_the_real_package_without_adding_release_assets(self):
        doc = sbom.document("x64", self.data, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        notices = json.loads(doc["comment"].split(" Audit evidence: ")[1])["cacheNotices"]
        source = json.loads((sbom.ROOT / "src/manyan-notices.json").read_bytes())
        self.assertEqual(notices["releaseTag"], self.manifest["releaseTag"])
        self.assertEqual(notices["windows"], source["windows"])
        self.assertEqual(len(notices["windows"]), 12)
        self.assertIn(f'"Manyan Windows": "{notices["inventorySha256"]}"',
                      (sbom.ROOT / "src/native-notices.ts").read_text())
        self.assertEqual([file["SPDXID"] for file in doc["files"]], ["SPDXRef-Executable"])

    def test_invalid_cache_notice_inventory(self):
        source = (sbom.ROOT / "src/manyan-notices.json").read_bytes()
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "src").mkdir()
            path = root / "src/manyan-notices.json"
            for change in (lambda d: d["windows"].pop(), lambda d: d["windows"].reverse(),
                           lambda d: d.update(releaseTag="wrong"),
                           lambda d: d["windows"][0].update(cacheName="other.txt"),
                           lambda d: d["windows"][0].update(source="../outside.txt"),
                           lambda d: d["windows"][1].update(sha256="0"*64)):
                doc = json.loads(source)
                change(doc)
                path.write_text(json.dumps(doc))
                with self.assertRaises(ValueError):
                    sbom.cache_notices(root, self.manifest["releaseTag"])
            path.write_bytes(source.replace(b'"windows":', b'"windows": [], "windows":'))
            with self.assertRaisesRegex(ValueError, "Duplicate"):
                sbom.cache_notices(root, self.manifest["releaseTag"])

    def test_notice_content_must_match_the_pin_and_be_a_regular_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "src").mkdir()
            (root / "licenses").mkdir()
            path = root / "src/manyan-notices.json"
            path.write_bytes((sbom.ROOT / "src/manyan-notices.json").read_bytes())
            for row in json.loads(path.read_bytes())["windows"]:
                (root / row["source"]).write_bytes((sbom.ROOT / row["source"]).read_bytes())
            tag = self.manifest["releaseTag"]
            sbom.cache_notices(root, tag)
            last = root / json.loads(path.read_bytes())["windows"][-1]["source"]
            last.write_bytes(b"!" + last.read_bytes()[1:])
            with self.assertRaises(ValueError):
                sbom.cache_notices(root, tag)
            last.unlink()
            with self.assertRaises((OSError, ValueError)):
                sbom.cache_notices(root, tag)
            last.symlink_to(sbom.ROOT / row["source"])
            with self.assertRaises((OSError, ValueError)):
                sbom.cache_notices(root, tag)

    def setUp(self):
        self.data, self.sha, self.inv, self.evidence, self.manifest, self.trace, self.map = self.fixture("x64")

    def test_replica_ids_reject_copied_and_mixed_evidence(self):
        def identity(label, nonce):
            return {"replica": label, "execution": nonce * 32, "source": "a"*40, "run": "123", "attempt": "1"}
        a, b = identity("a", "1"), identity("b", "2")
        def verify(*ids, attempt="1"):
            return sbom.verify_replicas([{"buildIdentity": value} for value in ids], "a"*40, "123", attempt)

        self.assertEqual(verify(a, b), [a, b])
        with self.assertRaises(ValueError):
            verify(a, {**b, "attempt": "2"})
        with self.assertRaises(ValueError):
            verify({**a, "attempt": "2"}, {**b, "attempt": "2"})
        rerun = [{**item, "attempt": "2"} for item in (a, b)]
        self.assertEqual(verify(*rerun, attempt="2"), rerun)
        for invalid in (None, "", "0", "01", 1):
            with self.subTest(attempt=invalid), self.assertRaises(ValueError):
                verify(a, b, attempt=invalid)
        for wrong in (a, {**a, "replica": "b"}, None, {}, {**b, "source": "b"*40},
                      {**b, "run": "456"}, {**b, "attempt": ""}, {**b, "execution": None}):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                verify(a, wrong)
        with self.assertRaises(ValueError):
            verify(b, a)

    def test_actual_evidence_binding(self):
        for arch in ("x64", "arm64"):
            with self.subTest(arch=arch):
                data, sha, inv, evidence, manifest, trace, link_map = self.fixture(arch)
                def verify(e, t=trace, m=link_map):
                    sbom.verify_observed(arch, data, inv, e, t, m,
                                         audit.parse_static_members, audit.runtime_map_fingerprint, DATA_MAP)
                verify(evidence)
                for field in evidence:
                    mutant = copy.deepcopy(evidence)
                    mutant[field] = "wrong"
                    with self.subTest(field=field), self.assertRaises(ValueError):
                        verify(mutant)
                # Update the claimed raw hash too: parsing must independently
                # reject a changed trigger or map symbol, not only stale hashes.
                changed_trace = trace.replace(b"for bar", b"for different")
                changed_map = link_map.replace(b"crt2.obj", b"zigc:zigc_zcu.obj")
                for t, m in ((changed_trace, link_map), (trace, changed_map)):
                    forged = {**evidence, "traceSha256": hashlib.sha256(t).hexdigest(),
                              "mapSha256": hashlib.sha256(m).hexdigest()}
                    with self.assertRaises(ValueError):
                        verify(forged, t, m)
                doc = sbom.document(arch, data, manifest, inv, evidence, "a"*40, "2026-12-24T00:00:00Z")
                self.assertEqual(doc["packages"][0]["name"], {
                    "x64": "manyan-0.33.2-windows-x86_64.exe", "arm64": "manyan-0.33.2-windows-arm64.exe"}[arch])
                self.assertEqual(doc["packages"][0]["checksums"][0]["checksumValue"], sha)
                self.assertEqual(json.loads(doc["comment"].split(" Audit evidence: ")[1])["gdtoa"],
                                 inv["gdtoa"][arch])
                self.assertEqual(json.loads(doc["comment"].split(" Audit evidence: ")[1])["mingwText"],
                                 inv["mingwText"][arch])
                self.assertEqual(json.loads(doc["comment"].split(" Audit evidence: ")[1])["mingwMap"],
                                 inv["mingwMap"][arch])
                self.assertEqual(json.loads(doc["comment"].split(" Audit evidence: ")[1])["runtimeRanges"],
                                 inv["runtimeRanges"][arch])
                runtime = next(p for p in doc["packages"] if p["SPDXID"] == "SPDXRef-ZigRuntime")
                self.assertEqual(json.loads(runtime["comment"])["mappedRelocationFreeText"], inv["zigText"][arch])
                self.assertIn("/" + arch + "/", doc["documentNamespace"])
                self.assertEqual([p["name"] for p in doc["packages"][4:]], list(DLLS))
                self.assertEqual(sbom.system_imports(data, manifest["targets"][arch]["machine"]), list(DLLS))
                target = manifest["targets"][arch]
                self.assertEqual(target["machine"], {"x64": 34404, "arm64": 43620}[arch])

    def test_signing_recomputes_initialized_sections_from_the_pe_and_map(self):
        for table in (DATA_MAP.replace(b"misc", b"other"), DATA_MAP.replace(b".rdata", b".data"),
                      DATA_MAP.replace(b"1540", b"1541"), DATA_MAP.replace(b"00000004", b"00000003")):
            forged = {**self.evidence, "lldMapSha256": sbom.digest(table)}
            with self.subTest(table=table), self.assertRaisesRegex(ValueError, "Initialized data"):
                sbom.verify_observed("x64", self.data, self.inv, forged, self.trace, self.map,
                                     audit.parse_static_members, audit.runtime_map_fingerprint, table)
        image = bytearray(self.data)
        image[1856] ^= 1
        self.assertNotEqual(zig.initialized_data(image, DATA_MAP), self.evidence["initializedData"])

    def test_signing_rejects_mixed_paths_for_one_input_within_a_replica(self):
        pair = DATA_MAP + DATA_MAP.replace(b"1540", b"1544")
        summary = zig.initialized_data(self.data, pair)
        self.assertEqual(zig.initialized_data(self.data, pair.replace(b"/cache", b"/other")), summary)
        mixed = pair.replace(b"/cache", b"/other", 1)
        inv = {**self.inv, "initializedData": {"x64": summary}}
        forged = {**self.evidence, "initializedData": summary, "lldMapSha256": sbom.digest(mixed)}
        with self.assertRaisesRegex(ValueError, "Conflicting paths"):
            sbom.verify_observed("x64", self.data, inv, forged, self.trace, self.map,
                                 audit.parse_static_members, audit.runtime_map_fingerprint, mixed)

    def test_initialized_data_checks_the_whole_interval_and_exact_build_path(self):
        paths = {"misc.obj": "/cache/misc.obj"}
        self.assertEqual(zig.initialized_data(self.data, DATA_MAP, paths), self.evidence["initializedData"])
        for table in (b"", DATA_MAP * 2, DATA_MAP.replace(b"/cache", b"/other"),
                      DATA_MAP.replace(b"1540", b"fail"), DATA_MAP + b"bad:(.CRT$XIA)\n",
                      DATA_MAP.replace(b"00000004", b"00000000")):
            with self.subTest(table=table), self.assertRaises(ValueError):
                zig.initialized_data(self.data, table, paths)
        for table in (DATA_MAP.replace(b"1540", b"ffff"), DATA_MAP.replace(b"00000004", b"ffffffff")):
            with self.subTest(table=table), self.assertRaisesRegex(RuntimeError, "PE interval"):
                zig.initialized_data(self.data, table, paths)

    def test_signing_rechecks_gdtoa_data_even_with_an_updated_binary_digest(self):
        image = bytearray(self.data)
        image[1856] ^= 1
        forged = {**self.evidence, "binarySha256": sbom.digest(image)}
        with self.assertRaisesRegex(ValueError, "gdtoa"):
            sbom.verify_observed("x64", image, self.inv, forged, self.trace, self.map,
                                 audit.parse_static_members, audit.runtime_map_fingerprint, DATA_MAP)

    def test_signing_rejects_changed_mingw_bytes_outside_unwind_ranges(self):
        for arch in ("x64", "arm64"):
            data, _, inv, evidence, _, trace, link_map = self.fixture(arch)
            image = bytearray(data)
            image[2080] ^= 1
            forged = {**evidence, "binarySha256": sbom.digest(image)}
            with self.subTest(arch=arch), self.assertRaisesRegex(ValueError, "MinGW text"):
                sbom.verify_observed(arch, image, inv, forged, trace, link_map,
                                     audit.parse_static_members, audit.runtime_map_fingerprint, DATA_MAP)

    def test_rejects_missing_or_stale_mingw_text_evidence(self):
        for changed in (None, audit.INVENTORY["mingwText"]["x64"]):
            with self.assertRaises(ValueError):
                sbom.verify_observed("x64", self.data, self.inv, dict(self.evidence, mingwText=changed),
                                     self.trace, self.map, audit.parse_static_members, audit.runtime_map_fingerprint, DATA_MAP)

    def test_rejects_missing_or_stale_zig_text_evidence(self):
        for changed in (None, {}, {"example": {"sections": 1, "bytes": 4, "sha256": "2"*64}}):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                sbom.verify_observed("x64", self.data, self.inv, dict(self.evidence, zigText=changed),
                                     self.trace, self.map, audit.parse_static_members, audit.runtime_map_fingerprint, DATA_MAP)

    def test_each_replica_must_match_the_reviewed_code_bytes_and_ranges(self):
        for index in (1540, 2048):
            image = bytearray(self.data)
            image[index] ^= 1
            forged = {**self.evidence, "binarySha256": sbom.digest(image)}
            with self.subTest(index=index), self.assertRaises(ValueError):
                sbom.verify_observed("x64", image, self.inv, forged, self.trace, self.map,
                                     audit.parse_static_members, audit.runtime_map_fingerprint, DATA_MAP)

    def test_mingw_pin_rejects_forged_maps_even_with_updated_raw_digests(self):
        row = self.map.splitlines(keepends=True)[-1]
        for replacement in [b"", row + row, row + row.upper(), row.replace(b"foo ", b"bar "), row.replace(b"foo.obj", b"other.obj"),
                            row.replace(b"1020", b"1021"), row.replace(b"0001:", b"0000:"),
                            row.replace(b"0001:", b"0002:"), row.replace(b"00000020", b"00000600").replace(b"1020", b"1600"),
                            row.replace(b"00000020", b"00000021").replace(b"1020", b"1021")]:
            changed = self.map.replace(row, replacement)
            forged = {**self.evidence, "mapSha256": sbom.digest(changed)}
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                sbom.verify_observed("x64", self.data, self.inv, forged, self.trace, changed,
                                     audit.parse_static_members, audit.runtime_map_fingerprint, DATA_MAP)

    def test_mingw_records_aliases_zero_fill_and_members_without_a_symbol(self):
        image = bytearray(self.data)
        struct.pack_into("<Q", image, 88+24, 0x140000000)
        struct.pack_into("<I", image, 88+240+8, 2048)
        rows = ("0001:00000020 first 0000000140001020 libmingw32:foo.obj\n"
                "0001:00000020 alias 0000000140001020 libmingw32:foo.obj\n"
                "0001:00000600 zero 0000000140001600 libmingw32:foo.obj\n")
        members = {"libmingw32.lib(foo.obj)", "libmingw32.lib(absent.obj)"}
        result = sbom.mingw_map(image, "x64", members, rows)
        self.assertEqual(result["distinctRvas"], 2)
        self.assertEqual(result["symbols"], 3)
        self.assertEqual(result["fileBacked"], {".rdata": 2})
        self.assertEqual(result["zeroFilled"], {".rdata": 1})
        self.assertEqual(result["unmappedMembers"], ["absent.obj"])
        with self.assertRaises(ValueError):
            sbom.mingw_map(image[:2047], "x64", members, rows)

    def test_raw_manifest_and_exact_candidate_set(self):
        manifest = copy.deepcopy(self.manifest)
        arm = self.fixture("arm64")[4]
        manifest["targets"].update(arm["targets"])
        raw = json.dumps(manifest)
        self.assertEqual(sbom.load_manifest(raw), manifest)
        self.assertEqual(sbom.load_manifest((sbom.ROOT / "src/manyan-windows.json").read_text())["version"], "0.33.2")
        with self.assertRaisesRegex(ValueError, "Duplicate manifest key"):
            sbom.load_manifest(raw.replace('"x64":', '"x64": {}, "x64":', 1))
        with self.assertRaisesRegex(ValueError, "Duplicate manifest key"):
            sbom.load_manifest(raw.replace('"machine":', '"machine": 0, "machine":', 1))
        wrong = copy.deepcopy(manifest)
        wrong["targets"]["arm64"]["name"] = wrong["targets"]["x64"]["name"]
        with self.assertRaisesRegex(ValueError, "asset name"):
            sbom.load_manifest(json.dumps(wrong))
        wrong = copy.deepcopy(manifest)
        wrong["targets"]["arm64"]["machine"] = 34404
        with self.assertRaisesRegex(ValueError, "machine"):
            sbom.load_manifest(json.dumps(wrong))
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            x = root / manifest["targets"]["x64"]["name"]
            a = root / manifest["targets"]["arm64"]["name"]
            x.write_bytes(self.data)
            with self.assertRaises(ValueError):
                sbom.check_candidate(root, manifest)
            a.write_bytes(self.fixture("arm64")[0])
            sbom.check_candidate(root, manifest)
            a.unlink()
            a.symlink_to(x)
            with self.assertRaises(ValueError):
                sbom.check_candidate(root, manifest)

    def test_static_and_external_relationships(self):
        doc = sbom.document("x64", self.data, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        self.assertEqual(doc["spdxVersion"], "SPDX-2.3")
        self.assertEqual(doc["packages"][0]["checksums"], [{"algorithm": "SHA256", "checksumValue": self.sha}])
        self.assertEqual(doc["packages"][0]["packageVerificationCode"]["packageVerificationCodeValue"],
                         hashlib.sha1(hashlib.sha1(self.data).hexdigest().encode()).hexdigest())
        self.assertIn("manyan-header-notices.txt", doc["comment"])
        self.assertIn("dfe5b3722cda62a4fc1018bf4e3df19c333e78037d2289f3b34fe643146eff9c", doc["comment"])
        self.assertEqual([p["name"] for p in doc["packages"][4:]], list(DLLS))
        binary = "SPDXRef-Binary"
        self.assertEqual(doc["SPDXID"], "SPDXRef-DOCUMENT")
        self.assertEqual(doc["documentDescribes"], [binary])
        self.assertCountEqual([p["SPDXID"] for p in doc["packages"]],
                              [binary, "SPDXRef-Manyan", "SPDXRef-MinGW", "SPDXRef-ZigRuntime"] + [f"SPDXRef-External-{i}" for i in range(13)])
        self.assertEqual([f["SPDXID"] for f in doc["files"]], ["SPDXRef-Executable"])
        self.assertCountEqual(
            [(r["spdxElementId"], r["relationshipType"], r["relatedSpdxElement"])
             for r in doc["relationships"]],
            [("SPDXRef-DOCUMENT", "DESCRIBES", binary),
             (binary, "CONTAINS", "SPDXRef-Executable"),
             (binary, "GENERATED_FROM", "SPDXRef-Manyan"),
             (binary, "STATIC_LINK", "SPDXRef-MinGW"),
             (binary, "STATIC_LINK", "SPDXRef-ZigRuntime"),
             ] + [(binary, "DYNAMIC_LINK", f"SPDXRef-External-{i}") for i in range(13)],
        )
        self.assertEqual(doc["packages"][2]["licenseConcluded"], "NOASSERTION")
        self.assertNotIn("versionInfo", doc["packages"][2])
        self.assertEqual(doc["packages"][-1]["licenseConcluded"], "NOASSERTION")
        self.assertNotIn("versionInfo", doc["packages"][-1])

    def test_bad_hash_and_import_fail_closed(self):
        with self.assertRaises(ValueError):
            sbom.document("x64", self.data+b"!", self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        same_size = self.data[:-1] + bytes([self.data[-1] ^ 1])
        with self.assertRaisesRegex(ValueError, "size/hash"):
            sbom.document("x64", same_size, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        modified = bytearray(self.data)
        first = 512 + 20*(len(DLLS)+1)
        modified[first:first+12] = b"not-win.dll\0"
        with self.assertRaises(ValueError):
            sbom.system_imports(modified, 0x8664)
        modified = bytearray(self.data)
        struct.pack_into("<II", modified, 88+112+13*8, 0x1000, 32)
        with self.assertRaisesRegex(ValueError, "delay imports"):
            sbom.system_imports(modified, 0x8664)
        with self.assertRaisesRegex(ValueError, "architecture"):
            sbom.system_imports(self.data, 0xaa64)

    def test_consumer_checks_executable_identity(self):
        data = self.data
        doc = sbom.document("x64", data, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        with patch.object(sbom, "load_manifest", return_value=self.manifest):
            check_executable(self, sbom.main, data, doc)

    def test_signed_predicate_exactness(self):
        doc = sbom.document("x64", self.data, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        result = [{"verificationResult": {"statement": {
            "predicateType": "https://spdx.dev/Document/v2.3", "predicate": doc,
            "_type": "https://in-toto.io/Statement/v1", "subject": [{"name": "solver.exe", "digest": {"sha256": self.sha}}]}}}]
        verify_predicate(result, doc, self.sha, "solver.exe")
        for invalid in (None, [], "SPDX-2.3", {}, {"spdxVersion": "SPDX-2.2"}):
            matching = copy.deepcopy(result)
            matching[0]["verificationResult"]["statement"]["predicate"] = invalid
            with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "SPDX-2.3"):
                verify_predicate(matching, invalid, self.sha, "solver.exe")
        for extra_sha in (self.sha, "0"*64):
            extra = copy.deepcopy(result)
            extra[0]["verificationResult"]["statement"]["subject"].append({"digest": {"sha256": extra_sha}})
            with self.subTest(extra_sha=extra_sha), self.assertRaisesRegex(ValueError, "subject SHA256"):
                verify_predicate(extra, doc, self.sha, "solver.exe")
        for wrong_type in ("https://spdx.dev/Document", "https://spdx.dev/Document/v2.2"):
            statement = result[0]["verificationResult"]["statement"]
            wrong = [{"verificationResult": {"statement": {**statement, "predicateType": wrong_type}}}]
            with self.subTest(predicate_type=wrong_type), self.assertRaises(ValueError):
                verify_predicate(wrong, doc, self.sha, "solver.exe")
        wrong = copy.deepcopy(result)
        wrong[0]["verificationResult"]["statement"]["predicate"]["comment"] = "wrong"
        with self.assertRaisesRegex(ValueError, "exact SPDX"):
            verify_predicate(wrong, doc, self.sha, "solver.exe")
        with self.assertRaisesRegex(ValueError, "subject SHA256"):
            verify_predicate(result, doc, "0"*64, "solver.exe")
        for malformed in ([], [None], [{"verificationResult": None}], [{"verificationResult": {"statement": None}}]):
            with self.assertRaisesRegex(ValueError, "exact SPDX"):
                verify_predicate(malformed, doc, self.sha, "solver.exe")

    def test_reject_ambiguous_verified_or_local_document(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            binary, spdx, verified = (root / name for name in ("binary", "spdx", "verified"))
            binary.write_bytes(self.data)
            doc = '{"spdxVersion":"SPDX-2.3"}'
            ambiguous = '{"spdxVersion":"SPDX-2.2","spdxVersion":"SPDX-2.3"}'
            statement = {"predicateType": "https://spdx.dev/Document/v2.3",
                         "predicate": json.loads(doc), "subject": [{"digest": {"sha256": self.sha}}]}
            result = json.dumps([{"verificationResult": {"statement": statement}}], separators=(",", ":"))
            args = ["sbom", "verify-predicate", "--binary", str(binary),
                    "--spdx", str(spdx), "--verification", str(verified)]
            with patch.object(sys, "argv", args):
                for local, report in ((ambiguous, result), (doc, result.replace(doc, ambiguous))):
                    spdx.write_text(local)
                    verified.write_text(report)
                    with self.subTest(local=local), self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
                        sbom.main()

    def test_validated_artifact_regeneration(self):
        doc = sbom.document("x64", self.data, self.manifest, self.inv, self.evidence, "a"*40, "2026-12-24T00:00:00Z")
        raw = (json.dumps(doc, sort_keys=True, indent=2) + "\n").encode()
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "fixture.json"
            path.write_bytes(raw)
            created, validated = sbom.read_validated(path)
            self.assertEqual(created, "2026-12-24T00:00:00Z")
            sbom.require_validated_exact(validated, doc)
            for field in ("comment", "documentNamespace"):
                forged = {**doc, field: "forged"}
                with self.assertRaisesRegex(ValueError, "differs"):
                    sbom.require_validated_exact(validated, forged)
            path.write_bytes(b" " * (1024 * 1024 + 1))
            with self.assertRaises(ValueError):
                sbom.read_validated(path)
            path.unlink()
            target = pathlib.Path(tmp) / "real"
            target.write_bytes(raw)
            path.symlink_to(target)
            with self.assertRaises(OSError):
                sbom.read_validated(path)


def write_schema_fixtures(out):
    out.mkdir(parents=True, exist_ok=False)
    for arch in ("x64", "arm64"):
        data, _, inv, evidence, manifest, _, _ = NativeSBOMTests().fixture(arch)
        doc = sbom.document(arch, data, manifest, inv, evidence, "a"*40, "2026-12-24T00:00:00Z")
        (out / (arch + ".spdx.json")).write_text(json.dumps(doc, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    unittest.main()
