import importlib.util
import io
import json
import subprocess
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("observe_manyan_wasm", Path(__file__).with_name("observe-manyan-wasm.py"))
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class ObservationTest(unittest.TestCase):
    def assert_observation_image(self, text):
        # The pinned build container uses only the Python standard library.
        # Accept our two-space block layout and fail closed on a different
        # layout. A container in another job cannot establish this job's pin.
        lines = [line.rstrip() for line in text.splitlines()
                 if line.strip() and not line.lstrip().startswith("#")]
        for depth, key in enumerate(("jobs", "observe", "container")):
            prefix = "  " * depth + key + ":"
            matches = [i for i, line in enumerate(lines) if line.startswith(prefix)]
            self.assertEqual(len(matches), 1, f"Expected one {key} entry")
            index = matches[0]
            value = lines[index][len(prefix):].strip()
            child = "  " * (depth + 1)
            lines = lines[index + 1:]
            end = next((i for i, line in enumerate(lines) if not line.startswith(child)), len(lines))
            lines = lines[:end]
            if key != "container":
                self.assertEqual(value, "")
        expected = f"emscripten/emsdk@{MODULE.IMAGE}"
        if value:
            self.assertEqual(value, expected)
            self.assertEqual(lines, [])
        else:
            self.assertEqual(lines, [f"      image: {expected}"])

    def test_workflow_uses_the_image_recorded_in_the_observation(self):
        workflow = Path(__file__).resolve().parents[1] / ".github/workflows/manyan-wasm-observation.yml"
        self.assert_observation_image(workflow.read_text(encoding="utf-8"))

    def test_another_jobs_image_is_not_evidence_for_observe(self):
        expected = f"emscripten/emsdk@{MODULE.IMAGE}"
        for declaration in (" {image}", "\n      image: {image}"):
            workflow = ("jobs:\n  observe:\n    container:" + declaration
                        + f"\n  other:\n    container:\n      image: {expected}")
            self.assert_observation_image(workflow.format(image=expected))
            with self.assertRaises(AssertionError):
                self.assert_observation_image(workflow.format(image="other/image"))

    def test_literal_published_identity_and_command(self):
        self.assertEqual(MODULE.REVISION, "0f482cce8e8aba5f0dd517e79735b25f690c8a8f")
        self.assertEqual(MODULE.IMAGE, "sha256:3803e37bf748ddee14d31cf712fcab09ca367fca83bbefeb78ce4c1f284e6f3f")
        self.assertEqual(MODULE.PRODUCT, {
            "manyan.wasm": (2191262, "029d83f23d0f8b06c7fcf914e319e9cd5d8a34d410d2471850be2a9f2b6e72ae"),
            "manyan.mjs": (72927, "8940d85542b80d987ee69c0decc8a8a53b541b663830a2c2bef94b675643999a"),
        })
        baseline = MODULE.compiler_args("baseline", Path("/tmp/map"))
        traced = MODULE.compiler_args("link-map", Path("/tmp/map"))
        self.assertEqual(baseline, ["/emsdk/upstream/emscripten/emcc", "-O3", "-std=c11",
            "-sSUPPORT_LONGJMP=wasm", "-fwasm-exceptions",
            "-sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=0,--flexible-inline-max-function-size=0",
            "-sMODULARIZE", "-sEXPORT_ES6", "-sENVIRONMENT=web,worker,node", "-sINVOKE_RUN=0",
            "-sEXIT_RUNTIME", "-sALLOW_MEMORY_GROWTH", "-sMAXIMUM_MEMORY=4GB",
            "-sSTACK_SIZE=64MB", "-sINITIAL_MEMORY=128MB", "-sFORCE_FILESYSTEM",
            "-sEXPORTED_RUNTIME_METHODS=callMain,FS,HEAPU32,UTF8ToString,stringToNewUTF8",
            "-sEXPORTED_FUNCTIONS=_main,_malloc,_free,_manyan_explore_args,_manyan_initial,_manyan_next,_manyan_eval",
            "manyan.c", "manyan-std.c", "-o", "javascript/manyan.mjs"])
        self.assertEqual(traced, baseline[:-4] + ["-Wl,--trace", "-Wl,-Map=/tmp/map"] + baseline[-4:])
        with self.assertRaises(ValueError):
            MODULE.compiler_args("unknown", Path("/tmp/map"))

    def test_reviewed_source_archive_and_sdk_inputs(self):
        self.assertEqual(MODULE.SDK_REVISION, "777e6e5db7b4990bcaeb1b9998ed642cc84e6629")
        self.assertEqual(MODULE.TARBALL, (694335, "35a16f10d318d8acdc1461797bdd90c09ac593cd9b7800d1384ab4baadd931e9"))
        self.assertEqual(MODULE.SOURCE, {
            "LICENSE": (1063, "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68"),
            "manyan-std.c": (89692, "49200fd2c0292aade58522123fa809c44e632af0553fb4ac89b688f10a5e14ff"),
            "manyan-std.h": (364, "f8c6dad6ccb8c16ea46104a8eb6b65eb8c16ad7d53924bbfd2d936b372e66cc9"),
            "manyan.c": (2122758, "55b055d02b54a6a5f244167abb05defc13044b8fe2d9095a1bda1bc79b6a357b"),
            "manyan.h": (16324, "b1a980e6714224e0e03f8bde7cb66416ea7e9ed139d24c0259af60b1cdaa2596"),
        })
        self.assertEqual(MODULE.SDK_FILES, {
            "LICENSE": (5093, "620a78084fc7ca97c0b5dea9abf891f3ffcadfdbf305276f099c9c4e12fc1d86"),
            "emscripten-revision.txt": (41, "1191809a1128d4bef456e42d3cddcd243fbab909fd411073f5ff2238dc8ee51f"),
            "emscripten-version.txt": (8, "f3a69123359a362e32dd3057564ecc2e77dfb5272e4d0b444d855395f56e919d"),
            "system/lib/compiler-rt/LICENSE.TXT": (16708, "1a8f1058753f1ba890de984e48f0242a3a5c29a6a8f2ed9fd813f36985387e8d"),
            "system/lib/libc/musl/COPYRIGHT": (6196, "b870108ec5e7790e9f9919064f1b9421d62d5f9b0e6c230c6adf7ea2da62e97b"),
            "system/lib/libcxx/LICENSE.TXT": (16703, "539dd7aed86e8a4f12cbdd0e6c50c189c7d74847e4fecc64ce2c6ee3a01da38b"),
            "system/lib/libcxxabi/LICENSE.TXT": (16706, "e2b35be49f7284a45b7baca8fc7b3ab7440e7902392b2528a457816b5bb2a15c"),
            "system/lib/libunwind/LICENSE.TXT": (16706, "b5efebcaca80879234098e52d1725e6d9eb8fb96a19fce625d39184b705f7b6d"),
        })

    def test_sdk_inventory_rejects_each_missing_pin_before_reading_files(self):
        for name in MODULE.SDK_FILES:
            reduced = MODULE.SDK_FILES.copy()
            del reduced[name]
            with (self.subTest(name=name), patch.object(MODULE, "SDK_FILES", reduced),
                  patch.object(MODULE, "require_file", return_value=b"fixture") as read):
                with self.assertRaisesRegex(ValueError, "SDK inventory"):
                    MODULE.sdk_notices(Path("/unused"))
                read.assert_not_called()

    def test_file_pin_rejects_changed_same_size_and_symlink(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            original = root / "original"
            original.write_bytes(b"abc")
            expected = (3, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
            self.assertEqual(MODULE.require_file(original, expected), b"abc")
            alias = root / "alias"
            alias.symlink_to(original)
            with self.assertRaises(ValueError):
                MODULE.require_file(alias, expected)
            original.write_bytes(b"abd")
            with self.assertRaises(ValueError):
                MODULE.require_file(original, expected)

    def test_transient_source_failures_have_bounded_retries_and_retain_the_terminal_error(self):
        diagnostic = b"curl: (22) The requested URL returned error: 503\n"

        def fail(args, **kwargs):
            self.assertEqual(args[args.index("--retry") + 1], "2")
            self.assertEqual(args[args.index("--retry-max-time") + 1], "10")
            self.assertNotIn("--retry-all-errors", args)
            self.assertEqual(kwargs["stderr"], subprocess.PIPE)
            raise subprocess.CalledProcessError(22, args, output=b"503", stderr=diagnostic)

        with tempfile.TemporaryDirectory() as tmp:
            evidence = Path(tmp) / "evidence"
            with patch.object(MODULE, "sdk_notices", return_value={}), patch.object(
                MODULE.subprocess, "run", side_effect=fail
            ) as run:
                with self.assertRaises(subprocess.CalledProcessError):
                    MODULE.observe("link-map", evidence)
            self.assertEqual(run.call_count, 2)
            report = json.loads((evidence / "observation.json").read_bytes())
            self.assertEqual(report["result"], "failed")
            self.assertEqual(report["transferError"], diagnostic.decode().strip())

    def test_http_503_recovers_the_exact_pinned_file_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "LICENSE"
            for response in (b"abc", b"abd"):
                def transfer(args, **kwargs):
                    self.assertIn("%{http_code}", args)
                    self.assertEqual(kwargs["stdout"], subprocess.PIPE)
                    if any(arg.startswith("https://raw.githubusercontent.com/") for arg in args):
                        path.write_bytes(b"abc")
                        raise subprocess.CalledProcessError(22, args, output=b"503")
                    self.assertIn("https://api.github.com/repos/soasme/manyan/contents/LICENSE?ref=" + MODULE.REVISION, args)
                    self.assertIn("Accept: application/vnd.github.raw+json", args)
                    self.assertFalse(path.exists())
                    path.write_bytes(response)

                with patch.object(MODULE.subprocess, "run", side_effect=transfer) as run:
                    pin = MODULE.fingerprint(b"abc")
                    if response == b"abc":
                        self.assertEqual(MODULE.download_source(path, pin), response)
                    else:
                        with self.assertRaisesRegex(ValueError, "SHA-256"):
                            MODULE.download_source(path, pin)
                    self.assertEqual(run.call_count, 2)
                path.unlink()

    def test_size_limit_discards_partial_source_and_checks_an_independent_response(self):
        name = "manyan-std.h"
        expected = MODULE.fingerprint(b"abc")
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / name
            for response in (b"abc", b"abcd", b"abd"):
                calls = []

                def fetch(args, **kwargs):
                    self.assertFalse(path.exists())
                    self.assertEqual(args[args.index("--max-filesize") + 1], "3")
                    self.assertTrue(kwargs["check"])
                    calls.append(args)
                    if len(calls) == 1:
                        path.write_bytes(b"abc")
                        raise subprocess.CalledProcessError(63, args)
                    path.write_bytes(response)

                with self.subTest(response=response), patch.object(MODULE.subprocess, "run", side_effect=fetch):
                    if response == b"abc":
                        self.assertEqual(MODULE.download_source(path, expected), response)
                    else:
                        with self.assertRaises(ValueError):
                            MODULE.download_source(path, expected)
                    self.assertEqual(len(calls), 2)
                    self.assertIn(f"https://raw.githubusercontent.com/soasme/manyan/{MODULE.REVISION}/{name}", calls[0])
                    self.assertIn(f"https://api.github.com/repos/soasme/manyan/contents/{name}?ref={MODULE.REVISION}", calls[1])
                    self.assertIn("Accept: application/vnd.github.raw+json", calls[1])
                    path.unlink()

    def test_source_does_not_retry_verification_errors_or_repeat_the_fallback(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "LICENSE"
            for error, count in ((ValueError(), 1), (subprocess.CalledProcessError(22, []), 1),
                                 (subprocess.CalledProcessError(22, [], output=b"404"), 1),
                                 (subprocess.CalledProcessError(22, [], output=b"403"), 1),
                                 (subprocess.CalledProcessError(22, [], output=b"503"), 2),
                                 (subprocess.CalledProcessError(63, []), 2)):
                with self.subTest(error=error), patch.object(MODULE, "download", side_effect=error) as fetch:
                    with self.assertRaises(type(error)):
                        MODULE.download_source(path, MODULE.SOURCE[path.name])
                    self.assertEqual(fetch.call_count, count)

    def test_same_count_substitution_changes_member_identity(self):
        self.assertEqual(MODULE.MEMBER_DIGEST, "25e0035ebb631a56ad9adc5c9430c78ae113d99ad4c4fb0c2853eb600ba75ff7")
        members = {"libc.a": {"trace": ["a.o"], "map": ["a.o"]}}
        expected = MODULE.fingerprint(b'{"libc.a":{"map":["a.o"],"trace":["a.o"]}}')[1]
        with patch.object(MODULE, "MEMBER_DIGEST", expected):
            self.assertEqual(MODULE.verify_members(members), expected)
            with self.assertRaisesRegex(ValueError, "differ"):
                MODULE.verify_members({"libc.a": {"map": ["b.o"], "trace": ["b.o"]}})

    def test_reviewed_member_counts(self):
        self.assertEqual(MODULE.MEMBER_COUNTS, {
            "libc.a": (204, 193), "libclang_rt.builtins.a": (18, 18),
            "libdlmalloc.a": (2, 2), "libemcc-legacysjlj.a": (5, 3),
            "libstubs.a": (2, 2),
        })

    def test_archive_observation_pairs_extraction_and_pre_optimization_map(self):
        trace = b"/sdk/libc.a(z.o)\n/sdk/libc.a(a.o)\n/sdk/libc.a(a.o)\n"
        link_map = b"   0  10  0 /sdk/libc.a(a.o):(.text)\n"
        with patch.object(MODULE, "MEMBER_COUNTS", {"libc.a": (2, 1)}):
            self.assertEqual(MODULE.archive_observation(trace, link_map),
                             {"libc.a": {"trace": ["a.o", "z.o"], "map": ["a.o"]}})
            for log, mapping in [
                (b"", link_map), (trace, b"not a map"),
                (trace.replace(b"z.o", b"a.o"), link_map),
                (trace, link_map.replace(b"a.o", b"b.o")),
                (trace + b"/sdk/libother.a(a.o)\n", link_map),
                (trace, link_map + b" /sdk/libother.a(a.o):(.text)\n"),
                (trace + b"/sdk/libc.a(x.o)\n", link_map),
                (trace + b"/other/libc.a(a.o)\n", link_map),
                (trace + b"/sdk/libc.a(incomplete\n", link_map),
                (trace, link_map + b"/other/libc.a(a.o):(.text)\n"),
                (trace, link_map.replace(b"/sdk/", b"/other/")),
                (trace, link_map + b"/sdk/libc.a()\n"),
            ]:
                with self.subTest(log=log, mapping=mapping), self.assertRaises(ValueError):
                    MODULE.archive_observation(log, mapping)

    def test_package_requires_members_independent_of_archive_digest(self):
        files = {"manyan.wasm": b"wasm", "manyan.mjs": b"glue", "LICENSE": b"notice"}
        product = {name: MODULE.fingerprint(files[name]) for name in ("manyan.wasm", "manyan.mjs")}
        source = {"LICENSE": MODULE.fingerprint(files["LICENSE"])}
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "fixture.tgz"
            for variant in ("positive", "duplicate", "missing", "mutated", "symlink"):
                with tarfile.open(path, "w:gz") as archive:
                    entries = list(files.items())
                    if variant == "duplicate":
                        entries.append(entries[0])
                    if variant == "missing":
                        entries.pop()
                    if variant == "mutated":
                        entries[0] = ("manyan.wasm", b"wAsm")
                    for name, body in entries:
                        member = tarfile.TarInfo("package/" + name)
                        if variant == "symlink" and name == "manyan.wasm":
                            member.type = tarfile.SYMTYPE
                            member.linkname = "../outside"
                            archive.addfile(member)
                        else:
                            member.size = len(body)
                            archive.addfile(member, io.BytesIO(body))
                # Deliberately give each mutant its own correct outer digest:
                # member validation, not only the archive pin, must reject it.
                with patch.multiple(MODULE, TARBALL=MODULE.fingerprint(path.read_bytes()),
                                    PRODUCT=product, SOURCE=source):
                    if variant == "positive":
                        self.assertEqual(MODULE.verify_tarball(path), {**product, **source})
                    else:
                        with self.assertRaises(ValueError, msg=variant):
                            MODULE.verify_tarball(path)


if __name__ == "__main__":
    unittest.main()
