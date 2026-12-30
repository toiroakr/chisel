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
    # Copied from WASM_LDFLAGS in the Makefile of Manyan 0.38.2.
    EXPORTED = (
        "_main,_malloc,_free,_manyan_explore_args,_manyan_initial,_manyan_next,"
        "_manyan_eval,_manyan_check_ir_args,_manyan_error,_manyan_error_at,_manyan_ir_new,"
        "_manyan_ir_free,_manyan_ir_error,_manyan_ir_module,_manyan_ir_extends,"
        "_manyan_ir_add,_manyan_ir_constant,_manyan_ir_variable,_manyan_ir_param,"
        "_manyan_ir_define,_manyan_ir_function_def,_manyan_ir_recursive,_manyan_ir_instance,"
        "_manyan_ir_assume,_manyan_ir_theorem,_manyan_ir_bool,_manyan_ir_int,"
        "_manyan_ir_numeral,_manyan_ir_string,_manyan_ir_name,_manyan_ir_call,"
        "_manyan_ir_through,_manyan_ir_op,_manyan_ir_lambda,_manyan_ir_bounds,"
        "_manyan_ir_bind,_manyan_ir_let,_manyan_ir_if,_manyan_ir_case,_manyan_ir_record,"
        "_manyan_ir_record_set,_manyan_ir_field,_manyan_ir_path,_manyan_ir_except,"
        "_manyan_ir_at,_manyan_ir_fairness,_manyan_ir_model_value,_manyan_ir_model,"
        "_manyan_ir_assign,_manyan_ir_replace,_manyan_ir_locate,_manyan_ir_locate_part,"
        "_manyan_ir_label,_manyan_ir_assume_prove,_manyan_ir_axiom,_manyan_ir_nested,"
        "_manyan_ir_end,_manyan_ir_assign_in,_manyan_ir_replace_in"
    )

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
        self.assertEqual(MODULE.REVISION, "dfffbf1244656137db61029758a6ca32bcaa7fd1")
        self.assertEqual(MODULE.IMAGE, "sha256:3803e37bf748ddee14d31cf712fcab09ca367fca83bbefeb78ce4c1f284e6f3f")
        self.assertEqual(MODULE.PRODUCT, {
            "manyan.wasm": (2537099, "15207f9710508b533dbcc307b610935751906eb7a27668a7ace5da051a67d49c"),
            "manyan.mjs": (76443, "7667647de2f56588bc34aa5cebdb6a9f2a819f2ca074fcf3b4c5da9e17ae20af"),
        })
        baseline = MODULE.compiler_args("baseline", Path("/tmp/map"))
        traced = MODULE.compiler_args("link-map", Path("/tmp/map"))
        self.assertEqual(baseline, ["/emsdk/upstream/emscripten/emcc", "-O3", "-std=c11",
            "-sSUPPORT_LONGJMP=wasm", "-fwasm-exceptions",
            "-sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=0,--flexible-inline-max-function-size=0",
            "-sMODULARIZE", "-sEXPORT_ES6", "-sENVIRONMENT=web,worker,node", "-sINVOKE_RUN=0",
            "-sEXIT_RUNTIME", "-sALLOW_MEMORY_GROWTH", "-sMAXIMUM_MEMORY=4GB",
            "-sSTACK_SIZE=64MB", "-sINITIAL_MEMORY=128MB", "-sFORCE_FILESYSTEM",
            "-sEXPORTED_RUNTIME_METHODS=callMain,FS,HEAPU8,HEAPU32,UTF8ToString,stringToNewUTF8",
            "-sEXPORTED_FUNCTIONS=" + self.EXPORTED,
            "manyan-cli.c", "manyan.c", "manyan-std.c", "-o", "javascript/manyan.mjs"])
        self.assertEqual(traced, baseline[:-5] + ["-Wl,--trace", "-Wl,-Map=/tmp/map"] + baseline[-5:])
        with self.assertRaises(ValueError):
            MODULE.compiler_args("unknown", Path("/tmp/map"))

    def test_reviewed_source_archive_and_sdk_inputs(self):
        self.assertEqual(MODULE.SDK_REVISION, "777e6e5db7b4990bcaeb1b9998ed642cc84e6629")
        self.assertEqual(MODULE.TARBALL, (828223, "00870d0cb8de4b88ffe95016f8404025f814a97c7f685a366db8c74afb63080b"))
        self.assertEqual(MODULE.SOURCE, {
            "LICENSE": (1063, "f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68"),
            "manyan-cli.c": (171370, "b667c81a97200bbec262bc529c6e066edbf4b94b5d268ea2f776e85b3c834496"),
            "manyan-std.c": (120077, "95f4e9da89bdc172de9ba9f1a6590ab487ca84d288c4fb537c9afab980870722"),
            "manyan-std.h": (886, "4b89ef930c580b49303b9d1b868c7df3d0e54e41139d8eae6703dc19c4f3446a"),
            "manyan.c": (2577885, "f4454f60840206dc4b58d713f5a5d185f6c2c623f5017c5d6e19487cd2fc3f44"),
            "manyan.h": (28916, "6e0f7d8d57940ac1e409a4d7e15c7bd0143ba31e5af90b8587f21d622471f22e"),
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
        self.assertEqual(MODULE.MEMBER_DIGEST, "fd2b16f561c67ad312788c66917004b5a44bd69497cd771c4692c920093a9479")
        members = {"libc.a": {"trace": ["a.o"], "map": ["a.o"]}}
        expected = MODULE.fingerprint(b'{"libc.a":{"map":["a.o"],"trace":["a.o"]}}')[1]
        with patch.object(MODULE, "MEMBER_DIGEST", expected):
            self.assertEqual(MODULE.verify_members(members), expected)
            with self.assertRaisesRegex(ValueError, "differ"):
                MODULE.verify_members({"libc.a": {"map": ["b.o"], "trace": ["b.o"]}})

    def test_reviewed_member_counts(self):
        self.assertEqual(MODULE.MEMBER_COUNTS, {
            "libc.a": (214, 203), "libclang_rt.builtins.a": (18, 18),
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
