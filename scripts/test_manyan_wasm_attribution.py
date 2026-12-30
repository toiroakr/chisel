"""Unit regressions for the selected-object attribution audit."""
import importlib.util
import io
import hashlib
import tarfile
import copy
import json
from pathlib import Path
import tempfile
import subprocess
import sys
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("audit", Path(__file__).with_name("verify-manyan-wasm-attribution.py"))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

observe_spec = importlib.util.spec_from_file_location("observe", Path(__file__).with_name("observe-manyan-wasm.py"))
observe = importlib.util.module_from_spec(observe_spec)
observe_spec.loader.exec_module(observe)

def ar_entry(name, data):
    fields = [name.encode().ljust(16), b"0".ljust(12), b"0".ljust(6),
              b"0".ljust(6), b"644".ljust(8), str(len(data)).encode().ljust(10)]
    return b"".join(fields) + b"`\n" + data + (b"\n" if len(data) % 2 else b"")

# Independent literal selection from run 51531212666, raw map artifact
# 17745368708 (SHA-256 50efb7624ba915f37b28b786a63fb3ba5495fdb484501e75bd96d2b612078c3b).
# Not derived from the production inventory or its digest. Manyan 0.38.2 also
# selects atoll, emscripten_memmove, ferror, getc, getcwd, log10, readlink,
# realpath, sscanf and vsscanf, read off its link map with the same SDK image.
EXPECTED_TRACE_MEMBERS = {
    'libc.a': (
        '_Exit__1.o',
        '__cos.o',
        '__environ.o',
        '__errno_location.o',
        '__fdopen.o',
        '__fmodeflags.o',
        '__fpclassifyl.o',
        '__lockfile.o',
        '__math_divzero.o',
        '__math_invalid.o',
        '__math_oflow.o',
        '__math_uflow.o',
        '__math_xflow.o',
        '__month_to_secs.o',
        '__overflow.o',
        '__rem_pio2.o',
        '__rem_pio2_large.o',
        '__sin.o',
        '__stdio_close.o',
        '__stdio_exit.o',
        '__stdio_read.o',
        '__stdio_seek.o',
        '__stdio_write.o',
        '__tm_to_secs.o',
        '__toread.o',
        '__towrite.o',
        '__tz.o',
        '__uflow.o',
        '__year_to_secs.o',
        '_exit.o',
        'abort.o',
        'access.o',
        'atexit.o',
        'atoi.o',
        'atol.o',
        'atoll.o',
        'bsearch.o',
        'clock.o',
        'clock_gettime.o',
        'close.o',
        'copysignl.o',
        'cos.o',
        'default_attr.o',
        'dlerror.o',
        'dup.o',
        'dup2.o',
        'emscripten_get_heap_size.o',
        'emscripten_memcpy.o',
        'emscripten_memmove.o',
        'emscripten_memset.o',
        'emscripten_mmap.o',
        'emscripten_time.o',
        'emscripten_yield_stub.o',
        'execvp.o',
        'exp.o',
        'exp_data.o',
        'fabsl.o',
        'fclose.o',
        'fcntl.o',
        'ferror.o',
        'fflush.o',
        'fileno.o',
        'floatscan.o',
        'floor.o',
        'fmodl.o',
        'fopen.o',
        'fprintf.o',
        'fputc.o',
        'fputs.o',
        'fread.o',
        'frexp.o',
        'fscanf.o',
        'fseek.o',
        'fstatat.o',
        'ftell.o',
        'ftruncate.o',
        'fwrite.o',
        'getc.o',
        'getchar.o',
        'getcwd.o',
        'getdelim.o',
        'getenv.o',
        'getline.o',
        'getpid.o',
        'internal.o',
        'intscan.o',
        'isalnum.o',
        'isblank.o',
        'iswalnum.o',
        'iswalpha.o',
        'iswblank.o',
        'iswcntrl.o',
        'iswctype.o',
        'iswgraph.o',
        'iswlower.o',
        'iswprint.o',
        'iswpunct.o',
        'iswspace.o',
        'iswupper.o',
        'iswxdigit.o',
        'isxdigit.o',
        'langinfo.o',
        'lgamma.o',
        'lgamma_r.o',
        'libc.o',
        'library_pthread_stub.o',
        'llround.o',
        'localtime.o',
        'log.o',
        'log10.o',
        'log_data.o',
        'lseek.o',
        'madvise.o',
        'mbrtowc.o',
        'mbsinit.o',
        'mbtowc.o',
        'memchr.o',
        'memcmp.o',
        'memrchr.o',
        'mkdir.o',
        'mktime.o',
        'mmap.o',
        'munmap.o',
        'ofl.o',
        'ofl_add.o',
        'open.o',
        'open_memstream.o',
        'pipe.o',
        'poll.o',
        'printf.o',
        'pthread_self.o',
        'pthread_self_stub.o',
        'pthread_sigmask.o',
        'putchar.o',
        'putenv.o',
        'puts.o',
        'qsort.o',
        'qsort_nr.o',
        'raise.o',
        'read.o',
        'readlink.o',
        'realpath.o',
        'regcomp.o',
        'regexec.o',
        'remove.o',
        'rename.o',
        'rmdir.o',
        'round.o',
        'scalbn.o',
        'scalbnl.o',
        'sched_yield.o',
        'setenv.o',
        'shgetc.o',
        'sigaction.o',
        'sigaddset.o',
        'sigandset.o',
        'sigdelset.o',
        'sigismember.o',
        'signal.o',
        'signgam.o',
        'sigorset.o',
        'sin.o',
        'snprintf.o',
        'sprintf.o',
        'sscanf.o',
        'stat.o',
        'stderr.o',
        'stdin.o',
        'stdout.o',
        'stpcpy.o',
        'strcasecmp.o',
        'strcat.o',
        'strchr.o',
        'strchrnul.o',
        'strcmp.o',
        'strcpy.o',
        'strcspn.o',
        'strdup.o',
        'strerror.o',
        'strftime.o',
        'strlen.o',
        'strncasecmp.o',
        'strncmp.o',
        'strnlen.o',
        'strpbrk.o',
        'strrchr.o',
        'strspn.o',
        'strstr.o',
        'strtod.o',
        'strtok.o',
        'strtol.o',
        'syscall_ret.o',
        'sysconf.o',
        'tolower.o',
        'toupper.o',
        'towctrans.o',
        'tre-mem.o',
        'truncate.o',
        'unlink.o',
        'unsetenv.o',
        'uselocale.o',
        'vfprintf.o',
        'vfscanf.o',
        'vprintf.o',
        'vsnprintf.o',
        'vsprintf.o',
        'vsscanf.o',
        'waitpid.o',
        'wasi-helpers.o',
        'wcrtomb.o',
        'wcschr.o',
        'wcslen.o',
        'wctomb.o',
        'write.o',
    ),
    'libclang_rt.builtins.a': (
        'addtf3.o',
        'ashlti3.o',
        'comparetf2.o',
        'divtf3.o',
        'divti3.o',
        'extenddftf2.o',
        'extendsftf2.o',
        'floatsitf.o',
        'floatunsitf.o',
        'fp_mode.o',
        'lshrti3.o',
        'modti3.o',
        'multf3.o',
        'multi3.o',
        'subtf3.o',
        'trunctfdf2.o',
        'trunctfsf2.o',
        'udivmodti4.o',
    ),
    'libdlmalloc.a': (
        'dlmalloc.o',
        'sbrk.o',
    ),
    'libemcc-legacysjlj.a': (
        '__c_longjmp.o',
        '__trap.o',
        'emscripten_setjmp.o',
        'stack_limits.o',
        'stack_ops.o',
    ),
    'libstubs.a': (
        'emscripten_libc_stubs.o',
        'emscripten_syscall_stubs.o',
    ),
}
EXPECTED_MAP_OMISSIONS = {
    'libc.a': ('__stdio_exit.o', 'dlerror.o', 'pthread_self.o', 'pthread_sigmask.o', 'raise.o', 'sigaddset.o', 'sigandset.o', 'sigdelset.o', 'sigismember.o', 'sigorset.o', 'unsetenv.o',),
    'libemcc-legacysjlj.a': ('__c_longjmp.o', 'stack_limits.o',),
}

def expected_linker_evidence():
    prefix = b"/emsdk/upstream/emscripten/cache/sysroot/lib/wasm32-emscripten/"
    traced = {(archive, name) for archive, names in EXPECTED_TRACE_MEMBERS.items() for name in names}
    omitted = {(archive, name) for archive, names in EXPECTED_MAP_OMISSIONS.items() for name in names}
    mapped = traced - omitted
    def line(pair):
        archive, name = pair
        return prefix + archive.encode() + b"(" + name.encode() + b")"
    return traced, mapped, b"\n".join(map(line, sorted(traced))), b"\n".join(map(line, sorted(mapped)))

class UpstreamSourceTests(unittest.TestCase):
    def test_exact_reviewed_paths_and_pins(self):
        root = Path(__file__).resolve().parents[1]
        members, headers, js, _ = audit.checked_inventory(root / "docs/audit")
        pins = audit.upstream_files(members, headers, js)
        self.assertEqual(len(pins), 366)
        self.assertEqual(sum(size for size, _ in pins.values()), 1645870)
        encoded = json.dumps(pins, sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(hashlib.sha256(encoded).hexdigest(),
                         "5798014937317fcb02059608e601f6e109b14d4787f1c0e4fa391399d0c92b31")
        self.assertEqual(audit.UPSTREAM_ARCHIVE, observe.UPSTREAM_ARCHIVE)
        self.assertEqual(audit.SDK_REVISION, observe.SDK_REVISION)
        self.assertEqual(audit.fingerprint((audit.SDK_REVISION + "\n").encode()),
                         audit.SDK_FILES["emscripten-revision.txt"])

    def test_overlapping_source_paths_must_agree(self):
        row = {"path": "system/lib/a.h", "size": 1, "sha256": "a" * 64}
        other = dict(row, path="cache/sysroot/a.h", byteMatchingSourcePaths=[row["path"]])
        audit.upstream_files([], [row, other], [])
        other["size"] = 2
        with self.assertRaises(ValueError):
            audit.upstream_files([], [row, other], [])

    def test_pinned_archive_requires_exactly_one_regular_match_per_path(self):
        prefix = "emscripten-" + observe.SDK_REVISION + "/"
        pins = {"dir/file.c": audit.fingerprint(b"abc")}
        entry = (prefix + "dir/file.c", b"abc")
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "sdk.tar.gz"
            for case in [[entry], [], [entry, entry], [("other/dir/file.c", b"abc")],
                         [(entry[0], b"bad")], [(entry[0], b"abcd")], [(entry[0], None)]]:
                with tarfile.open(archive, "w:gz") as output:
                    for path, content in case:
                        info = tarfile.TarInfo(path)
                        if content is None:
                            info.type = tarfile.SYMTYPE
                            info.linkname = "other"
                        info.size = len(content or b"")
                        output.addfile(info, io.BytesIO(content or b""))
                with self.subTest(case=case), patch.object(audit, "UPSTREAM_ARCHIVE",
                                                            audit.fingerprint(archive.read_bytes())):
                    if case == [entry]:
                        audit.verify_upstream(archive, pins)
                        archive.write_bytes(archive.read_bytes() + b"!")
                    with self.assertRaises(ValueError):
                        audit.verify_upstream(archive, pins)
            self.assertEqual(list(Path(tmp).iterdir()), [archive])


class NoticeAttributionTests(unittest.TestCase):
    def test_exact_groups_and_independent_path_bindings(self):
        raw = audit.NOTICE_PATH.read_bytes()
        blocks = audit.attribution_blocks(raw)
        self.assertEqual(len(blocks), 120)
        self.assertEqual(len(set(blocks.values())), 90)
        first = b"/emsdk/upstream/lib/clang/24/include/__stdarg___gnuc_va_list.h"
        other = b"/emsdk/upstream/lib/clang/24/include/__stdarg___va_copy.h"
        self.assertTrue(blocks[first.decode()].startswith(b"/*===---- __stdarg___gnuc_va_list.h "))
        self.assertIn(b"Doug Lea", blocks["system/lib/dlmalloc.c"])
        for case in (
            raw.replace(first, other),
            raw.replace(first, b"SWAP").replace(other, first).replace(b"SWAP", other),
            raw.replace(first, first + b"\n  " + first),
            raw.replace(first, first + b".bak"),
            raw.replace(b"370 bytes; paths:", b"369 bytes; paths:", 1),
            raw.replace(b"/*===---- __stdarg___gnuc_va_list", b"/*===---- __stdarg___gnuc_va_lists", 1),
            raw[:raw.rindex(b"\n\nSHA256 ")] + b"\n",
            raw + b"unreviewed\n",
        ):
            with self.assertRaises(ValueError):
                audit.attribution_blocks(case)

    def test_each_named_file_must_contain_the_block(self):
        sources = {"a": b"/* shared */", "b": b"start /* shared */", "c": b"unrelated"}
        blocks = {"a": b"/* shared */", "b": b"/* shared */"}
        audit.verify_attribution_blocks(blocks, sources)
        for changed in ({"a": sources["a"]}, {**sources, "b": b"/* changed */"}):
            with self.assertRaisesRegex(ValueError, r"^Attribution absent from observed source: b\Z"):
                audit.verify_attribution_blocks(blocks, changed)


class ClangHeaderTests(unittest.TestCase):
    def setUp(self):
        repo = Path(__file__).resolve().parents[1]
        self.headers = audit.checked_inventory(repo / "docs/audit")[1]

    def test_resource_headers_are_fetched_from_one_pinned_revision(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(observe, "download") as fetch:
            observe.verify_llvm_headers(Path(tmp), self.headers)
            self.assertEqual(fetch.call_count, 19)
            expected = {Path(row["path"]).name: (row["size"], row["sha256"])
                        for row in self.headers if row["path"].startswith("/emsdk/upstream/lib/clang/24/include/")}
            self.assertEqual(sum(size for size, _ in expected.values()), 57742)
            self.assertEqual({call.args[1].name: call.args[2] for call in fetch.call_args_list}, expected)
            for call in fetch.call_args_list:
                url, path, pin = call.args
                self.assertEqual(url, "https://raw.githubusercontent.com/llvm/llvm-project/"
                                 "84ba7b37f02df5a5567e31a1bcfa0f607e578f12/clang/lib/Headers/" + path.name)
                self.assertEqual(path.parent.parent, Path(tmp))

    def test_changed_resource_inventory_fails_before_download(self):
        first = next(row for row in self.headers if row["path"].endswith("/__stdarg___va_copy.h"))
        for rows in ([row for row in self.headers if row != first], self.headers + [first],
                     [{**row, "sha256": "0" * 64} if row == first else row for row in self.headers],
                     [{**row, "path": row["path"] + "/../x.h"} if row == first else row for row in self.headers]):
            with tempfile.TemporaryDirectory() as tmp, patch.object(observe, "download") as fetch:
                with self.assertRaisesRegex(ValueError, "Clang"):
                    observe.verify_llvm_headers(Path(tmp), rows)
                fetch.assert_not_called()

    def test_one_bad_resource_header_fails_the_observation(self):
        def mismatch(url, path, pin):
            if path.name == "stdint.h":
                raise ValueError("Unexpected SHA-256")
        with tempfile.TemporaryDirectory() as tmp, patch.object(observe, "download", side_effect=mismatch):
            with self.assertRaisesRegex(ValueError, "Unexpected SHA-256"):
                observe.verify_llvm_headers(Path(tmp), self.headers)


class AuditTests(unittest.TestCase):
    def test_attribution_command_and_failure_diagnostics(self):
        repo = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work, evidence = root / "work", root / "evidence"
            work.mkdir()
            evidence.mkdir()
            # The verifier resolves paths even when TMPDIR uses a symlink (macOS /var).
            resolved = root.resolve()
            expected = [sys.executable, str(repo / "scripts/verify-manyan-wasm-attribution.py"),
                        "--emsdk", "/emsdk", "--manyan", str(resolved / "work"),
                        "--upstream", str(resolved / "work/emscripten.tar.gz"),
                        "--inventory", str(repo / "docs/audit"),
                        "--notice", str(repo / "licenses/emscripten-7.0.0-manyan-wasm.txt"),
                        "--trace", str(resolved / "evidence/compiler.log"),
                        "--link-map", str(resolved / "evidence/link.map"),
                        "--glue", str(resolved / "work/javascript/manyan.mjs")]
            def fake(args, *, stdout, stderr, timeout, check):
                self.assertEqual(args, expected)
                self.assertEqual(stderr, subprocess.STDOUT)
                self.assertEqual(timeout, 300)
                self.assertTrue(check)
                stdout.write(b"diagnostic")
            with (patch.object(observe, "download") as fetch,
                  patch.object(observe.subprocess, "run", side_effect=fake),
                  patch.object(observe, "verify_llvm_headers") as llvm):
                observe.verify_attribution(work, evidence)
            llvm.assert_called_once_with(work, audit.checked_inventory(repo / "docs/audit")[1])
            log = fetch.call_args.kwargs["stderr"]
            self.assertEqual(Path(log.name), evidence / "attribution.log")
            fetch.assert_called_once_with(
                "https://codeload.github.com/emscripten-core/emscripten/tar.gz/" + observe.SDK_REVISION,
                work / "emscripten.tar.gz", audit.UPSTREAM_ARCHIVE, stderr=log)
            self.assertIn(b"19 Clang resource headers", (evidence / "attribution.log").read_bytes())
            with (patch.object(observe, "download"),
                  patch.object(observe.subprocess, "run", side_effect=fake),
                  patch.object(observe, "verify_llvm_headers", side_effect=ValueError("LLVM mismatch"))):
                with self.assertRaisesRegex(ValueError, "LLVM mismatch"):
                    observe.verify_attribution(work, evidence)
            self.assertEqual((evidence / "attribution.log").read_bytes(), b"diagnostic")

            def failed(*args, **kwargs):
                fake(*args, **kwargs)
                raise subprocess.CalledProcessError(1, args[0])
            with patch.object(observe, "download"), patch.object(observe.subprocess, "run", side_effect=failed):
                with self.assertRaises(subprocess.CalledProcessError):
                    observe.verify_attribution(work, evidence)
            self.assertEqual((evidence / "attribution.log").read_bytes(), b"diagnostic")

    def test_archive_transfer_failure_keeps_curl_diagnostic_and_stops_verification(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def fail(args, *, stderr=None, **kwargs):
                self.assertEqual(args[0], "curl")
                if stderr is not None:
                    stderr.write(b"curl: (22) HTTP 503\n")
                raise subprocess.CalledProcessError(22, args)

            with patch.object(observe.subprocess, "run", side_effect=fail) as run:
                with self.assertRaises(subprocess.CalledProcessError):
                    observe.verify_attribution(root, root)
            run.assert_called_once()
            self.assertEqual((root / "attribution.log").read_bytes(), b"curl: (22) HTTP 503\n")

    def test_link_map_success_requires_attribution_and_preserves_failure(self):
        # Exercise the orchestration, using synthetic compiled bytes and the
        # full reviewed member lists. No compiler or generated code is run.
        repo = Path(__file__).resolve().parents[1]
        rows, _, _, _ = audit.checked_inventory(repo / "docs/audit")
        traced, mapped, trace, link_map = expected_linker_evidence()
        self.assertEqual(len(traced), 241)
        self.assertEqual(len(mapped), 228)
        self.assertEqual({(r["archive"], r["member"]) for r in rows}, traced)
        self.assertEqual({(r["archive"], r["member"]) for r in rows if r["mapObserved"]}, mapped)
        self.assertEqual(audit.traced_members(trace), traced)
        self.assertEqual(audit.traced_members(link_map), mapped)
        products = {"manyan.wasm": b"synthetic WASM", "manyan.mjs": b"synthetic glue"}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for variant, fail in (("baseline", False), ("link-map", False), ("link-map", True)):
                evidence = root / (variant + str(fail))
                def compile_fixture(args, *, cwd, stdout, stderr, timeout):
                    for product, data in products.items():
                        (cwd / "javascript" / product).write_bytes(data)
                    if variant == "link-map":
                        stdout.write(trace)
                        (evidence / "link.map").write_bytes(link_map)
                    return subprocess.CompletedProcess(args, 0)
                def attribution_fixture(work, target):
                    self.assertTrue((work / "javascript/manyan.mjs").is_file())
                    self.assertEqual(target, evidence)
                    (evidence / "attribution.log").write_bytes(b"fixture diagnostic")
                    if fail:
                        raise subprocess.CalledProcessError(1, "fixture")
                with (patch.object(observe, "sdk_notices", return_value={}),
                      patch.object(observe, "download"),
                      patch.object(observe, "verify_tarball", return_value={}),
                      patch.object(observe, "PRODUCT", {k: audit.fingerprint(v) for k,v in products.items()}),
                      patch.object(observe.subprocess, "run", side_effect=compile_fixture),
                      patch.object(observe, "verify_attribution", side_effect=attribution_fixture) as verifier):
                    if fail:
                        with self.assertRaises(subprocess.CalledProcessError):
                            observe.observe(variant, evidence)
                    else:
                        observe.observe(variant, evidence)
                    self.assertEqual(verifier.call_count, int(variant == "link-map"))
                report = json.loads((evidence / "observation.json").read_text())
                self.assertEqual(report["result"], "failed" if fail else "exact-match")
                if variant == "link-map" and not fail:
                    self.assertEqual(report["attribution"], "exact-observed-attribution")
                    self.assertEqual(report["emscriptenSourceArchive"], list(audit.UPSTREAM_ARCHIVE))
                else:
                    self.assertNotIn("attribution", report)
                    self.assertNotIn("emscriptenSourceArchive", report)
                if fail:
                    self.assertEqual((evidence / "attribution.log").read_bytes(), b"fixture diagnostic")

    def test_header_inventory_rejects_unverified_source_claims(self):
        root = Path(__file__).resolve().parents[1] / "docs/audit"
        _, headers, _, _ = audit.checked_inventory(root)
        self.assertEqual(len(headers), 138)
        self.assertEqual(sum("byteMatchingSourcePaths" in row for row in headers), 52)
        for claim, value in (("llvmSourcePath", "clang/lib/Headers/stdarg.h"),
                             ("llvmSourceHashMatches", True), ("upstreamSourceHashMatches", True)):
            wrong = copy.deepcopy(headers)
            wrong[0][claim] = value
            with self.subTest(claim=claim), self.assertRaisesRegex(ValueError, "unverified"):
                audit.checked_headers(wrong)
        wrong = copy.deepcopy(headers)
        wrong[-1]["path"] = wrong[0]["path"]
        with self.assertRaises(ValueError):
            audit.checked_headers(wrong)

    def test_header_inventory_rejects_malformed_optional_claims(self):
        root = Path(__file__).resolve().parents[1] / "docs/audit"
        _, headers, _, _ = audit.checked_inventory(root)
        self.assertEqual(len(audit.checked_headers(headers)), 138)
        for key, value in (
            ("actualObjectLineTable", 1), ("actualObjectNonzeroLine", "true"),
            ("actualObjectNonzeroLine", None),
            ("directDependencyUnits", "manyan.c"), ("directDependencyUnits", []),
            ("directDependencyUnits", ["manyan.c", 1]),
            ("directDependencyUnits", ["manyan.c", "manyan.c"]),
            ("directDependencyUnits", ["unreviewed.c"]),
            ("byteMatchingSourcePaths", "system/include/stdio.h"),
            ("byteMatchingSourcePaths", [None]),
            ("byteMatchingSourcePaths", [""]),
            ("byteMatchingSourcePaths", ["a.h", "a.h"]),
        ):
            with self.subTest(key=key, value=value):
                mutated = copy.deepcopy(headers)
                mutated[0][key] = value
                with self.assertRaises(ValueError):
                    audit.checked_headers(mutated)

    def test_packaged_notice_exact_bytes_and_negative_cases(self):
        self.assertEqual(audit.NOTICE_PIN, (
            151533, "4e1e8fdeb479d109ecafe7eb141a4bc731643043be8c2d3107d1aeff978b5431"))
        repo = Path(__file__).resolve().parents[1]
        inventory = repo / "docs/audit"
        notice = repo / "licenses/emscripten-7.0.0-manyan-wasm.txt"
        raw = notice.read_bytes()
        self.assertEqual(audit.checked_inventory(inventory, notice)[3], raw)
        with tempfile.TemporaryDirectory() as d:
            fixture = Path(d) / "notice.txt"
            with self.assertRaises(ValueError):
                audit.checked_inventory(inventory, fixture)
            fixture.write_bytes(bytes([raw[0] ^ 1]) + raw[1:])
            with self.assertRaises(ValueError):
                audit.checked_inventory(inventory, fixture)
            fixture.unlink()
            fixture.symlink_to(notice)
            with self.assertRaises(ValueError):
                audit.checked_inventory(inventory, fixture)

    def test_ar_names_and_exact_member_bytes(self):
        data = b"!<arch>\n" + ar_entry("//", b"long_member_name.o/\n") + ar_entry("/0", b"abc") + ar_entry("b.o/", b"xyz0")
        self.assertEqual(audit.ar_members(data), {"long_member_name.o": b"abc", "b.o": b"xyz0"})

    def test_ar_rejects_duplicate_truncated_and_mid_name(self):
        for body in (
            ar_entry("a.o/", b"one") + ar_entry("a.o/", b"two"),
            ar_entry("a.o/", b"x")[:-1],
            ar_entry("//", b"long_member_name.o/\n") + ar_entry("/1", b"abc"),
            ar_entry("../a.o/", b"123"),
        ):
            with self.subTest(body=body), self.assertRaises(ValueError):
                audit.ar_members(b"!<arch>\n" + body)

    def test_trace_requires_exact_archive_origin_and_valid_member(self):
        prefix = b"/emsdk/upstream/emscripten/cache/sysroot/lib/wasm32-emscripten/"
        good = prefix + b"libc.a(a.o)"
        self.assertEqual(audit.traced_members(good + b"\n" + good), {("libc.a", "a.o")})
        for wrong in (b"/tmp/libc.a(a.o)", prefix+b"unknown.a(a.o)", prefix+b"libc.a(../a.o)", prefix+b"libc.a(a.o"):
            with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                audit.traced_members(wrong)

    def test_exact_inventory_selected_member_mutation(self):
        rows, _, _, _ = audit.checked_inventory(Path(__file__).parents[1]/"docs/audit")
        traced, mapped, trace, link_map = expected_linker_evidence()
        self.assertEqual(audit.verify_members(rows, trace, link_map), traced)
        self.assertEqual(len(mapped), 228)
        first = trace.splitlines()[0]
        changed = first[:first.index(b"(")] + b"(forged.o)"
        with self.assertRaises(ValueError):
            audit.verify_members(rows, trace.replace(first, changed, 1), link_map)
        wrong_rows = [dict(r) for r in rows]
        wrong_rows[0]["member"] = "forged.o"
        with self.assertRaises(ValueError):
            audit.verify_members(wrong_rows, trace, link_map)

    def test_dwarf_compile_unit_and_nonzero_line_reference(self):
        fixture = '''0x0000000b: DW_TAG_compile_unit
              DW_AT_producer ("clang")
              DW_AT_name ("/emsdk/emscripten/system/lib/a.c")
              DW_AT_comp_dir ("/emsdk/emscripten")

0x00000026:   DW_TAG_subprogram
                DW_AT_name ("not a compile unit")

debug_line[0x00000000]
include_directories[  1] = "system/lib"
file_names[  1]:
           name: "a.c"
      dir_index: 1
file_names[  2]:
           name: "b.h"
      dir_index: 1
file_names[  3]:
           name: "decl.h"
      dir_index: 1
0x0000000000000003      2      1      1   0             0       0  is_stmt
0x0000000000000004      5      1      2   0             0       0  is_stmt
0x0000000000000005      0      0      3   0             0       0
'''
        units, files = audit.parse_dwarf(fixture)
        self.assertEqual(units,["system/lib/a.c"])
        self.assertEqual(files,[["system/lib/a.c",True],["system/lib/b.h", True],["system/lib/decl.h",False]])
        with self.assertRaises(ValueError):
            audit.parse_dwarf(fixture.replace("dir_index: 1","dir_index: 9",1))

    def test_pinned_bytes_and_strict_json(self):
        for data in (b'{"x":1,"x":2}', b'{"x":NaN}'):
            with self.assertRaises(ValueError):
                audit.strict_json(data)
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/"x"
            p.write_bytes(b"original")
            self.assertEqual(audit.checked_file(p,audit.fingerprint(b"original")),b"original")
            with self.assertRaises(ValueError):
                audit.checked_file(p,audit.fingerprint(b"mutated!"))
            (Path(d)/"alias").symlink_to(p)
            with self.assertRaises(ValueError):
                audit.safe_path(Path(d),"alias")
            with self.assertRaises(ValueError):
                audit.safe_path(Path(d),"../x")

if __name__=="__main__":
    unittest.main()
