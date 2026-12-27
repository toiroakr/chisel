import importlib.util
import struct
import unittest
from unittest.mock import patch
from pathlib import Path

spec = importlib.util.spec_from_file_location("audit", Path(__file__).with_name("observe-manyan-linux-runtime.py"))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class DataTests(unittest.TestCase):
    def test_x86_assembly_credits_include_direct_and_indirect_inputs(self):
        self.assertEqual(len(audit.X86_UNITS), 22)
        self.assertEqual(len(audit.X86_INPUTS), 37)
        self.assertEqual(len(audit.X86_NOTICES), 20)
        self.assertTrue(audit.X86_NOTICES <= audit.GLIBC_SINGLE_NOTICES)
        self.assertIn(audit.X86_ROOT + "multiarch/strrchr-evex-base.S", audit.X86_NOTICES)
        self.assertIn(audit.X86_ROOT + "sysdep.h", audit.X86_NOTICES)
        self.assertNotIn(audit.X86_ROOT + "multiarch/wmemchr-evex.S", audit.X86_NOTICES)

    def test_x86_assembly_requires_the_same_nonrelocated_function_three_times(self):
        code = bytes(range(32))
        other = code[::-1]
        key = ("STT_FUNC", "__memchr_avx2", len(code))
        row = (key, None, code, False)
        obj = ("libc.a", "memchr-avx2.o", None, code, False)
        linked = (None, code)

        def check(rows, archive, executable):
            return audit.check_x86_unit("memchr-avx2", rows, {key: archive}, {key: executable})

        self.assertEqual(check([row], [obj], [linked]), code)
        for invalid in ([], [row, row], [(key, None, code, True)], [(key, None, other, False)],
                        [(("STT_FUNC", "__wmemchr_avx2", len(code)), None, code, False)]):
            with self.assertRaises(ValueError):
                check(invalid, [obj], [linked])
        for invalid in ([], [obj, obj], [("libm.a", *obj[1:])], [("libc.a", "x.o", *obj[2:])],
                        [(*obj[:3], other, False)], [(*obj[:4], True)]):
            with self.assertRaises(ValueError):
                check([row], invalid, [linked])
        for invalid in ([], [linked, linked], [(None, other)]):
            with self.assertRaises(ValueError):
                check([row], [obj], invalid)

    def test_linked_libc_credits_require_code_in_the_correct_archive(self):
        self.assertEqual(len(audit.LINKED_LIBC_NOTICES), 164)
        self.assertEqual(len(audit.LINUX_SYSTEM_NOTICES), 40)
        self.assertEqual(len(audit.LINUX_SYSTEM_VARIANTS), 7)
        self.assertTrue(audit.LINUX_SYSTEM_VARIANTS <= audit.GLIBC_SINGLE_NOTICES)
        self.assertIn("glibc-2.39/sysdeps/unix/sysv/linux/x86/time.c", audit.LINUX_SYSTEM_VARIANTS)
        self.assertIn("glibc-2.39/sysdeps/posix/getcwd.c", audit.LINUX_SYSTEM_VARIANTS)
        paths = audit.LINKED_LIBC_NOTICES | audit.LINUX_SYSTEM_NOTICES
        self.assertEqual(len({Path(path).stem for path in paths}), 204)
        self.assertFalse({Path(path).stem for path in paths} & audit.SYSCALL_BRANCHES.keys())
        self.assertIn("glibc-2.39/intl/finddomain.c", paths)
        self.assertIn("glibc-2.39/libio/iofclose.c", paths)
        self.assertIn("glibc-2.39/nptl/pthread_key_create.c", paths)
        self.assertTrue(paths <= audit.GLIBC_SINGLE_NOTICES)
        rows = [{"archive": "lib/libc.a", "member": Path(name).stem + ".o"} for name in sorted(paths)]
        audit.check_linked_libc(rows + [rows[0]])
        for name in audit.LINUX_SYSTEM_NOTICES:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Missing linked libc"):
                audit.check_linked_libc([r for r in rows if r["member"] != Path(name).stem + ".o"])
        for alternative in ([], [dict(rows[0], archive="lib/libm.a")], [dict(rows[0], member="other.o")]):
            with self.assertRaisesRegex(ValueError, "Missing linked libc"):
                audit.check_linked_libc(rows[1:] + alternative)

    def test_source_preamble_keeps_the_original_leading_space(self):
        notice = b" /* Copyright (C) 2024 GNU Lesser General Public License <https://www.gnu.org/licenses/> */"
        self.assertEqual(audit.glibc_notice(notice + b"\n#include <stdio.h>"), notice)
        with self.assertRaises(ValueError):
            audit.glibc_notice(b"no notice" + notice)

    def test_zstd_reads_the_complete_package_from_a_seekable_input(self):
        payload = bytes(range(256)) * 2048

        def decompress(command, *, stdin, timeout):
            self.assertEqual(command, ["zstd", "-d", "-c"])
            self.assertGreater(timeout, 0)
            self.assertTrue(stdin.seekable())
            self.assertEqual(stdin.read(), payload)
            return bytes(10240)

        with patch.object(audit, "ar_members", return_value=[("data.tar.zst", payload)]), \
                patch.object(audit.subprocess, "check_output", side_effect=decompress) as run:
            self.assertEqual(list(audit.package_members(b"package")), [])
            run.assert_called_once()
            self.assertTrue(run.call_args.kwargs["stdin"].closed)

    def test_glibc_series_preserves_all_notice_blocks_in_order(self):
        first = b"/* A */\n/* B */\n"
        name = "glibc-2.39/net/sample.c"
        files = {name: first + b"int a;\n"}
        notices = {name: first.rstrip()}
        patch = (b"--- a/net/sample.c\n+++ b/net/sample.c\n@@ -1,3 +1,3 @@\n"
                 b" /* A */\n /* B */\n-int a;\n+int b;\n")
        other = patch.replace(b"sample.c", b"other.c")
        second = patch.replace(b"int b;", b"int c;").replace(b"int a;", b"int b;")
        expected = {"net/sample.c": audit.digest(first + b"int c;\n")}

        def replay(diffs):
            return audit.patched_files(files, notices, diffs, prefix="glibc-2.39/")

        self.assertEqual(replay([patch, other, second]), expected)
        with self.assertRaisesRegex(ValueError, "notice"):
            replay([patch.replace(b" /* B */", b"-/* B */\n+/* C */")])
        with self.assertRaises(audit.subprocess.CalledProcessError):
            replay([second, patch])

    def test_gcc_patch_checks_the_exact_header_and_notice(self):
        name = "gcc-13.3.0/libgcc/unwind-generic.h"
        notice = b"/* Copyright and exception */"
        original = notice + b"\nint a;\n"
        expected = audit.digest(notice + b"\nint b;\n")
        change = (b"--- a/src/libgcc/unwind-generic.h\n+++ b/src/libgcc/unwind-generic.h\n"
                  b"@@ -1,2 +1,2 @@\n /* Copyright and exception */\n-int a;\n+int b;\n")

        def replay(diff):
            with patch.object(audit, "notice_files", return_value={"debian/patches/cross-fixes.diff": diff}):
                audit.verify_gcc_patch({name: original}, {name: notice}, b"package")

        with patch.object(audit, "PATCHED_UNWIND_SHA256", expected):
            replay(change)
            with self.assertRaisesRegex(ValueError, "notice"):
                replay(change.replace(b" /* Copyright and exception */", b"-/* Copyright and exception */\n+/* Other */"))
            with self.assertRaisesRegex(ValueError, "GCC"):
                replay(change.replace(b"int b;", b"int c;"))
            with self.assertRaisesRegex(ValueError, "GCC"):
                replay(change.replace(b"unwind-generic.h", b"another-header.h"))
            with self.assertRaisesRegex(ValueError, "GCC"):
                audit.verify_gcc_patch({}, {name: notice}, b"package")
            with self.assertRaisesRegex(ValueError, "GCC"):
                audit.verify_gcc_patch({name: original}, {name: notice}, None)

    def test_glibc_patch_series_is_complete_and_unique(self):
        self.assertEqual(audit.patch_names(b"# notes\n\nfoo.patch\nsub/ug_CN@latin.diff\n", 2),
                         ["foo.patch", "sub/ug_CN@latin.diff"])
        for series in (b"foo.patch", b"a\na", b"../a\nb", b"a -p0\nb", b"/a\nb"):
            with self.subTest(series=series), self.assertRaises(ValueError):
                audit.patch_names(series, 2)

    def test_fdlibm_headers_include_the_original_permission_and_log1p_credit(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for stem, count in (("e_lgamma_r", 2), ("s_log1p", 3)):
            with self.subTest(stem=stem):
                name = f"glibc-2.39/sysdeps/ieee754/dbl-64/{stem}.c"
                marker = f"===== {name} =====\n".encode()
                self.assertIn(marker, corpus)
                header = corpus.split(marker)[1].split(b"\n=====")[0]
                self.assertEqual(header.count(b"/*"), count)
                self.assertIn(b"Sun Microsystems, Inc.", header)
                self.assertIn(b"provided that this notice", header)
                if stem == "s_log1p":
                    self.assertIn(b"Naohiko Shimizu/Tokai University", header)
                source = header + b"\n\n/* Method */"
                self.assertEqual(audit.fdlibm_notice(name, source), header)
                with self.assertRaisesRegex(ValueError, "fdlibm"):
                    audit.fdlibm_notice(name, source.replace(b"Sun Microsystems", b"Sun"))
                with self.assertRaisesRegex(ValueError, "fdlibm"):
                    audit.fdlibm_notice(name, source[:source.rindex(b"*/", 0, len(header))])

    def test_error_table_generator_and_headers_have_separate_credits(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for name in ("stdio-common/errlist-data-gen.c", "stdio-common/err_map.h",
                     "include/array_length.h", "intl/libintl.h"):
            path = "glibc-2.39/" + name
            self.assertIn(path, audit.GLIBC_SINGLE_NOTICES, name)
            self.assertEqual(corpus.count(f"===== {path} =====\n".encode()), 1, name)
        header = corpus.split(b"===== glibc-2.39/intl/libintl.h =====\n")[1].split(b"\n=====", 1)[0]
        self.assertIn(b"libgettext.h in the GNU gettext package", header)

    def test_data_objects_preserve_locale_categories_and_the_stream_exception(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        self.assertEqual(len(audit.DATA_NOTICES), 30)
        for category in ("address", "identification", "measurement", "messages", "monetary",
                         "name", "numeric", "paper", "telephone", "time"):
            self.assertIn(f"glibc-2.39/locale/C-{category}.c", audit.DATA_NOTICES)
        path = "glibc-2.39/libio/stdfiles.c"
        self.assertEqual(audit.LEADING_COMMENTS[path], 2)
        for name in audit.DATA_NOTICES | {path}:
            self.assertEqual(corpus.count(f"===== {name} =====\n".encode()), 1, name)
        notice = corpus.split(f"===== {path} =====\n".encode())[1].split(b"\n=====", 1)[0]
        self.assertEqual(notice.count(b"/*"), 2)
        self.assertIn(b"in files containing the exception", notice)
        self.assertIn(b"_IO_2_1_stderr_", notice)

    def test_libm_dispatch_and_shared_implementations_have_separate_notices(self):
        for path in ("sysdeps/ieee754/dbl-64/s_sin.c", "sysdeps/ieee754/dbl-64/usncs.h",
                     "sysdeps/x86_64/fpu/multiarch/s_sin.c", "sysdeps/x86_64/fpu/multiarch/ifunc-avx-fma4.h",
                     "math/w_lgamma_template.c"):
            self.assertIn("glibc-2.39/" + path, audit.GLIBC_SINGLE_NOTICES)

    def test_thread_and_exception_unwind_members_are_distinct(self):
        rows = [{"lib": "libc.a", "member": "unwind.o"}]
        audit.check_additional_members(rows, "EM_X86_64")
        self.assertEqual(len(audit.ADDITIONAL_SOURCES), 47)
        for path in ("unwind-c.c", "unwind-generic.h", "unwind-pe.h"):
            self.assertIn("gcc-13.3.0/libgcc/" + path, audit.GCC_RUNTIME_SOURCES)
        names = {Path(p).stem for p in audit.ADDITIONAL_SOURCES} - {"printf-parse", "vfprintf-process-arg"}
        self.assertEqual(len(names), 45)
        arm = [{"lib": "libc.a", "member": n + ".o"} for n in names | audit.SYSCALL_BRANCHES.keys()]
        unwind = {"lib": "libgcc_eh.a", "member": "unwind-c.o"}
        audit.check_additional_members([*arm, unwind], "EM_AARCH64")
        for bad in (arm, [*arm, dict(unwind, lib="libc.a")], [*arm[1:], unwind]):
            with self.assertRaisesRegex(ValueError, "branch members"):
                audit.check_additional_members(bad, "EM_AARCH64")
        with self.assertRaisesRegex(ValueError, "branch members"):
            audit.check_additional_members([*rows, unwind], "EM_X86_64")

    def test_arm64_syscall_wrappers_check_both_aliases_and_error_branch(self):
        self.assertEqual(len(audit.SYSCALL_BRANCHES), 21)
        code = bytes.fromhex("1f2003d5 280680d2 010000d4 1ffc3fb1 42000054 c0035fd6 00000014")
        entry = {"lib": "libc.a", "member": "chdir.o", "size": 28, "offset": 0, "address": 1024,
                 "relocs": [[24, 282, "__syscall_error", 2048]]}
        first = dict(entry, name="chdir")
        second = dict(entry, name="__chdir")
        with patch.object(audit, "SYSCALL_BRANCHES", {"chdir": 49}):
            audit.check_syscall_branches([first, second], code)
            for bad in ([], [first], [dict(second, offset=4)], [dict(second, address=1032)],
                        [dict(second, size=24)], [dict(second, relocs=[[24, 282, "other", 2048]])]):
                with self.assertRaises(ValueError):
                    audit.check_syscall_branches([first, *bad], code)
            for bad_code in (code[:24], code[:4] + b"X" + code[5:]):
                with self.assertRaisesRegex(ValueError, "syscall wrapper"):
                    audit.check_syscall_branches([first, second], bad_code)

    def test_syscall_names_are_checked_against_the_linux_override(self):
        unix, linux = audit.SYSCALL_LISTS
        files = {unix: b"sample - sample i:i __old old", linux: b"sample - sample i:i __new new"}
        rows = [{"lib": "libc.a", "member": "sample.o", "name": n} for n in ("__new", "new")]
        with patch.object(audit, "SYSCALL_BRANCHES", {"sample": 1}):
            audit.check_syscall_names(files, rows)
            for data in (b"", files[linux] + b" extra", files[linux] + b"\n" + files[linux]):
                with self.assertRaisesRegex(ValueError, "syscall"):
                    audit.check_syscall_names({unix: files[unix], linux: data}, rows)

    def test_branch_notices_require_the_matching_libc_members_on_each_target(self):
        self.assertEqual(len(audit.BRANCH_NOTICES), 53)
        self.assertEqual(len({Path(path).stem for path in audit.BRANCH_NOTICES}), 53)
        for machine, paths, count, foreign in (
            ("EM_X86_64", audit.X64_BRANCH_SOURCES, 27, "pthread_join.o"),
            ("EM_AARCH64", audit.ARM64_BRANCH_SOURCES, 46, "dlopen.o"),
        ):
            rows = [{"lib": "libc.a", "member": Path(path).stem + ".o"}
                    for path in sorted(audit.SHARED_BRANCH_SOURCES | paths)]
            self.assertEqual(len(rows), count)
            audit.check_branch_members(rows + rows + [{"lib": "libgcc.a", "member": "other.o"}], machine)
            for bad in (rows[1:], rows + [{"lib": "libc.a", "member": foreign}],
                        rows + [dict(rows[0], lib="libm-2.39.a")]):
                with self.assertRaisesRegex(ValueError, "branch comparison"):
                    audit.check_branch_members(bad, machine)

    def test_numeric_and_syscall_evidence_is_specific_to_each_platform_and_archive(self):
        self.assertEqual(len(audit.NUMERIC_NOTICES), 21)
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for name in audit.NUMERIC_NOTICES:
            self.assertEqual(corpus.count(f"===== {name} =====\n".encode()), 1)
        for machine, expected in (("EM_X86_64", 1), ("EM_AARCH64", 19)):
            rows = [{"archive": a, "member": n} for a, n in audit.numeric_members(machine)]
            self.assertEqual(len(rows), expected)
            audit.check_numeric_members(rows + rows, machine)
            for bad in (rows[1:], [{**rows[0], "archive": "libgcc.a"}, *rows[1:]]):
                with self.assertRaisesRegex(ValueError, "numeric"):
                    audit.check_numeric_members(bad, machine)
        with self.assertRaisesRegex(ValueError, "numeric"):
            audit.check_numeric_members([{"archive": "libm-2.39.a", "member": "math_err.o"},
                                         {"archive": "libc.a", "member": "getuid.o"}], "EM_X86_64")

    def test_function_notice_inventory_covers_the_reviewed_libc_members(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        self.assertEqual(len(audit.FUNCTION_NOTICES), 54)
        self.assertEqual(len(audit.FUNCTION_MEMBERS), 45)
        for path in audit.FUNCTION_NOTICES:
            with self.subTest(path=path):
                marker = f"===== {path} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                text = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(audit.glibc_notice(text), text)

    def test_function_evidence_counts_members_and_distinguishes_archives(self):
        libc = {"archive": "libc.a", "member": "tsearch.o"}
        other = {"archive": "libgcc.a", "member": "tsearch.o"}
        audit.check_function_members([libc, libc], {"tsearch.o"})
        for rows in ([other], [libc, {**libc, "member": "events.o"}]):
            with self.assertRaisesRegex(ValueError, "function member"):
                audit.check_function_members(rows, {"tsearch.o"})

    def test_glibc_startup_exceptions_in_packaged_corpus(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for arch in ("x86_64", "aarch64"):
            for name in ("start.S", "crti.S", "crtn.S"):
                path = f"glibc-2.39/sysdeps/{arch}/{name}"
                with self.subTest(source=path):
                    marker = f"===== {path} =====\n".encode()
                    self.assertEqual(corpus.count(marker), 1)
                    self.assertIn(path, audit.GLIBC_SINGLE_NOTICES)
                    notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                    self.assertEqual(audit.glibc_notice(notice), notice)
                    self.assertIn(b"special exception", notice)

    def test_gcc_unwinding_headers_have_individual_exception_notices(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        paths = {
            "include/dwarf2.def", "include/dwarf2.h",
            "libgcc/unwind-dw2-execute_cfa.h", "libgcc/unwind-dw2-fde.h", "libgcc/unwind-dw2.h",
            "libgcc/unwind-compat.h", "libgcc/gbl-ctors.h", "libgcc/gthr.h", "libgcc/gthr-posix.h",
            "libgcc/config/aarch64/linux-unwind.h", "libgcc/config/aarch64/aarch64-unwind.h",
            "libgcc/config/i386/linux-unwind.h", "libgcc/config/i386/shadow-stack-unwind.h",
        }
        for path in paths:
            with self.subTest(path=path):
                key = "gcc-13.3.0/" + path
                marker = f"===== {key} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                self.assertIn(key, audit.GCC_RUNTIME_SOURCES)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(audit.libgcc_notice(notice), notice)
                if path.startswith("libgcc/config/aarch64/"):
                    self.assertIn(b"Contributed by ARM Ltd.", notice)

    def test_selected_atomic_and_x64_exception_members_have_separate_notices(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for path in ("aarch64/lse.S", "aarch64/lse-init.c", "i386/sfp-exceptions.c"):
            with self.subTest(path=path):
                key = "gcc-13.3.0/libgcc/config/" + path
                marker = f"===== {key} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                self.assertIn(key, audit.GCC_RUNTIME_SOURCES)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(audit.libgcc_notice(notice), notice)
                if path.startswith("aarch64/"):
                    self.assertIn(b"Contributed by Linaro Ltd.", notice)

    def test_arm64_soft_float_credits_and_distinct_linking_terms(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        machine = "gcc-13.3.0/libgcc/config/aarch64/sfp-machine.h"
        self.assertIn(machine, audit.GCC_RUNTIME_SOURCES)
        self.assertEqual(len(audit.SOFT_FP_SOURCES), 12)
        for path in audit.SOFT_FP_SOURCES | {machine}:
            with self.subTest(path=path):
                marker = f"===== {path} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                if path == machine:
                    self.assertEqual(audit.libgcc_notice(notice), notice)
                    self.assertIn(b"Contributed by ARM Ltd.", notice)
                else:
                    self.assertEqual(audit.soft_fp_notice(notice), notice)
                    with self.assertRaises(ValueError):
                        audit.soft_fp_notice(notice.replace(b"permission to link", b""))
                    with self.assertRaises(ValueError):
                        audit.libgcc_notice(notice)

    def test_static_startup_credit_in_packaged_corpus(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        path = "gcc-13.3.0/libgcc/crtstuff.c"
        marker = f"===== {path} =====\n".encode()
        self.assertEqual(corpus.count(marker), 1)
        self.assertIn(path, audit.GCC_RUNTIME_SOURCES)
        notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
        self.assertEqual(audit.libgcc_notice(notice), notice)
        self.assertIn(b"Contributed by Ron Guilmette", notice)
        self.assertIn(b"GCC Runtime Library Exception, version\n3.1", notice)

    def test_regex_and_time_credits_in_packaged_corpus(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        regex = ("regex.c", "regcomp.c", "regexec.c", "regex_internal.c", "regex_internal.h")
        credits = {f"posix/{name}": b"Contributed by Isamu Hasegawa" for name in regex}
        credits["posix/regex.h"] = b"Copyright (C) 1985, 1989-2024 Free Software Foundation"
        credits["time/mktime.c"] = b"Contributed by Paul Eggert"
        for path, credit in credits.items():
            with self.subTest(source=path):
                marker = f"===== glibc-2.39/{path} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(audit.glibc_notice(notice), notice)
                self.assertIn(credit, notice)

    def test_toolchain_and_libio_notices_in_packaged_corpus(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        loader = ("elf/dl-load.c", "elf/dl-printf.c", "elf/dl-reloc.c", "malloc/malloc.c", "malloc/malloc.h")
        streams = ("fileops", "genops", "iofopen", "iofread_u", "iofwide", "iogetline",
                   "pclose", "strops", "vasprintf", "vsnprintf", "wfileops", "wgenops")
        for path in (*loader, *(f"libio/{name}.c" for name in streams)):
            with self.subTest(source=path):
                marker = f"===== glibc-2.39/{path} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(audit.glibc_notice(notice), notice)
                if path in loader:
                    self.assertIn(b"Copyright The GNU Toolchain Authors.", notice)
                else:
                    self.assertIn(b"As a special exception, if you link", notice)
                    self.assertTrue(notice.endswith(b"in files containing the exception.  */"))

    def test_glibc_branch_matches_preserve_individual_credits(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for name in ("dn_expand", "dn_skipname", "inet_addr", "inet_pton", "res-close"):
            with self.subTest(name=name):
                path = f"glibc-2.39/resolv/{name}.c"
                marker = f"===== {path} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(notice.count(b"/*"), audit.LEADING_COMMENTS[path])
                self.assertIn(b"Internet Software Consortium", notice)
                if name != "inet_pton":
                    self.assertIn(b"Regents of the University of California", notice)
                    self.assertIn(b"Digital Equipment Corporation", notice)
                    self.assertIn(b"Redistributions in binary form", notice)
        for name, credit in (("wcsmbs/wcrtomb.c", b"The GNU Toolchain Authors"),
                             ("intl/explodename.c", b"Contributed by Ulrich Drepper")):
            marker = f"===== glibc-2.39/{name} =====\n".encode()
            self.assertEqual(corpus.count(marker), 1)
            self.assertIn(credit, corpus.split(marker)[1].split(b"\n=====", 1)[0])

    def test_included_implementation_names_require_separate_notices(self):
        files = {"nss/files-hosts.c": b'#include "files-XXX.c"\n# include <malloc/dynarray-skeleton.c>',
                 "nss/files-XXX.c": b"", "malloc/dynarray-skeleton.c": b'#include "../copy.S"',
                 "copy.S": b"", "copy.h": b""}
        audit.check_included_sources(files)
        for name in ("nss/files-XXX.c", "malloc/dynarray-skeleton.c", "copy.S"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "included implementation"):
                audit.check_included_sources({k: v for k, v in files.items() if k != name})

    def test_quoted_implementation_requires_its_sibling_or_reviewed_exception(self):
        for wrapper, name, target in (
            ("malloc/malloc.c", "arena.c", "malloc/arena.c"),
            ("sysdeps/aarch64/stpcpy.S", "strcpy.S", "sysdeps/aarch64/strcpy.S"),
            ("intl/dcigettext.c", "tsearch.c", "misc/tsearch.c"),
        ):
            with self.subTest(wrapper=wrapper):
                files = {wrapper: f'#include "{name}"'.encode(), "other/" + name: b""}
                with self.assertRaisesRegex(ValueError, "included implementation"):
                    audit.check_included_sources(files)
                audit.check_included_sources({**files, target: b""})

    def test_loader_requires_each_reviewed_processor_source(self):
        files = {"elf/dl-support.c": b"#include <dl-procinfo.c>"}
        paths = ("sysdeps/unix/sysv/linux/aarch64/dl-procinfo.c",
                 "sysdeps/x86_64/dl-procinfo.c", "sysdeps/x86/dl-procinfo.c")
        files.update(dict.fromkeys(paths, b""))
        audit.check_included_sources(files)
        for path in paths:
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, path):
                audit.check_included_sources({k: v for k, v in files.items() if k != path})

    def test_unreviewed_angle_include_cannot_borrow_another_wrappers_targets(self):
        files = {"other.c": b"#include <__longjmp.S>", "sysdeps/x86_64/__longjmp.S": b""}
        with self.assertRaisesRegex(ValueError, "included implementation"):
            audit.check_included_sources(files)

    def test_explicit_implementation_paths_cannot_be_replaced_by_namesakes(self):
        cases = (
            ("sysdeps/aarch64/libc-tls.c", b"#include <csu/libc-tls.c>", "csu/libc-tls.c"),
            ("sysdeps/x86_64/dl-procinfo.c", b"#include <sysdeps/x86/dl-procinfo.c>", "sysdeps/x86/dl-procinfo.c"),
            ("sysdeps/x86_64/varshift.c", b'# include "multiarch/varshift.c"', "sysdeps/x86_64/multiarch/varshift.c"),
            ("nptl/pthread_create.c", b'#include "../nptl_db/db_info.c"', "nptl_db/db_info.c"),
            ("sysdeps/aarch64/multiarch/memset_generic.S", b"#include <../memset.S>", "sysdeps/aarch64/memset.S"),
        )
        for wrapper, directive, target in cases:
            with self.subTest(wrapper=wrapper):
                files = {"glibc-2.39/" + wrapper: directive, "glibc-2.39/other/" + Path(target).name: b""}
                with self.assertRaisesRegex(ValueError, "included implementation"):
                    audit.check_included_sources(files)
                files["glibc-2.39/" + target] = b""
                audit.check_included_sources(files)

    def test_tls_members_need_implementation_notices_even_when_headers_have_the_same_stem(self):
        paths = audit.GLIBC_SINGLE_NOTICES | audit.LEADING_COMMENTS.keys()
        rows = [{"lib": "libc.a", "member": "sysdep.o"},
                {"lib": "libc.a", "member": "vfwprintf-internal.o"},
                {"lib": "libm-2.39.a", "member": "w_sqrt.o"}]
        audit.check_tls_members(rows, paths)
        for source in ("sysdeps/unix/sysv/linux/aarch64/sysdep.c", "stdio-common/vfprintf-internal.c",
                       "math/w_sqrt_compat.c", "math/w_sqrt_template.c"):
            with self.subTest(source=source), self.assertRaisesRegex(ValueError, "TLS member"):
                audit.check_tls_members(rows, paths - {"glibc-2.39/" + source})
        with self.assertRaisesRegex(ValueError, "TLS member"):
            audit.check_tls_members([dict(rows[0], lib="libgcc.a")], paths)

    def test_thread_local_storage_sources_retain_all_resolver_credits(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for name, count in (("ns_name_ntop", 1), ("ns_name_pton", 1), ("ns_name_skip", 1),
                            ("res_libc", 2), ("res_query", 3), ("nss_dns/dns-network", 4)):
            with self.subTest(source=name):
                path = f"glibc-2.39/resolv/{name}.c"
                self.assertEqual(audit.LEADING_COMMENTS[path], count)
                marker = f"===== {path} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(notice.count(b"/*"), count)
                self.assertEqual(notice.count(b"*/"), count)
                self.assertIn(b"Copyright", notice)

    def test_relinked_libc_sources_preserve_second_credits_and_linking_exceptions(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        credits = {
            "inet/inet_net.c": (2, b"Regents of the University of California"),
            "libio/filedoalloc.c": (3, b"As a special exception", b"Regents of the University of California"),
            "stdlib/atexit.c": (1, b"permission to link the compiled version"),
        }
        for stem in ("makecanon", "name_compress", "name_pack", "name_uncompress", "name_unpack", "samename"):
            credits[f"resolv/ns_{stem}.c"] = (1, b"Internet Systems Consortium", b"Internet Software Consortium")
        for stem in ("context_hostalias", "nameinquery", "queriesmatch", "randomid"):
            credits[f"resolv/res_{stem}.c"] = (4, b"Regents of the University of California",
                                               b"Digital Equipment Corporation", b"Internet Software Consortium")
        for name, (count, *terms) in credits.items():
            with self.subTest(name=name):
                path = "glibc-2.39/" + name
                marker = f"===== {path} =====\n".encode()
                self.assertEqual(corpus.count(marker), 1)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(notice.count(b"/*"), count)
                self.assertEqual(audit.LEADING_COMMENTS[path], count)
                for term in terms:
                    self.assertIn(term, notice)

    def test_glibc_network_notices_retain_all_leading_comments_and_spacing(self):
        header = b"/* Copyright 1996 */\n\n/* Redistribution terms */\n/* Attribution */"
        body = b"\n\n#include <stdio.h>\n/* Not a leading comment */"
        self.assertEqual(audit.leading_notice(header + body, 3), header)
        for invalid in (header, header + b" */" + body, header + b"\n/* extra */" + body,
                        header.replace(b"Copyright", b"Other") + body,
                        header.replace(b"*/\n/* Attribution */", b"") + body):
            with self.assertRaises(ValueError):
                audit.leading_notice(invalid, 3)

    def test_decimal_tables_require_both_exact_copies_even_without_member_markers(self):
        members, linked = {}, {}
        for name, (member, data) in audit.decimal_tables().items():
            key = ("STT_OBJECT", name, len(data))
            members[key] = [("libc.a", member, None, data, False)]
            linked[key] = [(None, data)]
        tables = audit.check_decimal_tables(members, linked, set())
        self.assertEqual(sum(row["length"] for row in tables.values()), 14320)
        self.assertEqual(tables["__tens"]["sha256"], "620a65633a50f64e307c5c6a5c36686c6b513f308723b26b5fca70a6a01e3e0c")
        self.assertFalse(tables["__tens"]["memberMarkerPresent"])
        with_marker = audit.check_decimal_tables(members, linked, {"fpioconst.o"})
        self.assertTrue(with_marker["__tens"]["memberMarkerPresent"])
        key = ("STT_OBJECT", "__tens", 13800)
        [row] = members[key]
        for invalid in ([], [row, row], [(*row[:4], True)], [(*row[:3], b"x", False)],
                        [("libm.a", *row[1:])], [(row[0], "wrong.o", *row[2:])]):
            with self.assertRaisesRegex(ValueError, "decimal table"):
                audit.check_decimal_tables({**members, key: invalid}, linked, set())
        for invalid in ([], linked[key] * 2, [(None, b"x")]):
            with self.assertRaisesRegex(ValueError, "decimal table"):
                audit.check_decimal_tables(members, {**linked, key: invalid}, set())

    def test_loadlocale_tables_require_target_specific_relocation_free_objects(self):
        names = ["_nl_category_num_items"] + ["_nl_value_type_LC_" + name
                                             for name in ("COLLATE", "CTYPE", "MONETARY", "TIME")]
        numeric = "_nl_value_type_LC_NUMERIC"
        objects = [(("STT_OBJECT", name, 32), None, bytes(range(32)), False) for name in names + [numeric]]
        self.assertEqual(set(audit.loadlocale_tables(objects, "EM_X86_64")), set(names))
        arm = audit.loadlocale_tables(objects, "EM_AARCH64")
        self.assertEqual(arm[numeric], ("loadlocale.o", bytes(range(32))))
        key, source, data, _ = objects[-1]
        for wrong in (objects[:-1], objects + [objects[0]], objects[:-1] + [(key, source, data, True)],
                      objects[:-1] + [(("STT_FUNC", numeric, 32), source, data, False)]):
            with self.assertRaises(ValueError):
                audit.loadlocale_tables(wrong, "EM_AARCH64")

    def test_nss_rows_have_one_terminator_and_zero_padding(self):
        definitions = b"/* source */\nDEFINE_DATABASE (abc)\nDEFINE_DATABASE (def_gh)\n"
        def table(data):
            return audit.nss_names(data, b"DEFINE_DATABASE", 2, 7)
        self.assertEqual(table(definitions), b"abc\0\0\0\0def_gh\0")
        for wrong in (b"ab", b"abc", b"abcdefg", b"d+e"):
            with self.assertRaises(ValueError):
                table(definitions.replace(b"def_gh", wrong))
        for extra in (b"DEFINE_DATABASE (zzz)", b"DEFINE_DATABASE (", b"#if 0", b"extra"):
            with self.assertRaises(ValueError):
                table(definitions + extra)

    def test_glibc_nss_source_credits_in_packaged_corpus(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for name in ("nss_module.c", "nss_database.c", "databases.def", "function.def"):
            marker = f"===== glibc-2.39/nss/{name} =====\n".encode()
            self.assertEqual(corpus.count(marker), 1)
            notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
            self.assertEqual(audit.glibc_notice(notice), notice)
            if name == "nss_module.c":
                self.assertIn(b"Copyright (c) 2020-2024", notice)

    def test_locale_tables_reproduce_little_endian_aliases_and_category_names(self):
        alias = b'BUILTIN_ALIAS ("A", "B")\n'
        header = (alias * 35 + b'#if BYTE_ORDER == BIG_ENDIAN\nBUILTIN_ALIAS ("BIG", "B")\n'
                  b'#else\nBUILTIN_ALIAS ("LITTLE", "B")\n#endif\n')
        names = [b"LC_" + bytes([c]) for c in range(65, 77)]
        categories = b"".join(b'DEFINE_CATEGORY\n(\n ' + n + b', "' + n + b'", ())\n' for n in names)
        tables = audit.locale_tables(header, categories)
        self.assertEqual(tables["builtin_aliases"], ("gconv_conf.o", b"A\0B\0" * 35 + b"LITTLE\0B\0\0"))
        self.assertEqual(tables["_nl_category_names"], ("setlocale.o", b"\0".join(names) + b"\0"))
        for h, c in ((header.replace(b"BIG_ENDIAN", b"LITTLE_ENDIAN"), categories),
                     (header + alias, categories), (header, categories.replace(b'"LC_A"', b'"LC_B"'))):
            with self.assertRaises(ValueError):
                audit.locale_tables(h, c)

    def test_locale_tables_require_one_exact_match_per_libc_member(self):
        table = {"builtin_aliases": ("gconv_conf.o", b"A\0B\0\0")}
        row = dict(archive="libc.a", member="gconv_conf.o", symbol="builtin_aliases",
                   length=5, sha256=audit.digest(b"A\0B\0\0"))
        audit.check_glibc_tables(table, [row])
        for rows in ([], [row, row], *[[{**row, key: None}] for key in row]):
            with self.assertRaises(ValueError):
                audit.check_glibc_tables(table, rows)

    def test_generated_plural_tables_must_match_each_libc_object_once(self):
        names = ("yytranslate", "yypact", "yydefact", "yytable", "yycheck")
        rows = [dict(archive="libc.a", member="plural.o", symbol=name, length=2,
                     sha256=audit.digest(bytes([i, 255])), localFileContext=True)
                for i, name in enumerate(names)]
        definitions = [f"static const yytype_int8 {name}[] =\n{{ {i}, -1 }};\n".encode()
                       for i, name in enumerate(names)]
        output = b"".join(definitions)
        audit.check_plural_tables(output, rows[::-1])
        for changed in (rows[1:], [*rows, rows[0]], [dict(rows[0], member="other.o"), *rows[1:]],
                        [dict(rows[0], archive="other.a"), *rows[1:]],
                        [dict(rows[0], localFileContext=False), *rows[1:]]):
            with self.assertRaises(ValueError):
                audit.check_plural_tables(output, changed)
        for altered in (output + definitions[0], b"".join(definitions[1:]),
                        output.replace(b"-1", b"255"), output.replace(b"-1", b"-2"),
                        output.replace(b"-1", b"-1, 0"), output.replace(b"-1", b"0xFF")):
            with self.assertRaises(ValueError):
                audit.check_plural_tables(altered, rows)

    def test_unreviewed_grammar_never_reaches_bison(self):
        with patch.object(audit.subprocess, "run") as generate:
            with self.assertRaisesRegex(ValueError, "grammar"):
                audit.plural_parser(b"%{\n/* untrusted */", [])
            generate.assert_not_called()

    def test_glibc_table_notices_preserve_the_first_complete_block(self):
        credit = b"Copyright (C) Free Software Foundation"
        terms = b"GNU Lesser General Public License <https://www.gnu.org/licenses/>."
        c = b"/* IBM Accurate Mathematical Library\n * " + credit + b"\n * " + terms + b"\n */"
        script = b"#!/usr/bin/python3\n# " + credit + b"\n# " + terms
        self.assertEqual(audit.glibc_notice(c + b"\n/* module */"), c)
        self.assertEqual(audit.glibc_notice(script + b"\n\nimport re"), script)
        for broken in (c[:-2], c.replace(credit, b""), b"/* */" + c,
                       script + b"\nimport re\n\n", script.replace(b"Lesser", b""),
                       script.replace(b"licenses/", b""), b"int x;" + c):
            with self.assertRaisesRegex(ValueError, "glibc"):
                audit.glibc_notice(broken)

    def test_libgcc_notice_keeps_the_whole_comment_and_its_credit(self):
        notice = (b"/* Copyright (C) Free Software Foundation\n"
                  b"   Contributed by Example\n"
                  b"   GCC Runtime Library Exception, version 3.1. */")
        source = b"/* File */\n/* Another description */\n" + notice + b"\nint f();"
        self.assertEqual(audit.libgcc_notice(source), notice)
        for broken in (source.replace(b"Copyright", b"Missing"),
                       source.replace(b"Exception", b"Missing"),
                       source.replace(b"3.1. */", b"3.1."),
                       source.replace(b"Contributed", b"*/ /* Contributed"),
                       source.replace(b"/* File */", b"int f;")):
            with self.subTest(data=broken), self.assertRaises(ValueError):
                audit.libgcc_notice(broken)

    def test_only_file_backed_readonly_data(self):
        header = {"sh_type": "SHT_PROGBITS", "sh_flags": 2, "sh_offset": 64, "sh_addr": 4160, "sh_size": 32}
        segment = {"p_type": "PT_LOAD", "p_offset": 0, "p_vaddr": 4096, "p_filesz": 96, "p_memsz": 96, "p_flags": 4}
        self.assertTrue(audit.readonly(header, None))
        self.assertTrue(audit.readonly(header, [segment]))
        for kind in ("SHT_NOBITS", "SHT_NOTE"):
            self.assertFalse(audit.readonly(dict(header, sh_type=kind), None))
        for flags in (0, 3, 6, 1026, 2050, 0x80000002):
            self.assertFalse(audit.readonly(dict(header, sh_flags=flags), None))
        for change in ({"p_memsz": 95}, {"p_filesz": 95}, {"p_offset": 1}, {"p_flags": 6}, {"p_type": "PT_NOTE"}):
            self.assertFalse(audit.readonly(header, [dict(segment, **change)]))
        self.assertFalse(audit.readonly(header, []))

    def test_ambiguous_relocated_or_unmatched_data_is_excluded(self):
        data = bytes(range(32))
        row = ("libc.a", "a.o", "a.c", data, False)
        linked = ("a.c", data)
        def match(rows, symbols):
            key = ("STT_OBJECT", "value", len(data))
            return audit.correlations({key: rows}, {key: symbols}, {"a.c"})["STT_OBJECT"]
        self.assertEqual(match([row], [linked])[0]["sha256"], audit.digest(data))
        self.assertFalse(match([row, row], [linked]))
        self.assertFalse(match([row], [linked, linked]))
        self.assertFalse(match([(*row[:-1], True)], [linked]))
        self.assertFalse(match([row], [("b.c", data)]))
        self.assertFalse(match([row], [("a.c", data[::-1])]))
        self.assertFalse(match([(*row[:3], bytes(32), False)], [("a.c", bytes(32))]))


class StartupTests(unittest.TestCase):
    def test_missing_startup_objects_are_rejected_before_opening_the_elf(self):
        from manyan_startup import STARTUP, verify_startup
        for missing in ("crt1.o", "crti.o", "crtn.o", "crtbeginT.o"):
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, "inventory"):
                verify_startup(b"", dict.fromkeys(STARTUP - {missing}, b""))

    def test_arm_forward_and_backward_branches(self):
        from manyan_startup import branch
        self.assertEqual(branch(0x14000000, 8), 0x14000002)
        self.assertEqual(branch(0x94000000, -4), 0x97ffffff)
        for delta in (3, 1 << 27, -(1 << 27) - 4):
            with self.subTest(delta=delta), self.assertRaisesRegex(ValueError, "branch"):
                branch(0x94000000, delta)

    def test_arm_got_offsets_are_scaled_and_checked(self):
        from manyan_startup import arm_fixup
        self.assertEqual(arm_fixup(0xf9400000, 312, 0x6bfe40, 0), 0xf9472000)
        with self.assertRaisesRegex(ValueError, "alignment"):
            arm_fixup(0xf9400000, 312, 0x6bfe41, 0)
        with self.assertRaisesRegex(ValueError, "relocation"):
            arm_fixup(0, 1, 0, 0)

    def test_reads_cannot_wrap_to_the_end_of_a_section(self):
        from manyan_startup import at
        from unittest.mock import MagicMock
        section = MagicMock()
        section.__getitem__.side_effect = {"sh_addr": 16, "sh_size": 8}.__getitem__
        section.data.return_value = b"12345678"
        self.assertEqual(at(section, 20, 4), b"5678")
        for offset in (12, 21):
            with self.subTest(offset=offset), self.assertRaises(ValueError):
                at(section, offset, 4)


class StringAssemblyTests(unittest.TestCase):
    def test_arm64_assembly_notices_are_in_the_linux_corpus(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        self.assertEqual(len(audit.ARM_STRING_FILES), 8)
        for path in audit.ARM_STRING_FILES:
            with self.subTest(path=path):
                marker = f"===== {path} =====\n".encode()
                self.assertIn(path, audit.GLIBC_SINGLE_NOTICES)
                self.assertEqual(corpus.count(marker), 1)
                notice = corpus.split(marker)[1].split(b"\n=====", 1)[0]
                self.assertEqual(audit.glibc_notice(notice), notice)

    def test_all_memory_sources_and_shared_includes_have_one_notice(self):
        self.assertEqual(len(audit.MEMORY_SYMBOLS), 21)
        self.assertEqual(sum(map(len, audit.MEMORY_SYMBOLS.values())), 25)
        self.assertEqual(len(audit.MEMORY_FILES), 26)
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for path in audit.MEMORY_FILES:
            with self.subTest(path=path):
                self.assertIn(path, audit.GLIBC_SINGLE_NOTICES)
                self.assertEqual(corpus.count(f"===== {path} =====\n".encode()), 1)

    def test_arm_runtime_sources_preserve_the_original_license_urls(self):
        corpus = (Path(__file__).parents[1] / "licenses/manyan-linux-runtime.txt").read_bytes()
        for stem in ("__mtag_tag_region", "__mtag_tag_zero_region", "dl-tlsdesc"):
            name = audit.ARM_ROOT + stem + ".S"
            marker = f"===== {name} =====\n".encode()
            self.assertEqual(corpus.count(marker), 1)
            text = corpus.split(marker)[1].split(b"\n=====", 1)[0]
            url = b"http://" if stem.startswith("__mtag") else b"https://"
            self.assertIn(url + b"www.gnu.org/licenses/", text)
            self.assertEqual(audit.glibc_notice(text), text)
            with self.assertRaises(ValueError):
                audit.glibc_notice(text.replace(url, b"ftp://"))

    def test_tls_assembly_only_compares_the_full_undefined_weak_function(self):
        short = ("STT_FUNC", "_dl_tlsdesc_return", 12), None, b"s" * 12, False
        weak = ("STT_FUNC", "_dl_tlsdesc_undefweak", 28), None, b"w" * 28, False
        self.assertEqual(audit.memory_functions("dl-tlsdesc", [short, weak]), {weak[0][1]: weak[2]})
        for rows in ([short], [weak], [short, short, weak], [short, (*weak[:3], True)],
                     [(*short[:3], True), weak]):
            with self.assertRaises(ValueError):
                audit.memory_functions("dl-tlsdesc", rows)

    def test_multiarch_comparison_requires_each_named_function_without_relocations(self):
        def row(name, relocated=False):
            return ("STT_FUNC", name, 16), None, b"a" * 16, relocated
        stem = "memcpy_generic"
        copy, move = row("__memcpy_generic"), row("__memmove_generic")
        self.assertEqual(audit.memory_functions(stem, [copy, move]), {
            "__memcpy_generic": b"a" * 16, "__memmove_generic": b"a" * 16,
        })
        for rows in ([copy], [copy, copy, move], [copy, row("__memmove_generic", True)],
                     [copy, move, row("other")], [copy, row("__memmove_sve")]):
            with self.assertRaises(ValueError):
                audit.memory_functions(stem, rows)

    def test_thunderx2_replays_the_page_crossing_and_all_relative_table_entries(self):
        code = bytearray(1748)
        code[632:640] = bytes.fromhex("06000090 c6000091")
        linked = code.copy()
        linked[632:640] = bytes.fromhex("a6050090 c6400391")
        offsets = [0x5a6f80 + 724 + 64 * i - (0x65b0d4 + 4 * i) for i in range(15)]
        table = struct.pack("<16i", 0, *offsets)
        changes = [(".text", 696, 275, ".rodata", 0), (".text", 700, 277, ".rodata", 0)]
        changes += [(".rodata", 4 * i, 261, ".text", 660 + 64 * i) for i in range(1, 16)]
        self.assertEqual(audit.replay_thunderx2(code, changes[::-1]), (linked, table))
        for entry in changes:
            missing = [r for r in changes if r != entry]
            for bad in (missing, changes + [entry], missing + [(*entry[:-1], entry[-1] + 4)],
                        missing + [(*entry[:2], 283, *entry[3:])]):
                with self.subTest(entry=entry), self.assertRaises(ValueError):
                    audit.replay_thunderx2(code, bad)
        for offset in (632, 636):
            bad = code.copy()
            bad[offset] ^= 1
            with self.assertRaises(ValueError):
                audit.replay_thunderx2(bad, changes)

    def test_thunderx2_requires_one_relocated_member_from_libc(self):
        member = ("libc.a", "memcpy_thunderx2.o", None, b"", True)
        for rows in ([], [member, member], [("libm.a", *member[1:])], [(*member[:-1], False)],
                     [(member[0], "memcpy_generic.o", *member[2:])]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                audit.verify_thunderx2(b"", {audit.THUNDERX2_COPY: rows}, {})

    def test_thunderx2_routes_only_the_relocated_copy_to_separate_verification(self):
        move = ("STT_FUNC", "__memmove_thunderx2", 32), None, b"m" * 32, False
        copy = ("STT_FUNC", "__memcpy_thunderx2", 1748), None, b"c" * 1748, True
        self.assertEqual(audit.memory_functions("memcpy_thunderx2", [move, copy]),
                         {"__memmove_thunderx2": b"m" * 32})
        for rows in ([move], [move, copy, copy], [move, (*copy[:3], False)], [copy]):
            with self.assertRaises(ValueError):
                audit.memory_functions("memcpy_thunderx2", rows)

    def test_string_code_requires_one_exact_archive_member_and_symbol(self):
        data = b"A" * 16
        rows = [{"archive": "libc.a", "member": "strncmp.o", "symbol": "strncmp",
                 "length": len(data), "sha256": audit.digest(data)}]
        audit.check_string_code("strncmp", "strncmp", data, rows)
        for key, value in (("archive", "libm.a"), ("member", "strcmp.o"), ("symbol", "__strncmp"),
                           ("length", 52), ("sha256", "a" * 64)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                audit.check_string_code("strncmp", "strncmp", data, [{**rows[0], key: value}])
        for other in ([], rows * 2):
            with self.assertRaises(ValueError):
                audit.check_string_code("strncmp", "strncmp", data, other)

    def test_string_assembly_compares_the_function_without_alignment_padding(self):
        from tempfile import TemporaryDirectory
        source = b"""#include <sysdep.h>
.rep 9
nop
.endr
ENTRY_ALIGN(strncmp, 0)
ret
END(strncmp)
"""
        with TemporaryDirectory() as directory:
            compiled = audit.assemble_string(Path(directory), "strncmp", source)
            self.assertEqual(compiled, bytes.fromhex("1f2003d5c0035fd6"))
            for bad in (source.replace(b"ret", b"bl elsewhere"), source.replace(b"strncmp", b"strcmp")):
                with self.assertRaises(ValueError):
                    audit.assemble_string(Path(directory), "strncmp", bad)
