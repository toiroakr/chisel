# Manyan 0.33.2 Linux runtime audit

> This is a record about the Linux executables of Manyan 0.33.2, which
> versions of Chisel up to 0.9.37 download. Chisel now takes 0.38.2, whose
> archives bring the author's own `THIRD-PARTY-NOTICES`, and no longer runs
> this audit. The workflow, scripts and evidence named here are at commit
> [`2939470`](https://github.com/toiroakr/chisel/tree/2939470e886847ce19601cc732439a800944a6b5).

The read-only audit compares the Linux Manyan executables pinned by Chisel
with selected static archives from the x64 and ARM64 Ubuntu runner package
versions investigated in [#543](https://github.com/toiroakr/chisel/issues/543#issuecomment-8026101017).
It checks the bytes of the executable, release archive, Ubuntu binary packages,
source descriptors, and all source payloads named by those descriptors.
The observation stage reads the packages without installing them or running
their binaries. The separate relink stage runs the extracted compiler and
its helper programs. Neither stage runs the Manyan executables.

For each function of at least 16 bytes, the audit requires a unique symbol name
and size across the five inspected archives and in the executable. It also
requires a corresponding ELF file marker, a relocation-free range in the
candidate function, and exact function bytes. The report distinguishes local
symbols with matching file context from matches supported by a file marker
elsewhere in the executable's symbol table.

| Architecture | `libc.a` | `libm-2.39.a` | `libgcc.a` | `libgcc_eh.a` | Distinct archive members |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 70 | 2 | 0 | 12 | 29 |
| ARM64 | 209 | 15 | 3 | 9 | 117 |

### Reassembling x64 string and memory functions

The x64 audit checks another 22 functions with a combined symbol size
of 13,358 bytes. The archive objects lack the source markers used in
the first table, so these comparisons are separate from its 84 matches.

The audit takes 22 assembly units and 14 included files from the glibc
2.39 x86-64 multiarch directory. It also reads the register and vector
return macros from the x86-64 `sysdep.h`. A small harness supplies
function boundaries, branch labels and ISA selection. Clang assembles
each unit in a temporary directory with system includes disabled.
The audit only reads the resulting objects.

For each unit the reassembled function, the corresponding member of
Ubuntu's `libc.a` and the pinned Manyan executable must agree on the
function type, symbol name, size and bytes. The two object ranges must
be free of relocations. The comparison rejects ambiguous matches and
records each length and SHA-256 in `x86Assembly` under the original
glibc payload. The function bodies can be reproduced with these inputs.
This leaves the original compiler settings and runtime dispatch choices
unknown.

The shared Linux notice file preserves 20 opening notices from those
37 inputs, including the vector headers and the included implementation
of `strrchr`. The other 17 inputs have no copyright line.

### Additional function source notices

The audit checks a subset of the `libc.a` matches against an explicit list
of 45 member names. The x64 report has 24 matching symbols in ten of
these members. ARM64 has 75 in 44. Nine members occur in both reports.
Aliases can share code, so these counts do not measure distinct byte ranges.

The supplement includes the leading notices of 46 same-stem glibc C
sources (two for `libc-tls.o`), six related headers and two included C
files. The AArch64 `libc-tls.c` includes `csu/libc-tls.c`. The locale
variants `strcasecmp_l.c` and `strncase_l.c` include `strcasecmp.c` and
`strncase.c` respectively. Only the locale variants count as matched
members here. The six headers cover tunables, hashing, collation, file
change detection, locking and loop unrolling.
`tsearch.o` contains matching tree traversal functions on both targets.
The [audit script](https://github.com/toiroakr/chisel/blob/2939470e886847ce19601cc732439a800944a6b5/scripts/observe-manyan-linux-runtime.py) lists the
comparison paths in `FUNCTION_NOTICES`. It checks the member sets separately
from the source text. A matching name and object range cannot establish
which source revision or header the original compiler used.

### Numeric routines and syscall wrappers

The audit checks a separate group of 19 archive members. On x64, only
`libm-2.39.a(math_err.o)` matches in this group. On ARM64 all 19 match.

| Archive | ARM64 members | Comparison inputs |
| --- | ---: | --- |
| `libc.a` | 12 | Seven GNU MP operations under `stdlib/` and five IEEE 754 conversion sources for binary32, binary64 and binary128 |
| `libc.a` | 3 | The syscall template and AArch64 Linux definitions for the PID, UID and GID wrappers |
| `libm-2.39.a` | 4 | `e_sqrt.c`, `lgamma_product.c`, `math_err.c` and the AArch64 `s_llround.c` |

The supplement also includes the leading comments from `stdlib/gmp.h`,
`stdlib/gmp-impl.h` and `stdlib/longlong.h`. The latter is distinct from
the GCC header. The glibc syscall lists name `getpid`, `getuid` and
`getgid` with the `Ei:` signature. Each 16-byte wrapper has two matching
names in the ARM64 report. The AArch64 setting `USE_SQRT_BUILTIN`
selects the builtin path in the comparison source. The matches do not
establish use of the generic square root algorithm or identify the
compiler's exact inputs.

## Read-only data

The same comparison also checks named ELF `STT_OBJECT` symbols, separately
from functions. Both sections must be allocated, file-backed `SHT_PROGBITS`
without write, instruction, TLS, compression or exclusion flags. In the
executable the entire section must map at the corresponding file offset
in a readable, non-writable load segment. Zero-filled storage is excluded.
To filter out simple padding and low-diversity patterns, each candidate
must contain at least four distinct byte values.

The audit uses the same 16-byte minimum, file context, archive relocation
exclusion and exact byte comparison as for functions. The name and length
must identify a single eligible object on each side. The `readOnlyObjects`
entries record the symbol, archive member, file markers and byte digest.
The separate member counts can overlap with the function inventory.

| Architecture | `libc.a` | `libm-2.39.a` | Distinct members | Objects with local file context |
| --- | ---: | ---: | ---: | ---: |
| x64 | 114 | 3 | 40 | 92 |
| ARM64 | 121 | 7 | 47 | 92 |

These matches include the C locale transliteration tables from
`C-ctype.o` on both targets. No data objects from the other three archives
met the criteria. This does not exclude other runtime contributions.

## ARM64 string functions

The ARM64 audit reassembles eight files under `sysdeps/aarch64` in the
verified glibc 2.39 source tarball. It uses Clang targeting little-endian
AArch64 Linux without system includes. A minimal `sysdep.h` models the
64-bit argument macros and the non-BTI entry instruction (`nop`).
It leaves out alias declarations and hidden-symbol directives.
The audit never runs the resulting code.

| Source | Function | Bytes |
| --- | --- | ---: |
| `memcmp.S` | `memcmp` | 456 |
| `strchr.S` | `strchr` | 172 |
| `strchrnul.S` | `__strchrnul` | 144 |
| `strcmp.S` | `strcmp` | 308 |
| `strcpy.S` | `strcpy` | 300 |
| `strncmp.S` | `strncmp` | 480 |
| `strnlen.S` | `__strnlen` | 184 |
| `strrchr.S` | `strrchr` | 288 |

For each file the audit requires one relocation-free function with the
expected name. Its size and SHA-256 must equal the existing match between
the corresponding `libc.a` member and the executable. Counting each
function once gives 2,332 bytes. This excludes the nine padding instructions
before `strncmp` and avoids double counting aliases such as `bcmp`.
The extra check leaves the signed comparison format unchanged. Matching
these ranges cannot establish the original build flags, the provenance
of other functions or the obligations for static redistribution.

### ARM64 memory and CPU-specific implementations

The same audit checks 25 additional relocation-free functions in 21
archive members. It reassembles the sources under `sysdeps/aarch64` with
the minimal header above. The CPU-specific sources use the libc and SVE
assembler paths. The model aligns ordinary entries to 64 bytes, respects
explicit entry alignment and lets the A64FX files suppress the entry NOP.
Alignment matters for branches between two functions in the same file.
The comparison covers the following 5,776 bytes, excluding gaps between
functions.

| Source stem under `multiarch/` unless indicated | Function bytes in the executable |
| --- | --- |
| `memchr_generic`, `memchr_nosimd` | 196, 224 |
| `memcpy_a64fx` | 552 copy, 308 move |
| `memcpy_generic` | 316 copy, 176 move |
| `memcpy_mops`, `memmove_mops` | 24, 24 |
| `memcpy_sve` | 236 copy, 192 move |
| `memcpy_thunderx` | 636 copy, 20 move |
| `memcpy_thunderx2` | 32 move only |
| `memset_a64fx`, `memset_emag`, `memset_generic` | 392, 224, 492 |
| `memset_kunpeng`, `memset_mops`, `memset_zva64` | 256, 24, 292 |
| `strlen_asimd`, `strlen_generic` | 304, 140 |
| `../stpcpy` | 336 |
| `../__mtag_tag_region`, `../__mtag_tag_zero_region` | 176, 176 |
| `../dl-tlsdesc` | 28 for `_dl_tlsdesc_undefweak` |

For memory tagging the audit enables `USE_MTAG`. Both notice blocks retain
the original HTTP license URL. The static TLS descriptor comparison uses
eight-byte pointers, suppresses unwinding directives and supplies empty
`tls.h` and `tlsdesc.h` inputs. It excludes the 12-byte
`_dl_tlsdesc_return` below the matching threshold.

The 21 assembly units include five additional shared inputs (`memchr.S`,
`memcpy.S`, `memset.S`, `memset-reg.h` and `strlen.S`) and reuse the
already covered `strcpy.S`. The supplement preserves the 26 leading
comments. The presence of several implementations in the executable cannot
tell us which one a particular CPU runs.

### ThunderX2 copy and jump table

The original selection of 25 functions counts only the 32-byte move
routine in `memcpy_thunderx2.o`. The copy routine in the same object
needs two instructions fixed up at link time. The audit checks it
separately against the pinned Linux ARM64 executable.

Both Clang's reassembly of `multiarch/memcpy_thunderx2.S` and Ubuntu's
`libc.a` member must have the same 1,748 copy bytes starting at offset
64, a zero-filled 64-byte `.rodata` section and the same 17 relocations
for these two sections. The copy bytes before relocation have SHA-256
`8a5f96f41326ea21e3f921882d04e080272e0ba95f8f634f56b27e9d5bc74ff5`.

The copy function starts at `0x5a6fc0`. Its `ADRP` at offset 632 is
on the next page. The audit uses that instruction's page to reconstruct
the high part of the table address. The following `ADD` supplies the
low 12 bits. Together they point to `0x65b0d0` in read-only data.
The first word stays zero. For each of the 15 `R_AARCH64_PREL32`
entries, subtract the address of the entry from its target address.
The targets start at offset 724 in the object's text and advance by 64.

The audit compares the entire copy routine and table at those addresses.
The resulting SHA-256 digests are
`01024692abb6721f7f3c2f5e6d9735da487724ac54c8c36c0027dbbc9e7bcf1d`
and `cbe3393ec09b4fb293b04340a24493c0c05dd4324f628ab953fcc2bb23f68bae`,
respectively. This adds no entries to the relocation-free or direct
branch counts. The existing supplement already includes the source
notice. The comparison cannot identify which CPU runs this routine.

## Direct branch comparisons

The read-only workflow also writes `manyan-calls.json` using the same
executable and archive members. Pass `--calls PATH` to the observation
script to save the full records. The script always checks the records,
even when it does not write a separate file. The Linux Manyan SPDX
observation includes their digest and three counts under
`ubuntuArchiveComparison.branchComparison`. Earlier observations
without this field cover the relocation-free comparison only.

Each comparison requires a function of at least 16 bytes, a unique name
and size on both sides, and the file marker checks above. For each direct
branch, the target must resolve to a single defined global or weak function
in executable code. The script reconstructs the displacement from the
linked address of that target. It supports x64 PLT32 calls and jumps
with addend −4 and ARM64 CALL26 and JUMP26 with zero addend. A function
with an unsupported relocation in the compared range cannot qualify.
The reconstructed bytes must match the entire linked function.

| Target | Symbol matches | Distinct starts | Archive members | Distinct relocation sites |
| --- | ---: | ---: | ---: | ---: |
| x64 | 152 | 136 | 56 | 572 |
| ARM64 | 355 | 253 | 163 | 497 |

Aliases can share an address or relocation site. Each record contains the
archive member, symbol, address, file offset, size and original and linked
SHA-256 values. Each relocation lists its offset in the function, ELF type,
target name and address. The digest covers the ordered records serialized
with Python's `json.dumps(records, sort_keys=True, separators=(",", ":"))`.
To check the signed summary, compare that digest with `recordsSha256`
and check the executable digest against `executableSha256` in the parent
comparison. Count all records for `symbolMatches`, distinct addresses for
`functionStarts` and distinct sums of address and relocation offset for
`branchSites`. The enclosing report digest includes this summary.

The observations use the executable's own symbol addresses. They cannot
identify the historical build inputs or settle redistribution terms.

### Additional sources for branch comparisons

The supplement includes the leading comments of 53 glibc C files with
the same stems as selected archive members. These include dynamic loader,
NSS, threading and formatted I/O routines. The audit checks the expected
members in `libc.a` for each architecture, including 20 shared members,
seven specific to x64 and 26 specific to ARM64 in this comparison.

| Architecture | Members | Symbol matches | Function starts | Distinct branch sites |
| --- | ---: | ---: | ---: | ---: |
| x64 | 27 | 51 | 45 | 107 |
| ARM64 | 46 | 70 | 59 | 94 |

To reproduce these counts, filter the records in `manyan-calls.json` by
`lib` and `member` using the paths in `BRANCH_NOTICES` with the directory
removed and the suffix changed to `.o`. Apply the counting rules above
to this subset. The branch matches do not establish which source files
or included headers the upstream build used. Both Ubuntu patch series
change `stdio-common/vfscanf-internal.c` and preserve its leading notice.

### Thread cancellation, other branch members and system calls

The additional glibc sources include 45 files whose stems match
`libc.a` members in the ARM64 branch report. Of these, `nptl/unwind.c`
also matches a member on x64. The audit checks the member names against
the branch records independently of the notice comparison. Two further
comments come from `stdio-common/printf-parse.h` and
`stdio-common/vfprintf-process-arg.c`. The wide-character implementation
`vfwprintf-internal.c` defines `COMPILE_WPRINTF` and includes
`vfprintf-internal.c`, whose notice was already in the supplement.

The audit also checks 21 ARM64 system call wrappers in `libc.a`.
Each has two symbols sharing an address and a file offset. The script
compares their names with the strong and weak names in the glibc
`sysdeps/unix/syscalls.list` and `sysdeps/unix/sysv/linux/syscalls.list`
files, giving Linux entries precedence. These lists are comparison inputs.
The supplement already contains the syscall template and AArch64 Linux
definitions.

For each pair, the first 24 bytes encode a NOP, a load of the observed
system call number into X8, SVC, the error test, a conditional branch
and a return. The last four bytes contain the jump to `__syscall_error`
checked by the branch comparison. The 42 records cover 21 distinct
28-byte functions. These checks apply to the exact binary and do not
reconstruct the historical assembler invocation.

## Thread-local storage comparisons

Some archive functions load the offset of a thread-local variable through
the global offset table. A static link can replace that load with instructions
that encode the offset directly. The audit checks the instructions before
and after this change and compares the full function, including any direct
branches. It uses the same symbol, size and file marker checks as the
direct branch comparison.

| Target | Symbol matches | Distinct starts | Archive members | TLS relocation sites | Direct branch sites |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 43 | 32 | 19 | 59 | 123 |
| ARM64 | 225 | 118 | 88 | 288 | 138 |

The two pinned executables each have one 120-byte TLS segment aligned to
eight bytes. The audit requires each referenced variable to have a unique
global TLS definition within that segment. For this layout, the
[thread pointer offsets](https://github.com/llvm/llvm-project/blob/main/lld/ELF/InputSection.cpp)
are the TLS symbol value minus 120 on x64 and plus 16 on ARM64.
For example, `__libc_errno` has symbol value 40 on both targets, giving
offsets −80 and 56.

- On [x64](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/X86_64.cpp),
  the audit accepts a RIP-relative 64-bit MOV with `R_X86_64_GOTTPOFF`
  and addend −4. It reconstructs an immediate MOV to the same register.
- On [ARM64](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/AArch64.cpp),
  it requires adjacent ADRP and LDR instructions with the same register,
  symbol and zero addends. The two [initial-exec relocations](https://github.com/ARM-software/abi-aa/blob/main/aaelf64/aaelf64.rst)
  (541 and 542) become a MOVZ and MOVK pair. Each pair counts as two
  relocation sites.

The existing `records` array in `manyan-calls.json` still covers only
direct branches. `tlsRecords` uses the same format and digest procedure.
For a TLS relocation the fourth field is a signed thread pointer offset.
The corresponding `tlsComparison` in the Linux observation counts distinct
instruction fields across both TLS and branch relocations as
`relocationSites`. No function start in this group appears in the
direct-branch-only group for either pinned executable.

The 96 distinct archive members across the two TLS reports must match
implementation file stems in the glibc notice list or the wrapper inputs
below. A header alone cannot satisfy this check. For example, the ARM64
report contains `__syscall_error` from `sysdep.o`. The supplement includes
both `sysdeps/unix/sysv/linux/aarch64/sysdep.c` and its namesake header.
For `vfwprintf-internal.o` the check requires the included
`vfprintf-internal.c`. For `w_sqrt.o` it requires both `w_sqrt_template.c`
and `w_sqrt_compat.c`. A filename match is a cross-check of the inventory
and does not establish source provenance.

The 88 additional source notices include both the x64 and common Linux
signal implementations, resolver and DNS code, and files included by
wrappers. For example, the Linux `remove.c` includes the POSIX implementation,
and `sgetspent_r.c` and `sgetsgent_r.c` include `nss/nss_files/files-parse.c`.
The square root notices cover both the template and compatibility wrapper
as comparison inputs. Function bytes alone do not identify which source
alternatives the historical build used.

Twelve of the additional notices cover implementation files referenced
by literal includes. Examples include `nss/nss_files/files-XXX.c` and
`malloc/dynarray-skeleton.c` in `files-hosts.c`, the iconv loop and
skeleton, and the x64 `__longjmp.S` implementation. The audit checks
literal single-line includes of `.c` and `.S` files in the reviewed
glibc inputs, including conditional references. Each referenced
implementation must be present in the inventory. The audit first checks
the explicit rules in `NONLOCAL_IMPLEMENTATIONS`, keyed by the including
file, delimiter and filename. For example, `sysdeps/x86_64/varshift.c`
quotes `multiarch/varshift.c` relative to its own directory.

For the other paths, `../` and `./` are relative to the including file.
Other names with a slash are relative to the source root. For example,
the AArch64 wrapper `sysdeps/aarch64/libc-tls.c` cannot satisfy its own
reference to `csu/libc-tls.c`. A quoted filename without a directory
requires a sibling file unless an explicit rule applies.

The explicit rules for filenames without a directory cover these cases.

- `stdlib/strtod_nan.c`, `stdlib/strtof_nan.c` and `stdlib/strtold_nan.c`
  include `<strtod_nan_main.c>` from `stdlib`.
- `intl/dcigettext.c` quotes `tsearch.c`, covered by `misc/tsearch.c`.
- `elf/dl-support.c` references `dl-procinfo.c` for which the inventory
  requires all three reviewed inputs under `sysdeps/unix/sysv/linux/aarch64`,
  `sysdeps/x86_64` and `sysdeps/x86`. It also requires the x86-64
  `dl-procruntime.c` and Linux `dl-vdso-setup.c`.
- The x86-64 Linux `____longjmp_chk.S` requires `sysdeps/x86_64/__longjmp.S`.

New bare angle-bracket references require review. These inventory
rules do not expand macros, reconstruct the compiler search path or
identify which branch the build selected.

## Ubuntu glibc patches

The audit reads `debian/patches/series` from the verified Ubuntu glibc
source package. It replays the listed patches in order with `git apply`
in a temporary directory containing only the 712 original glibc files
used for the notice comparison. It filters each patch to those paths.
No package build scripts run.

| Package | Target | Series entries | Files with changed bytes |
| --- | --- | ---: | ---: |
| 2.39-0ubuntu8.12 | x64 | 125 | 16 |
| 2.39-0ubuntu8.13 | ARM64 | 134 | 18 |

Every changed file must still begin with the complete notice extracted
from the original file. This includes all three leading comments in
`resolv/nss_dns/dns-host.c` and all four in `resolv/nss_dns/dns-network.c`. The audit also checks a digest of the sorted
JSON mapping from changed paths to SHA-256 hashes of the resulting files.
The existing source descriptor pins cover the patch archives. The check runs
before report generation and adds no fields to the signed observation.

This replay covers only the listed paths and the default series. It does
not reproduce the package build, account for changes made by build scripts
or prove which sources the historical linker used.

## Limits and reproduction

The counts cover exact function and data byte matches. The report does not cover
unmatched code, establish the historical link command or source-to-object
provenance, or determine redistribution terms. The descriptor checks use
pinned hashes and the listed payload hashes. The audit does not verify the
descriptors' OpenPGP signatures.

The [Manyan Linux runtime audit workflow](https://github.com/toiroakr/chisel/blob/2939470e886847ce19601cc732439a800944a6b5/.github/workflows/manyan-linux-runtime-audit.yml)
downloads from the [Ubuntu snapshot archive](https://snapshot.ubuntu.com/)
and the [Manyan upstream release](https://github.com/soasme/manyan/releases/tag/v0.33.2).
It retains the JSON evidence for each architecture. Reproduction from the
repository root requires Python with pyelftools 0.32, GNU Bison 3.8.2, Git with `apply --allow-empty`, `zstd` and `curl`.
Clang must support the Linux target and assembler for each architecture
you check (x86-64 or AArch64). The ARM64 tests also require AArch64 support.

```sh
python3 scripts/observe-manyan-linux-runtime.py amd64 ./audit-inputs --fetch
python3 scripts/observe-manyan-linux-runtime.py arm64 ./audit-inputs --fetch
```

## Source notices

Both architectures must reproduce [the packaged notice file](../licenses/manyan-linux-runtime.txt)
byte for byte from the verified source payloads and the generated parser. Each section starts with
`===== path =====` and a newline, followed by the original bytes and a newline.
The sections are sorted by path. The report records source notice digests under
their originating payloads. The 758 sections cover the following sources.

- glibc 2.39 `LICENSES`, `COPYING` and `COPYING.LIB`
- 20 glibc x64 assembly and header notices from the reassembly check
- 34 glibc ARM64 string, memory, TLS and header notices shared by both Linux caches
- Twelve glibc locale and math table notices listed below
- 54 glibc notices for matched function members and associated files
- 21 glibc notices for numeric routines, headers and syscall wrappers
- 19 glibc notices for double-precision math functions, wrappers and dispatch
- Four glibc notices for the error table generator and its headers
- 31 glibc notices for data objects and associated headers
- 13 glibc notices for additional libc inputs selected in the relink
- 40 Linux system interface candidates and seven POSIX and architecture variants
- 164 additional glibc notices for source candidates with linked code on both targets and ten for included implementations
- 53 glibc notices for the direct branch comparisons
- 47 glibc notices for additional branch members and formatted output
- 38 glibc notices associated with NSS and other read-only objects
- Four glibc conversion alias and locale category notices
- Three glibc decimal conversion notices
- Five glibc loader and allocator notices and twelve stream I/O notices
- Six glibc regular expression notices and one time conversion notice
- 82 glibc notices for thread-local storage comparisons and related files
- Eighteen glibc network source headers, including their additional terms
- Two glibc comments for locale names and wide character conversion
- The glibc plural grammar notice and the generated Bison parser notice
- Eight glibc startup comments, including six file-specific linking exceptions
- 29 GCC runtime comments referencing the GCC Runtime Library Exception
- Twelve GCC source and header comments with file-specific linking permissions
- GCC 13.3.0 `COPYING3` and `COPYING.RUNTIME` inside the nested GCC source archive
- `debian/copyright` in each source package, prefixed by the source package name

Both snapshots supply identical texts despite their different package revisions.
The packaging files describe a broader set of components than the observed
archive members. The audit preserves the supplied terms without deciding which
exceptions apply, or whether further source or relinking materials are needed.

### glibc table notices

The [locale comparison](https://github.com/toiroakr/chisel/issues/543#issuecomment-8045797475)
reconstructed six tables totaling 51,400 bytes on each architecture. The
input files are `C-translit.h.in` and `C-collate-seq.c` under `locale/`.
The notice set also covers the generator `gen-translit.py` and the two
consumers `C-ctype.c` and `C-collate.c`.

The [math comparison](https://github.com/toiroakr/chisel/issues/543#issuecomment-8046210001)
matched seven sequences from `sysdeps/ieee754/dbl-64/` in both executables.
The notices cover `lgamma_neg.c`, `branred.h`, `sincostab.c`, `e_exp_data.c`
and `e_log_data.c`, plus the related `branred.c` and `math_config.h`.
The x64 comparison includes four sequences that lack the symbol or file
markers required by the stricter archive check. Its counts stay unchanged.

The audit extracts each leading notice from the pinned glibc source
archive, including the IBM Accurate Mathematical Library credits.
The twelve files include build inputs. Reproducing these comments does
not establish the historical compiler configuration or resolve the
source and relinking questions.

### Loader, allocator and stream I/O notices

The audit preserves the full leading comment from each file below. The
loader and allocator comments credit the GNU Toolchain Authors alongside
the Free Software Foundation. Each stream I/O comment includes its own
linking exception and the limits on that exception.

| glibc 2.39 source | x64 example | ARM64 example |
| --- | --- | --- |
| `elf/dl-load.c` | `_dl_process_pt_gnu_property` | `cache_rpath` |
| `elf/dl-printf.c` | `_dl_dprintf` | `_dl_dprintf` |
| `elf/dl-reloc.c` | `errstring.1` | `errstring.1` |
| `malloc/malloc.c` | `__malloc_usable_size` | — |
| `libio/fileops.c` | — | `_IO_new_do_write` |
| `libio/genops.c` | `_IO_un_link` | `_IO_un_link` |
| `libio/iofwide.c` | `__libio_codecvt_encoding` | — |
| `libio/strops.c` | `_IO_str_underflow` | `_IO_str_underflow` |
| `libio/vsnprintf.c` | — | `__printf_buffer_flush_snprintf` |
| `libio/wgenops.c` | `_IO_least_wmarker` | `_IO_least_wmarker` |

Each example is a byte match in the archive member with the same stem
as the source. For compiler-generated suffixes such as `.1`, the identifier
in the source is the part before the suffix. The companion header
`malloc/malloc.h` declares `malloc_usable_size` and is included conservatively.
A dash means this comparison found no example. These observations leave
the historical build inputs and applicability of each exception open.

The [x64 branch comparison](https://github.com/toiroakr/chisel/actions/runs/51802486263/artifacts/17855580169)
and [ARM64 branch comparison](https://github.com/toiroakr/chisel/actions/runs/51802486263/artifacts/17855133376)
identify six more stream I/O members. These comparisons check the bytes
outside branch relocations and the branch targets. The supplement preserves
each file's leading comment, including its linking exception.

| glibc 2.39 source | x64 example | ARM64 example |
| --- | --- | --- |
| `libio/iofopen.c` | — | `_IO_new_fopen` |
| `libio/iofread_u.c` | — | `__fread_unlocked` |
| `libio/iogetline.c` | — | `_IO_getline` |
| `libio/pclose.c` | — | `__new_pclose` |
| `libio/vasprintf.c` | — | `__vasprintf` |
| `libio/wfileops.c` | `adjust_wide_data` | `_IO_wfile_xsputn` |

Several names can share one address. For example, the six ARM64 names
for `iofopen.o` identify one function start. The source paths reflect
matching member stems and identifiers in the comparison sources.

### Regular expressions and time conversion

In both archive comparisons, `regex.o` matches include
`peek_token_bracket` in `posix/regcomp.c` and `check_node_accept` in
`posix/regexec.c`. The corresponding byte ranges measure 278 and 331 bytes
on x64 and 384 and 300 bytes on ARM64. Both symbols have local file context.
The translation unit `posix/regex.c` includes these files, `regex_internal.c`,
`regex_internal.h` and the public `regex.h` interface. Five of the six
leading notices credit Isamu Hasegawa.

Both executables match the 52-byte `__mon_yday` table from `mktime.o`.
The ARM64 comparison also matches 224 bytes of `ydhms_diff` with local
file context. The notice from `time/mktime.c` credits Paul Eggert.
These are conservative source associations. The matches do not identify
the historical compiler inputs or show that every included file contributed
executable bytes.

### Network source notices

The audit preserves the complete sequence of leading comments in each
of the following glibc 2.39 files up to the first include directive.
Some files carry additional credits and terms after the initial glibc
notice. These include the Inner Net License, Craig Metz’s credit, Berkeley
notices and terms from Digital Equipment Corporation and the Internet
Software Consortium.

| Source | Matching archive member | Example matched symbol | Targets |
| --- | --- | --- | --- |
| `inet/inet_mkadr.c` | `inet_mkadr.o` | `__inet_makeaddr` | ARM64 |
| `nss/getaddrinfo.c` | `getaddrinfo.o` | `default_labels` | Both |
| `resolv/dn_expand.c` | `dn_expand.o` | `___dn_expand` | ARM64 |
| `resolv/dn_skipname.c` | `dn_skipname.o` | `___dn_skipname` | ARM64 |
| `resolv/inet_addr.c` | `inet_addr.o` | `__inet_aton_exact` | x64 |
| `resolv/inet_pton.c` | `inet_pton.o` | `inet_pton4` | x64 |
| `resolv/res-close.c` | `res-close.o` | `__res_iclose` | ARM64 |
| `resolv/nss_dns/dns-host.c` | `dns-host.o` | `nibblechar.0` | Both |
| `resolv/res-name-checking.c` | `res-name-checking.o` | `binary_hnok` | ARM64 |
| `resolv/res_init.c` | `res_init.o` | `options.0` | Both |
| `resolv/res_mkquery.c` | `res_mkquery.o` | `__res_nopt` | ARM64 |
| `resolv/res_send.c` | `res_send.o` | `sock_eq` | Both |
| `resolv/ns_name_ntop.c` | `ns_name_ntop.o` | `___ns_name_ntop` | ARM64 |
| `resolv/ns_name_pton.c` | `ns_name_pton.o` | `___ns_name_pton` | ARM64 |
| `resolv/ns_name_skip.c` | `ns_name_skip.o` | `___ns_name_skip` | ARM64 |
| `resolv/nss_dns/dns-network.c` | `dns-network.o` | `_nss_dns_getnetbyname_r` | x64 |
| `resolv/res_libc.c` | `res_libc.o` | `__res_init` | ARM64 |
| `resolv/res_query.c` | `res_query.o` | `___res_nquery` | Both |

The member names and source identifiers guide conservative notice selection.
The byte comparisons concern individual archive and executable symbols.
They do not establish a complete mapping of source lines to machine code.

The [x64 branch report](https://github.com/toiroakr/chisel/actions/runs/51799643448/artifacts/17854002816)
adds the two address parsers. On ARM64 the DNS wrappers call
`__ns_name_uncompress` and `__ns_name_skip`, and `__res_nclose` calls
`__res_iclose`. These comparisons count shared addresses once per start.

### Locale names and wide character conversion

The [ARM64 branch report](https://github.com/toiroakr/chisel/actions/runs/51799643448/artifacts/17853529390)
also matches `_nl_explode_name` in `explodename.o` and the shared start
of `__wcrtomb` and `wcrtomb` in `wcrtomb.o`. The corresponding comments
in `intl/explodename.c` and `wcsmbs/wcrtomb.c` credit Ulrich Drepper
and the GNU Toolchain Authors respectively.

### Conversion aliases and locale category names

The audit reconstructs two more read-only objects from the verified
glibc 2.39 source archive. Each symbol must occur once in the observed
object matches for each architecture, with the expected archive, member,
length and digest.

| Symbol in `libc.a` | Member | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| `builtin_aliases` | `gconv_conf.o` | 999 | `c594a47a99ce958ec3c40b78ec80951604aa94dd745ce4e8a67183c5d368a7ae` |
| `_nl_category_names` | `setlocale.o` | 137 | `6fa092edb14ad3d9a0c336e5fdb5503e7201bb1cf810e093649d2cb8c07b221b` |

For both little-endian targets, take the 36 alias pairs in
`iconv/gconv_builtin.h` in declaration order. Follow the expansion in
`iconv/gconv_conf.c`. Terminate each source and destination string with
a zero byte and add one final zero for the C string literal. For
`locale/setlocale.c`, concatenate the 12 category names in
`locale/categories.def` order, each with its own zero terminator.

The packaged notice retains the first comment from all four files.
These comparisons identify matching data in the two executables and
the Ubuntu archive members. They do not establish the historical build
inputs or which conversion routines executed.

### Name Service Switch and other read-only objects

The two Linux executables contain the same two Name Service Switch
(NSS) arrays. Reconstruct them from the glibc 2.39 definitions in source
order, rejecting duplicates, unsorted names and names without room for a
terminating zero. Each row contains the ASCII name followed by zero bytes
up to the width used by the corresponding C declaration. The audit requires
one matching object per symbol in the given libc.a member, including its
length and SHA-256.

| Definitions | Member and symbol | Rows × bytes | SHA-256 |
| --- | --- | ---: | --- |
| `nss/databases.def` | `nss_database.o`, `nss_database_name_array` | 17 × 14 | `291231221477e28e46cbcd3bf963df6b0e7c4f5480fcaaebc7d48ba7c66692ef` |
| `nss/function.def` | `nss_module.o`, `nss_function_name_array` | 64 × 19 | `8a8f0f8a59c66bfeaca5fa4f3558dafc6e7c753d22f8040f2c85bb48c690256b` |

The 38 files in `READ_ONLY_NOTICES` include these definitions and their
two consumers. The other 34 preserve additional notices associated with
the observed members, including the loader and CPU tables, locale
loading, name resolution, threading, error and digit strings, and time
zone data. Both caches include the union of the two architectures.
For example, the wide printf wrapper includes `stdio-common/vfprintf-internal.c`,
and the x86-64 processor definitions include `sysdeps/x86/dl-procinfo.c`.
The wrappers without their own copyright blocks contribute no separate
notice. These associations are conservative. The byte reconstruction
above applies only to the NSS arrays. Member names alone cannot establish
which other sources or paths the original linker retained.

### Locale loader tables

The source audit also recompiles the category counts and item type
declarations in `locale/loadlocale.c`. It uses the category identifiers
from `locale/bits/locale.h`, the GNU item enumeration in `locale/langinfo.h`,
the value type enumeration in `locale/localeinfo.h` and the original
`locale/categories.def`. Clang targets each Linux architecture with
system includes disabled. The audit supplies the public category aliases
and models a 64-bit unsigned long for size_t. It never executes the object.

The following objects must occur exactly once without relocations in
the rebuilt data. The audit compares each length and SHA-256 with the
existing match between `libc.a(loadlocale.o)` and the executable.

| Symbol | x64 bytes | ARM64 bytes |
| --- | ---: | ---: |
| `_nl_category_num_items` | 104 | 104 |
| `_nl_value_type_LC_COLLATE` | 76 | 76 |
| `_nl_value_type_LC_CTYPE` | 344 | 344 |
| `_nl_value_type_LC_MONETARY` | 184 | 184 |
| `_nl_value_type_LC_TIME` | 636 | 636 |
| `_nl_value_type_LC_NUMERIC` | — | 24 |
| Total | 1,344 | 1,368 |

The numeric table has no qualifying x64 match in the pinned report.
Its absence from this comparison cannot establish that the x64 executable
lacks equivalent data.

### Decimal conversion tables

For each target, the audit reconstructs three tables using the 64-bit limb
layout in glibc 2.39. It requires exactly one read-only symbol of the given
name and length in the executable and one in the inspected archives. The
archive copy must have no overlapping relocation. Both must equal the
reconstructed bytes.

| Symbol | Member of libc.a | Bytes |
| --- | --- | ---: |
| `__tens` | `fpioconst.o` | 13,800 |
| `_fpioconst_pow10` | `fpioconst.o` | 360 |
| `_tens_in_limb` | `tens_in_limb.o` | 160 |

The notice includes the leading comments from `stdlib/fpioconst.c`,
`stdlib/fpioconst.h` and `stdlib/gen-fpioconst.c`. For each exponent
from 2⁰ through 2¹⁴, the generator stores one zero limb followed by the
little-endian limbs of ten raised to that exponent. Each index record
holds the limb offset and count and two bit lengths. The second length
uses the preceding decimal power and is zero in the first record.
`stdlib/tens_in_limb.c` defines zero followed by 10¹ through 10¹⁹
and has no separate copyright comment.

The report records these comparisons under `decimalTables`. ARM64 has
matching ELF file markers and already counts all three objects in
`readOnlyObjects`. The x64 executable lacks both markers, so those
matches stay outside the file-based counts. Byte identity alone cannot
establish which object supplied the constants.

### Plural expression parser

The audit runs GNU Bison 3.8.2 on the checksum-pinned
`glibc-2.39/intl/plural.y` in a temporary directory. It reads the generated
C as data without compiling it. Each of the five signed byte arrays must
match a read-only object in both `libc.a(plural.o)` and the corresponding
Manyan executable, including the local file context.

| Table | Bytes on each architecture |
| --- | ---: |
| `yytranslate` | 263 |
| `yypact` | 27 |
| `yydefact` | 27 |
| `yytable` | 57 |
| `yycheck` | 57 |

The report records the grammar and generated notice digests under
`pluralParser`. The packaged notice retains the original glibc credit,
the Bison skeleton credit and the full special exception. The generated
section is labeled separately because the Ubuntu glibc source archive
contains the grammar only. These 431 matching bytes per executable
do not identify the historical Bison version or establish how much of
the parser skeleton survived compilation.

### GCC runtime source comments

For [the original signed-index audit](https://github.com/toiroakr/chisel/actions/runs/51656702966)
the byte comparisons found 12 functions in two `libgcc_eh.a` members on x64.
ARM64 had nine in the same two members and three in `libgcc.a`. The Ubuntu
objects inspected here have no source file symbol or debug sections. The
following mapping uses the member names, functions, build rules and include
relationships from the nested `gcc-13.3.0.tar.xz` in the verified GCC source
package. Paths below are relative to `libgcc/`.

| Member | Reviewed source candidates | Evidence |
| --- | --- | --- |
| `unwind-dw2.o` | `unwind-dw2.c`, `unwind.inc` | `_Unwind_GetIPInfo` and the included `_Unwind_DeleteException` |
| `unwind-dw2-fde-dip.o` | `unwind-dw2-fde-dip.c`, `unwind-dw2-fde.c`, `unwind-dw2-btree.h` | The include chain supplies `frame_downheap`, `get_pc_range` and the x64 tree operations |
| `_divdi3.o`, `_moddi3.o` | `libgcc2.c`, `libgcc2.h` | The double-word macros explain the ARM64 symbols `__divti3` and `__modti3` |
| `sfp-exceptions.o` | `config/aarch64/sfp-exceptions.c` | `config/aarch64/t-softfp` adds this source, which defines `__sfp_handle_exceptions` |

The two unwind objects are listed in `config/t-eh-dw2-dip`. In the Ubuntu
packaging archives for both revisions, I checked the old and new filenames
in unified diffs under `debian/patches/`. None named the eight files above.
The conditional cross-build patches do touch related files, including
`unwind-generic.h` and `Makefile.in`. This check cannot reconstruct the
historical build configuration or rule out indirect changes.

The audit takes each complete leading copyright comment, including author
credits and the reference to the GCC Runtime Library Exception. The union
is shipped on both architectures. The comments supplement the full
license texts. This mapping does not establish all retained sources or
whether a particular compilation qualifies for an exception.

The ARM64 branch comparison also identifies `libgcc_eh.a(unwind-c.o)`
through `__gcc_personality_v0` and `base_of_encoded_value`. This object
is separate from the glibc thread cancellation routines in `unwind.o`.
The supplement includes the upstream comments in `libgcc/unwind-c.c`,
`libgcc/unwind-pe.h` and `libgcc/unwind-generic.h`. The last is a candidate
for the included `unwind.h`.

Among the unified diff headers in both GCC packaging archives, only
`debian/patches/cross-fixes.diff` names one of these three files. The
audit reads that patch from each verified archive and applies it only
to the upstream header in a temporary directory. The leading notice
must stay intact and the entire patched file must match the reviewed
digest. To reproduce the comparison, copy the verified upstream header
to `src/libgcc/unwind-generic.h` in an empty directory and run
`git apply --include=src/libgcc/unwind-generic.h cross-fixes.diff` there.
The result has SHA-256
`108a84e58e7212d5e66cc9b4c5df894fa2c055d7b03f2a73f536792df9e803ae`.
The diff adds a guard for `inhibit_libc` within the IA-64 conditional
and preserves the leading notice. This does not establish which patches
or configuration the original GCC build used.

### Relinking the two Linux executables

Both upstream [x64](https://github.com/soasme/manyan/actions/runs/51010496171/job/157485389153)
and [ARM64](https://github.com/soasme/manyan/actions/runs/51010496171/job/157485389195)
logs show a final static build with profile use enabled. GCC reported a
missing profile for each of the two translation units. The
[relink check](https://github.com/toiroakr/chisel/blob/2939470e886847ce19601cc732439a800944a6b5/scripts/manyan_relink.py) uses an empty profile location
and requires that diagnostic on each compilation. It uses the unmodified
Manyan 0.33.2 sources, before any Windows patch.

On a matching Ubuntu 24.04 host, use the ELF audit environment described
above with the system GNU assembler and linker, GCC runtime dependencies,
`gpgv`, the Ubuntu archive keyring and `dpkg-deb`. Run from the repository
root with fresh output files.

```sh
set -e
arch=$(dpkg --print-architecture)
python3 scripts/observe-manyan-linux-runtime.py "$arch" ./audit-inputs --fetch > observation.json
python3 scripts/verify_ubuntu_snapshot.py "$arch" ./audit-inputs observation.json --relink manyan-relink.json > ubuntu-snapshot.json
```

The relink stage extracts the compiler, preprocessor, development packages
for GCC and glibc, and Linux headers from the same signed index into
temporary storage. It compiles two objects, links them against the
extracted runtime, and checks the SHA-256 of the entire executable.
It rejects linker map LOAD entries outside the extracted root and the
two compiled objects. On ARM64 the linker also emits a synthetic
`LOAD linker stubs` entry. The check accepts this exact entry only when
there is no file or symlink at that name. The executable is never run or
uploaded.

The additional report identifies the sources, packages, host binutils
version, object hashes, linker inputs and executable. A matching rebuild
establishes one way to obtain those bytes. It cannot identify every
original build input, establish which archive members survived, or
determine the terms applicable to redistribution.

### Relink with a different static runtime

The audit copies only the two compiled Manyan objects into a second,
empty directory. There it links them again with the same static runtime,
without compiling any sources or producing a map. The resulting
`objectOnlySha256` must equal the complete executable hash.

A separate control uses a disposable copy of glibc's `libc.a`. The
`_nl_C_LC_CTYPE_width` table has 92 bytes in both builds. The check
requires the verified `C-ctype.o` member to occur once in the archive
and the complete table from the executable to occur once in that member.
It flips the low bit at zero-based table index 80 in the copy, supplies
that directory first with `-L.` and links the same two Manyan objects.
Only the corresponding byte at the recorded executable offset and the
20-byte GNU build ID payload may differ. Both must change. The
`runtimeProbe` report records the two file offsets and the SHA-256
of each modified file. Neither file is run, exported or uploaded.
This tests substitution of one runtime input, without testing whether
the modified program would work.

To keep the inputs locally, use a fresh report path and a new directory.
After the observation above, run the following on the same architecture.

```sh
python3 scripts/verify_ubuntu_snapshot.py "$arch" ./audit-inputs observation.json \
  --relink saved-relink.json --save-relink-inputs ./manyan-inputs > saved-snapshot.json
python3 scripts/manyan_relink.py "$arch" ./manyan-inputs
```

The last command works offline with the audit Python environment
(`pyelftools` from [the pinned requirements](../scripts/elf-audit-requirements.txt))
and a compatible Linux host with `/usr/bin/cc` and static libraries.
It checks the saved directory against the repository pins for both
architecture-specific objects, both Manyan C sources, both headers and
the license. Extra entries, missing files, symlinks and changed bytes
fail before linking.

The check copies only the two verified objects into an empty temporary
directory and links them with the host runtime. It checks the ELF machine,
a file-backed executable entry point and the absence of interpreter and
dynamic segments. It prints the result's SHA-256 and `matchesUpstream`.
Different host libraries can produce different bytes. The earlier snapshot
reproduction still requires an exact match.

The hosted audit runs this check on both Linux architectures. It never
executes the temporary program and uploads only the audit JSON reports.
To keep a local executable, choose a fresh output path outside the saved
directory and run the link separately with your own compatible compiler
driver, startup files and libraries.

```sh
cc -static -pthread manyan-inputs/manyan.c.o manyan-inputs/manyan-std.c.o -lm -o manyan-local
```

### Archive members selected during the rebuild

The audit compares two records from the same GNU linker invocation.
The first table of the map describes each selected archive member as
`archive(member)`. With tracing enabled twice, the linker prints
`(archive)member` on standard output. The records must agree in order
and both must resolve to the archives in the list of loaded files.
They describe the same link and share a source of information.

The `selectedMembers` field of `manyan-relink.json` groups the selected
objects by archive path. Each entry gives the SHA-256 of the unmodified
ELF member extracted from the archive. Missing, duplicate and ambiguous
entries fail the check. Selection alone does not show that a particular
section survived or identify the source file that produced its bytes.

### Archive code in the rebuilt executable

The `linkedText` list in `manyan-relink.json` describes nonempty,
allocated executable sections of the selected archive members. Each row
identifies the archive, member and input section and gives the virtual
address, file offset and byte count in the rebuilt executable. The input
digest covers the relocatable section. The linked digest covers the final
bytes, which can differ after relocation.

The check reads the live memory map after the discarded sections and
matches each input to the selected object and its section size. It rejects
unmatched or overlapping ranges. For a named, nonempty symbol in the input,
the possible section addresses are the final addresses of symbols with
the same name, type and size in the output text section, minus the input
symbol offset. The map address must occur in every nonempty set and at
least one set must exist. `symbolCandidates` counts addresses in the
intersection. When several addresses remain, the map distinguishes them.

Hash the indicated ranges of the corresponding pinned upstream executable
to check the linked digests. The ranges include any internal padding and
can overlap the separate function comparisons. They exclude unmapped
alignment gaps between sections, startup files outside the archives and
the two application objects. These observations describe the reproducible
link. They do not identify every source or establish the build history.

### Matching data objects outside the code comparison

For selected archive members without an entry in `linkedText`, the relink
also compares nonempty `STT_OBJECT` symbols to the rebuilt executable.
Each match needs exactly one output object with the same name and size.
Both ranges must be in allocated, non-executable `SHT_PROGBITS` sections.
The comparison skips input sections with relocations and all-zero objects.
It compares the full bytes at the two symbol addresses.

The `matchingObjects` list gives each matching output range once, with
the input archive and member, symbol names, address, file offset, size
and SHA-256. For example, `in6addr_loopback` and `__in6addr_loopback`
are aliases for the same 16 bytes. Overlaps and changes to the pinned
inventory fail the check. To reproduce the inventory hash, serialize the
array in file offset order using Python's `json.dumps` with sorted keys
and separators `(",", ":")`, encode as UTF-8 and hash with SHA-256.

| Target | Members with matches | Symbols | Distinct ranges | Bytes |
| --- | ---: | ---: | ---: | ---: |
| x64 | 19 | 48 | 47 | 82,334 |
| ARM64 | 18 | 47 | 46 | 80,255 |

These observations include matches from the separate read-only data
comparison. Do not add the totals. Short constants and pooled strings
can have other sources. Even an exact match cannot establish unique
provenance, and the comparison excludes objects requiring relocation.

### Relocated objects and zero-initialized storage

Subtract the archive and member pairs in `linkedText` and `matchingObjects`
from `selectedMembers` in the [reference reports](https://github.com/toiroakr/chisel/actions/runs/51995721072).
On each target the same 22 members remain. [The check](https://github.com/toiroakr/chisel/blob/2939470e886847ce19601cc732439a800944a6b5/scripts/manyan_static_data.py)
reads their nonempty object and TLS definitions and finds a unique
output symbol with the same name, type and size. For TLS symbols, add the
TLS segment base to the symbol value before looking up section bytes.

Fifteen members contain 4,120 distinct file-backed bytes per target,
including 24 bytes of initialized TLS. For each absolute 64-bit relocation,
check the output pointer against the resolved symbol plus addend (89 slots),
the object at a section offset (6 slots), or the pointed-to read-only
bytes (200 slots). The latter comparison includes the terminating zero
of narrow and wide literals and allows the linker to pool equal strings.
Compare every other byte directly to the archive member.

Seven members have only zero-initialized objects. For these and the stream
locks in `stdfiles.o`, check the symbol ranges in the zero-fill portions
of the load or TLS segment. They add no file bytes to this count.

The audit logs a separate digest of the symbol ranges, file-backed hashes
and relocation positions and kinds. To reproduce it, use the library
archives from the signed Ubuntu snapshot and the matching executable in
the relink working directory. Call `manyan_static_data.inventory` with
the architecture, working directory, relink report and the observer's
`ar_members` reader. Serialize its result with sorted keys and compact
JSON separators and hash the UTF-8 bytes with SHA-256. The comparison
does not identify the historical inputs or establish source authorship.

### Additional libc inputs in the relink

Both [relink reports](https://github.com/toiroakr/chisel/actions/runs/51942423319)
selected the 13 `libc.a` members corresponding by basename to these
glibc 2.39 sources. The audit preserves every leading comment through the
last one before the first include directive.

| Source | Leading comments per file |
| --- | ---: |
| `inet/inet_net.c` | 2 |
| `resolv/ns_makecanon.c`, `resolv/ns_samename.c` | 1 |
| `resolv/ns_name_compress.c`, `resolv/ns_name_pack.c`, `resolv/ns_name_uncompress.c`, `resolv/ns_name_unpack.c` | 1 |
| `resolv/res_context_hostalias.c`, `resolv/res_nameinquery.c`, `resolv/res_queriesmatch.c`, `resolv/res_randomid.c` | 4 |
| `libio/filedoalloc.c` | 3 |
| `stdlib/atexit.c` | 1 |

The six `ns_` files each credit both Internet Systems Consortium and
Internet Software Consortium. The `filedoalloc.c` header includes a
linking exception and a separate University of California notice.
The `atexit.c` header includes its own linking exception. These source
choices follow the member inventory. The selection records alone cannot
identify every retained section or determine which exceptions apply.

### Additional glibc source candidates shared by both architectures

For each [Linux relink report](https://github.com/toiroakr/chisel/actions/runs/52001513391),
select the members of `libc.a` in `linkedText`. Each of the 164 paths in
`LINKED_LIBC_NOTICES` has a different basename. Replace its `.c` suffix
with `.o` and check that both targets have a mapped executable section
for that member. The check runs on every new relink.

Each selected stem occurs in just one regular `.c` or `.S` source in
the glibc 2.39 archive. Exclude the generic stubs for `madvise`,
`sched_getp`, `sched_setp`, `sched_primax` and `sched_primin`.
Those names also occur in the Linux syscall comparison. The objects
lack source file symbols, so this correspondence provides candidates
for conservative attribution. It cannot determine the historical source
path or which exceptions apply.

The supplement also preserves ten included implementations. Three
reader-writer lock operations include `pthread_rwlock_common.c`.
The name service wrappers use `getXXbyYY_r.c` and `XXX-lookup.c`.
The printf wrappers use six `Xprintf_` implementations, and the floating
point parsers use `strtod_nan_main.c`. The 174 sections preserve 99
distinct first comment blocks, including the leading space in
`pthread_key_create.c`, the author credits in `finddomain.c` and
`plural-exp.c`, and 22 file-specific linking exceptions in `libio`.

### Linux system interfaces with multiple candidate sources

The [two relink reports](https://github.com/toiroakr/chisel/actions/runs/52054083286)
map executable sections for 40 more `libc.a` members on both targets.
Filter `linkedText` by archive and the stems in `LINUX_SYSTEM_NOTICES`.
The x64 report has 42 ranges totaling 17,098 bytes. ARM64 has 40 ranges
totaling 17,480 bytes. The relink check requires all 40 members on each target.

For these ranges the audit reconstructs 237 x64 branches and 248 ARM64
branches from the input relocations and executable symbols. The section
map also resolves five x64 jumps into `.text.unlikely` and the ARM64
instruction pair that forms a local code pointer in `spawni.o`. For indirect
functions it checks the PLT stub and its resolver relocation. It also
reconstructs 71 thread-local accesses on each target, including the paired
instructions on ARM64. It compares the remaining code byte for byte except
for 104 x64 PC-relative address fields and the immediate bits of 256 ARM64
address instructions. The check preserves the ARM64 opcodes and register
fields. It does not independently resolve those addresses or identify
which implementation a resolver selects at runtime.

Several glibc source trees contain files with these names. The supplement
preserves the preambles from the 40 Linux candidates, the POSIX implementations
included by `getcwd`, `getdtsz`, `libc_fatal` and `sysconf`, both x86 and
AArch64 `sysconf` variants, and the x86 `time` variant. The AArch64 `send.c`
wrapper includes the Linux implementation and has no separate notice.

Both archives contain `__check_pf_freemem` in `check_pf.o` and
`__spawni_child` and `__spawnix` in `spawni.o`. Both versions of
`check_native.o` reference `__netlink_assert_response` from executable code.
These details support the Linux candidates. The objects lack file symbols,
so the audit cannot establish the exact historical source selection for
each range. The two Ubuntu patch series change `sysdeps/posix/libc_fatal.c`
and `sysdeps/unix/sysv/linux/clock_nanosleep.c` while preserving their
original notices.

### Double-precision math functions

Both [relink reports](https://github.com/toiroakr/chisel/actions/runs/51942423319)
list `e_lgamma_r.o` and `s_log1p.o` in `libm-2.39.a`. The x64 link also
selected `s_log1p-fma.o`. The supplement preserves the two SunPro
headers, including the modification credit for Naohiko Shimizu in
`s_log1p.c`. Each header has its own digest because the file identifier,
permission and modification credit span separate comments.

For a separate check, I converted `a0` through `a11` in
`sysdeps/ieee754/dbl-64/e_lgamma_r.c` and the seven nonzero `Lp`
coefficients in `s_log1p.c` to little-endian binary64. The high and low
words agreed with the source annotations. Each coefficient occurred once
in allocated, read-only, non-executable PROGBITS sections of its selected
object and once in each upstream executable. The two x64 implementations
of `log1p` shared the same seven values in the executable. These byte
matches alone cannot identify which implementation contributed each value.

The shared notices include the IBM Accurate Mathematical Library comments
in `s_sin.c`, `mydefs.h` and `usncs.h`. The double-precision `s_sincos.c`
includes `s_sin.c` directly. The supplement also covers the shared
exponential and logarithm sources, three wrapper templates, and the x64
function selectors and their three dispatch headers. Both caches receive
the same supplement, including sources specific to x64.

### Atomic operations and floating-point exceptions

The [relink reports](https://github.com/toiroakr/chisel/actions/runs/51942423319)
identify seven members of `libgcc.a` on x64 and 28 on ARM64. The ARM64
selection includes 20 atomic helpers and `lse-init.o` in addition to the
seven filenames shared with x64. The GCC 13.3.0 rules in
`libgcc/config/aarch64/t-lse` compile `lse.S` with the operation, size and
memory model from each helper name and build `lse-init.o` from
`lse-init.c`. Both source notices credit Linaro Ltd.

The ARM64 observation also reassembles those 20 helpers from the pinned
GCC source using Clang with `HAVE_AS_LSE` defined. For each member the
operation, size and memory model select a single function. The combined
968 bytes of function text and the two relocations per function must
match Ubuntu's objects. Each pair loads the same one-byte feature flag
at `0x755380` through an `ADRP` and an `LDRB`. After applying both
relocations, the comparison covers the entire linked function, including
both the atomic instructions and their fallback.

The separate 44-byte initializer at `0x402ce0` comes from the comparison
object `lse-init.o`. The audit resolves the call to `__getauxval`, the
address and store for the feature flag, and the input constructor slot
in `.init_array.00090`. It checks the first pointer in the executable's
`.init_array` against that initializer. This comparison does not rebuild
`lse-init.c`, identify the original compiler invocation or determine
which path a given CPU takes. The existing supplement covers both files.

The shared name `sfp-exceptions.o` has two target-specific source rules.
Each architecture's `t-softfp` names its own `sfp-exceptions.c`. The
supplement preserves the x64 comment from `libgcc/config/i386/` alongside
the existing ARM64 comment. Selection identifies an input to this rebuild.
It does not establish the complete source history or resolve the terms
applicable to a particular compilation.

### Data objects and standard streams

The [Linux relink](https://github.com/toiroakr/chisel/actions/runs/51981099727)
also selects archive members without executable bytes. The supplement
includes ten C locale category definitions, locale state and accessors,
error and thread state, IPv6 constants, loader data and the standard streams.
The two leading comments in `libio/stdfiles.c` preserve the linking exception
and identify the three stream definitions. The x64 `varshift.c` wrapper,
the implementation it includes and the associated header each have a
separate section. Both caches receive the same supplement.

These source notices cover the selected inputs conservatively. Archive
selection alone cannot tell which bytes survived in the distributed binary.

### Error table generator

The static `errlist-data.o` rule in glibc 2.39's `stdio-common/Makefile`
uses `errlist-data-aux.S`, generated by compiling `errlist-data-gen.c`
to assembly. The separate `errlist.c` lookup reads the resulting array
length. The supplement includes the generator, `stdio-common/err_map.h`,
`include/array_length.h` and `intl/libintl.h`. The last header credits
the GNU gettext source. The Linux compatibility data header is already
included with the data objects.

### Replaying the GCC exception handling sections

The [unwind comparison](https://github.com/toiroakr/chisel/blob/2939470e886847ce19601cc732439a800944a6b5/scripts/manyan_unwind.py) reads three members
of each pinned Ubuntu `libgcc_eh.a`: `unwind-dw2.o`, `unwind-dw2-fde-dip.o`
and `unwind-c.o`. The comparison includes cold and exit code where present.
It uses the section addresses from the [initial comparison](https://github.com/toiroakr/chisel/issues/543#issuecomment-8075503605).
Each code or zero-initialized section needs at least one symbol whose name,
type and size identify a single definition in the executable. For repeated
names the symbol offset must identify exactly one matching address.

| Target | Code sections | Code bytes | Code relocations | Table relocations |
| --- | ---: | ---: | ---: | ---: |
| x64 | 7 | 29,876 | 284 | 251 |
| ARM64 | 4 | 26,956 | 213 | 0 |

The check starts from the archive bytes. It applies the relocations at
the reviewed addresses and compares the complete result with the
executable. The x64 comparison includes the two relaxed loads of
`__pthread_key_create` and the relative entries in the read-only tables.
On ARM64 the comparison reconstructs page addresses and scaled offsets.
Calls to the two undefined weak condition-variable functions resolve
to address zero on x64 and become no-ops on ARM64. For indirect functions
the check follows each selected PLT stub to its resolver relocation.
It does not predict which implementation a resolver will select at run time.

The second slot of the executable's `.fini_array` points to
`release_registered_frames`. The relocation in `unwind-dw2-fde-dip.o`
selects offset 208 in `.text.exit` on x64 and offset 260 on ARM64. The
first slot belongs to the separate startup comparison.

For `.eh_frame`, the three objects use the same common information entry
as the start of the executable's section. The check resolves the initial
address of each frame from its section relocation and compares the range
length and the rest of the record with the linked entry. This covers
96 records on x64 and 68 on ARM64. Four records differ in length by
exactly four trailing zero bytes. Compared with the archive, the linked
record at `0x625010` is longer. Those at `0x405785`, `0x627630` and
`0x6281e4` are shorter. No other padding changes are accepted.

The zero-initialized storage comparison checks symbol placement and size.
It contributes no file bytes. These checks run before the existing report
is written and preserve its format and signed digest. They do not identify
the historical linker invocation, determine which source exceptions apply
or establish a procedure for relinking the distributed executable.

### Headers for exception handling and startup

The supplement preserves 13 more GCC 13.3.0 source comments for both
Linux caches. They cover shared definitions and target-specific alternatives.

- `unwind-dw2.c` includes `unwind-dw2.h` and the frame description
  definitions in `unwind-dw2-fde.h`. It includes `unwind-dw2-execute_cfa.h`
  in both the generic and specialized frame instruction interpreters.
  The frame lookup implementation in `unwind-dw2-fde-dip.c` also references
  `unwind-compat.h`.
- The DWARF declarations in `include/dwarf2.h` include `dwarf2.def`.
  The startup sources reference `gbl-ctors.h`. The thread wrapper
  `gthr.h` and its POSIX option `gthr-posix.h` have identical copyright
  comments. Each has its own section.
- For `md-unwind-support.h`, the Linux cases in `libgcc/config.host`
  select `i386/linux-unwind.h` on x64 and `aarch64/linux-unwind.h` on
  ARM64 under `libgcc/config/`. The supplement also covers their references
  to `i386/shadow-stack-unwind.h` and `aarch64/aarch64-unwind.h`.

The two Ubuntu packaging archives have no unified diff headers naming
these 13 files under `debian/patches/`. These observations concern the
source packages. They do not identify which conditional includes or
inline code contributed to the historical binaries.

### ARM64 software floating-point comparisons

The [ARM64 branch report](https://github.com/toiroakr/chisel/actions/runs/51799643448/artifacts/17853529390)
matches four members of the Ubuntu comparison archive `libgcc.a`.
Each has one direct call to `__sfp_handle_exceptions`. The offsets below
are relative to the start of the matched function.

| Member | Linked symbols | Call offset |
| --- | --- | ---: |
| `addtf3.o` | `__addtf3` | 644 |
| `letf2.o` | `__letf2`, `__lttf2` | 304 |
| `multf3.o` | `__multf3` | 1500 |
| `unordtf2.o` | `__unordtf2` | 200 |

In GCC 13.3.0, `libgcc/config/aarch64/t-softfp` selects TF mode.
The corresponding four C files in `libgcc/soft-fp` include `soft-fp.h`
and `quad.h`. The alias in `letf2.c` accounts for the shared address.
The supplement includes all four source comments, both headers,
`op-1.h`, `op-2.h`, `op-4.h`, `op-8.h`, `op-common.h` and
`include/longlong.h`. These twelve comments each contain a specific
linking permission and retain other restrictions. The target header
`libgcc/config/aarch64/sfp-machine.h` credits ARM Ltd., refers to the
GCC Runtime Library Exception and calls the helper above. The audit
preserves these texts separately on both platforms. This conservative
set does not establish which conditional macros contributed bytes or
whether particular permissions apply to the upstream build.

### Static startup code outside the archives

I compared `crtbeginT.o` from each pinned Ubuntu `libgcc-13-dev` package
with the corresponding Manyan executable. The four function offsets in
the object match `deregister_tm_clones`, `register_tm_clones`,
`__do_global_dtors_aux` and `frame_dummy` relative to the first symbol.
The named entries in the finalizer and initializer arrays point to the
last two functions respectively.

| Target | Executable file offset | Bytes of .text | Relocations | SHA-256 after relocation |
| --- | ---: | ---: | ---: | --- |
| x64 | 0x7080 | 229 | 17 | `da32ab1f82e0dc7103c8b818dd91d858b83457d0bb8be246fa90cbc4773b4efb` |
| ARM64 | 0x2db0 | 256 | 27 | `60156c4632d50636a9b9407ffb2ef45e28b2355515cf0e2c7092ef069538d127` |

I replayed every `.rela.text` entry. The resulting section occurs once in
each executable. For both targets I used the empty clone table at
`__TMC_END__`, `completed.1` as the local BSS base and zero for the two
absent ITM functions. On x64 the frame reference resolves to
`__EH_FRAME_BEGIN__`. On ARM64 I used the first of four frame description entries
for these routines, at 0x66c8c0. The four consecutive entries
start at code offsets 0, 48, 112 and 192. For the ARM64 GOT loads I used
the observed slots 0x6bfe40 and 0x6bfd70 for ITM deregistration and
registration, and 0x6bfd50 and 0x6bffa0 for frame deregistration and
registration. I checked each slot against its target value.

The source candidate is `gcc-13.3.0/libgcc/crtstuff.c`
(SHA-256 `aae037dc5d57342cfad14bbd951fd68527a0521d3196f6909cbfe7f03540818b`).
It defines all four routines and credits Ron Guilmette. The audit checks
its leading comment against the source in both snapshots. The [startup check](https://github.com/toiroakr/chisel/blob/2939470e886847ce19601cc732439a800944a6b5/scripts/manyan_startup.py) replays the text
relocations and checks both array entries during the Linux audit. It also
compares the glibc entry, initializer, finalizer and constant below. These
four loose objects are excluded from the archive counts. The check
uses the addresses for these pinned executables and rejects missing or
duplicate inputs. The signed archive observation stays unchanged.
It does not identify the historical build environment or determine
exception applicability.

### glibc entry and termination code

I also compared the pinned `libc6-dev` startup objects with the same two
executables. The ELF entry equals `_start`. The complete relocated
`crt1.o` text includes the `_dl_relocate_static_pie` stub. The initializer
and finalizer sections match the joined fragments from `crti.o` and `crtn.o`
at the ELF section locations. The ARM64 finalizer sequence occurs six
times in the executable, so searching for those bytes alone is ambiguous.

| Target | Entry file offset | Entry object text | .init bytes | .fini bytes |
| --- | ---: | ---: | ---: | ---: |
| x64 | 0x7040 | 53 | 27 | 13 |
| ARM64 | 0x2d40 | 80 | 24 | 20 |

On x64 I replayed the linker relaxations to an immediate load of `main`,
a direct call to `__libc_start_main` and a zero load for the absent weak
`__gmon_start__`. On ARM64 the page and low offset identify `__wrap_main`.
The other relocations target `__libc_start_main`, `abort`, `main` and, in
the initializer, `call_weak_fn`. The 20 bytes of that helper match at file
offset 0x2d90 after applying the page and load relocations for the zero
GOT slot at 0x6bffc8 and relaxing the branch to the absent weak
`__gmon_start__` to a NOP. The four bytes of `_IO_stdin_used` match
the object and the value 0x20001 in `csu/init.c` on both targets.

The source check preserves the leading comments of `csu/init.c`,
`csu/static-reloc.c` and each target's `start.S`, `crti.S` and `crtn.S`
under `sysdeps/x86_64` and `sysdeps/aarch64`. Each of the six assembly
comments contains its own linking exception. These observations do not
extend those terms to any other file.

## Comparing the signed SPDX observation

The Linux Manyan SPDX document records `ubuntuArchiveComparison` in its
observation. It identifies the executable, upstream archive, snapshot,
Ubuntu packages and source descriptors by their names or hashes. These
packages are comparison inputs. Matching bytes alone cannot establish
which package the upstream build used.

The read-only audit regenerates the [reviewed summary](https://github.com/toiroakr/chisel/blob/2939470e886847ce19601cc732439a800944a6b5/scripts/manyan-linux-runtime-evidence.json).
For `reportSha256`, take the Python report before the workflow adds
`architecture` and `sourceCommit`, sort `matches` and `readOnlyObjects` independently
by archive, member, symbol and length, and serialize with Python's
`json.dumps(report, sort_keys=True, separators=(",", ":"))`.
Hash the resulting ASCII bytes without a trailing newline. The digest
covers function and object identities, byte hashes, file context, static archives
and source payloads, including the notice inventory. Changing just one
match while retaining the same totals changes the digest.

The nested `ubuntuArchiveComparison.relink` records the two object hashes,
the object-only executable hash and the offsets and hashes of the modified
libc control. Its counts cover selected archive members, linked text ranges
and matching data ranges in the rebuild. To check `relink.reportSha256`,
take `manyan-relink.json` from the [reference audit](https://github.com/toiroakr/chisel/actions/runs/51990963952)
or a new audit for the same architecture. Verify the workflow's `sourceCommit`
against the checked-out `GITHUB_SHA` (the test merge for a pull request),
then remove that field and the host `binutils`
package version. Keep `architecture` and every list in its original order.
Apply the same JSON serialization and SHA-256 as above without any other
normalization. This binds the input packages, member identities, ranges and
control results even when the counts stay constant. A different host tool
version is allowed only if the compared results still match. The audit
checks this summary before exporting any local relink inputs.

The signing job reads the pinned summary from its own checkout and checks
both input hashes. It does not consume the read-only audit job's artifacts.

## Ubuntu archive signatures

The hosted job also checks the historical `noble-updates` archive for
each snapshot. It pins the entire InRelease file, verifies the signature
with the runner's Ubuntu archive keyring and requires the
[2018 Ubuntu Archive signing key](https://wiki.ubuntu.com/SecurityTeam/FAQ)
(`F6ECB3762474EDA9D21B7022871920D1991BC93C`). It reads the authenticated
text emitted by gpgv. From the SHA256 table it verifies both compressed
indexes before reading their records.

The binary package name, source, architecture, version and pool path
must match the source record. The verifier compares the two binary
packages, both source descriptors and every source payload against
the indexed sizes and digests and the existing runtime observation.
The artifact contains a separate `ubuntu-snapshot.json` with the archive
and index digests. The original observation retains its canonical form.

This verifies Ubuntu's publication of these files at a fixed time.
The check does not authenticate individual uploaders, establish which
compiler inputs produced the historical executable or determine which
redistribution obligations apply.
