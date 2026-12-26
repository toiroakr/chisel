# Observed upstream Unix solver SBOMs

The managed Unix solvers are downloaded from upstream, not built or
redistributed by Chisel. The dedicated workflow observes each of the
Linux/macOS x64/ARM64 Manyan and Z3 executable bytes through the existing
checksum-verifying downloaders. It records the upstream archive identity,
executable SHA-256, notice digests, and the dynamic library and loader
names from the ELF64 or Mach-O64 executable. These libraries are external;
the workflow does not package or establish their installed versions.

Both observation and signing read the actual notice next to the executable.
The document comment records its basename in `cachedNotice`, its SHA-256 in
`noticeSha256` and the package source paths and digests in
`packagedNoticeSha256`. Each file must be regular, bounded and match an
independent pin. A coordinated cache and package replacement fails the check.

| Solver | Cached notice | Matching package file | Additional package file |
| --- | --- | --- | --- |
| Manyan (macOS) | `LICENSE` from the upstream archive | `licenses/manyan.txt` | None |
| Manyan (Linux) | `LICENSE` from the upstream archive | `licenses/manyan.txt` | `licenses/manyan-linux-runtime.txt` |
| Z3 (Linux ARM64) | `Z3-SOURCE-NOTICES.txt` | `licenses/z3-windows-source.txt` | `licenses/z3.txt` and `licenses/z3-linux-arm64-runtime.txt` |
| Z3 (Linux x64) | `Z3-SOURCE-NOTICES.txt` | `licenses/z3-windows-source.txt` | `licenses/z3.txt` and `licenses/z3-linux-x64-runtime.txt` |
| Z3 (macOS) | `Z3-SOURCE-NOTICES.txt` | `licenses/z3-windows-source.txt` | `licenses/z3.txt` and `licenses/zig-libcxx.txt` |

The macOS Z3 cache also retains the full libc++ license from
`licenses/zig-libcxx.txt` as `z3-macos-libcxx-539dd7aed86e.txt`.
Both macOS targets verify the same file and record it in
`cachedRuntimeNotices`. See the [cache migration instructions](../licenses/README.md#macos-z3-libc-notice).
The local definitions below motivate this precaution. The name
of the existing package file does not imply the macOS wheels used Zig.

The Linux Manyan supplement records the reviewed glibc and GCC notices
distributed with Chisel. It is separate from the upstream archive license.
The downloader also saves it as `manyan-linux-runtime-b315091f2ca5.txt`
beside the Linux executable. The suffix is the first 12 hex digits of the
notice SHA-256 so different revisions can share the same executable.
The document records the filename and full digest in `cachedRuntimeNotices`.
These observations do not establish complete runtime coverage.

An existing verified cache can acquire the missing file offline on a
writable filesystem with hard links. If hard links are unavailable, copy
the matching packaged file under that name before running Chisel.
If validation fails, stop Chisel and replace only the damaged notice with
the matching packaged copy. Keep the verified executable and upstream
`LICENSE`.

For Linux ARM64, the Z3 downloader also checks the cached supplement
`z3-linux-arm64-runtime-78e2af021af1.txt`. Its digest appears in
`cachedRuntimeNotices`. The [source comparison](z3-linux-arm64-notices.md)
explains the selection and limitations. The same offline migration and
manual recovery procedure applies to this file.

On Linux x64 the downloader checks `z3-linux-x64-runtime-f3030847f290.txt`
using the same procedure. See the [x64 comparison](z3-linux-x64-notices.md)
for the source headers and relocation checks.

The consolidated Z3 notice includes the upstream license and source
attributions. The separate MIT copy stays in the package. These checks use
the files in the signed workflow's source checkout. Verify an actual npm
tarball separately against its [package SBOM](package-sbom.md).

## Runtime functions in the Linux Z3 wheels

The Z3 5.5.0 executables import shared libraries and also contain runtime
functions. The workflow checks both wheel and executable hashes. For each
selected function it matches the symbol address, file offset, size and
SHA-256 against a reviewed range inventory. Each definition must occupy
file-backed executable section bytes with the same mapping in one executable
load segment. A dynamic import alone provides no such evidence.

On ARM64, the debug information in the executable identifies seven matching
compilation units. The two additional `STATIC_LINK` packages record the
following observations.

| Source relative to glibc or GCC | Function | Virtual address | Bytes |
| --- | --- | ---: | ---: |
| glibc `sysdeps/aarch64/start.S` | `_start` | 0x4a4340 | 60 |
| glibc `csu/static-reloc.c` | `_dl_relocate_static_pie` | 0x4a4380 | 4 |
| glibc `sysdeps/pthread/pthread_atfork.c` | `__pthread_atfork` | 0x1575190 | 12 |
| GCC `libgcc/config/aarch64/lse-init.c` | `init_have_lse_atomics` | 0x4a4310 | 36 |
| GCC `libgcc/config/aarch64/lse.S` | `__aarch64_ldadd4_rel` | 0x1575100 | 48 |
| GCC `libgcc/config/aarch64/lse.S` | `__aarch64_swp1_acq_rel` | 0x1575130 | 44 |
| GCC `libgcc/config/aarch64/lse.S` | `__aarch64_ldadd4_acq_rel` | 0x1575160 | 48 |

To reproduce the source mapping, inspect the extracted CLI with
`readelf --debug-dump=info --debug-dump=Ranges --wide` and
`readelf --symbols --wide`. Resolve each unit's name against its compilation
directory. Match the start and length of each function to the unit's low
and high PC, using the range list for `lse-init.c`. The workflow pins this
manual mapping to the exact executable and recalculates the function
ranges from its symbol table. It does not parse DWARF during signing.

On x64, six defined functions totaling 225 bytes remain under
`unattributedFunctions` in the document observation. The executable lacks
equivalent compilation-unit evidence. A separate [comparison](z3-linux-x64-notices.md)
reproduced all 225 bytes using AlmaLinux objects.

The `z3ObjectComparison` field records the object hashes, relocations and
matched ranges from [run 51762894303](https://github.com/toiroakr/chisel/actions/runs/51762894303).
It includes the functions above and additional startup and finalization sections.

| Comparison inputs | Ranges | Bytes | Relocations |
| --- | ---: | ---: | ---: |
| [AlmaLinux x64](z3-linux-x64-notices.md) | 11 | 431 | 21 |
| [Arm GNU Toolchain](z3-linux-arm64-notices.md) | 13 | 480 | 36 |

The read-only Linux workflow compares a fresh replay with the
[reviewed records](../scripts/z3-linux-runtime-evidence.json). Observation
and signing read the pinned records from their own checkout. Both verify
the wheel, executable and packaged runtime notice digests, hash each byte
range and check the named functions against ELF symbols. The object
comparison adds no static dependency relationships. Neither architecture
establishes the full list of linked sources, historical package versions,
source revisions or license exceptions.

## macOS external runtime symbols

The observation's `undefinedSymbols` lists each external undefined
symbol and its requested library in Mach-O symbol table order. The
reader bounds the undefined range in `LC_DYSYMTAB` against `LC_SYMTAB`
and resolves each two-level library ordinal in load command order.
Sorting the library names before resolving ordinals would swap the
two libraries in the Z3 executables. Missing or duplicate tables,
flat lookup, unsupported import flags and duplicate names fail the check.

| Executable | Architecture | libSystem | libc++ |
| --- | --- | ---: | ---: |
| Manyan 0.33.2 | arm64 | 159 | 0 |
| Manyan 0.33.2 | x64 | 160 | 0 |
| Z3 5.5.0 | arm64 | 83 | 181 |
| Z3 5.5.0 | x64 | 84 | 181 |

### Local C++ symbols in the macOS Z3 wheels

The signed observation includes a separate `localStdSymbols` summary.
In both pinned executables the first section is `__TEXT,__text` (check
with `otool -l`). In that section the reader selects local `N_SECT`
definitions, including private externs, whose names start with
`__ZNSt3__1` or `__ZNKSt3__1`. These are selected mangled names in
the libc++ ABI namespace. Multiple names can share an address.

| Architecture | Names | Distinct addresses | Names containing `B8ne190102` |
| --- | ---: | ---: | ---: |
| arm64 | 5,992 | 5,628 | 1,662 |
| x64 | 5,988 | 5,745 | 1,662 |

To reproduce the digest on macOS, use the exact managed executable.
Sort the records as ASCII, keeping all aliases and the final newline.

```sh
nm -np "$binary" | awk '$2 == "t" && $3 ~ /^__ZNK?St3__1/ {print $3, $1}' |
  LC_ALL=C sort | shasum -a 256
```

Each record contains the symbol name, one space and its 16-digit
lowercase hexadecimal address. Both workflow stages check the digest
and counts against the independent observations. This evidence covers
local definitions alongside the external imports. It cannot identify
the exact header revision, assign function sizes or establish which
license exceptions apply. The tag count is a literal substring search.

For each distinct address, `localStdSymbols.functionStarts` also
checks that the address is a function start in the file-backed executable
first section. The reader decodes the unsigned deltas in
`LC_FUNCTION_STARTS` from the base of `__TEXT`. It hashes each selected
interval up to the next start in the full table or the end of `__text`.
Aliases contribute once. Intervals can include padding and are not
exact function sizes or a total for all libc++ code.

| Architecture | All function starts | Bytes in selected intervals |
| --- | ---: | ---: |
| arm64 | 61,120 | 1,437,792 |
| x64 | 61,890 | 1,544,240 |

To reproduce the interval digest, take function addresses from
`dyld_info -function_starts "$binary"` and the section address, file
offset and size from `otool -l "$binary"`. Intersect the starts with
the addresses from `nm` above. For each match in ascending address
order, read the interval at the section file offset plus the start
address minus the section address. Hash the concatenated ASCII records
with SHA-256. Each record has the 16-digit lowercase hexadecimal address,
decimal byte length and lowercase SHA-256 of the interval, separated by
single spaces and terminated by LF.

### Z3 chained imports

The Z3 observations also record the import table in
`LC_DYLD_CHAINED_FIXUPS` order as `chainedImports`. For these wheels,
each named entry corresponds to one undefined symbol or one weak
external definition in the executable. A positive library ordinal must
agree with the undefined symbol's requested library. The special ordinal
`-3` requests weak lookup. Its `weakLookup` field distinguishes an
undefined reference from a weak definition in the executable.

| Architecture | Direct libSystem | Direct libc++ | Weak lookup, undefined | Weak lookup, defined | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| arm64 | 83 | 175 | 6 | 0 | 264 |
| x64 | 84 | 175 | 6 | 34 | 299 |

The six undefined references use libc++ ordinals in the symbol table.
The extra 34 x64 entries have weak definitions in the executable and
do not add external dependencies. To reproduce the comparison, inspect
`dyld_info -imports "$binary"` and match the names marked
`<weak-def-coalesce>` against `nm -nm "$binary"`. The check covers the
uncompressed import table in format 1 for these exact wheels. It does
not walk the fixup chains, identify the provider selected at runtime
or establish source licensing.

On macOS, compare `nm -nm "$binary"` entries marked `(undefined)` with
the observation and use `otool -L "$binary"` for library paths. Both
Manyan builds request `___divti3` and `___modti3` from libSystem. Both
Z3 builds request `___udivti3`, `___umodti3` and `__Unwind_Resume` from
libSystem. These entries describe external references. They do not
identify the loaded implementation, prove runtime execution, or rule
out other statically linked or inlined code.

### Manyan pointer bindings on macOS

For Manyan 0.33.2, the audit maps every slot in `__got` and
`__la_symbol_ptr` through the indirect symbol table. Together they must
cover each undefined symbol exactly once. The audit reconstructs the
expected bind and lazy-bind byte streams for these two binaries and
compares them with `LC_DYLD_INFO_ONLY`, including padding.

| Architecture | Non-lazy slots | Lazy slots |
| --- | ---: | ---: |
| arm64 | 10 | 149 |
| x64 | 9 | 151 |

To reproduce the pinned `pointerBindings` digests with Apple's tools,
hash the address and symbol name of each slot in section order.

```sh
for mode in bind lazy-bind; do
  dyld_info -fixups "$binary" |
    awk -v mode="$mode" '$4 == mode { sub(/^libSystem\//, "", $5); print tolower($3), $5 }' |
    shasum -a 256
done
```

These records describe declared references to libSystem. They do not
show which lazy bindings are used at runtime or identify code linked
statically into the executable.

## Linux Manyan

For the exact reviewed Manyan 0.33.2 Linux x64 and ARM64 executables,
the inventory additionally records two selected static-runtime components:
glibc and GCC runtime. The upstream [x64](https://github.com/soasme/manyan/actions/runs/51010496171/job/157485389153)
and [ARM64](https://github.com/soasme/manyan/actions/runs/51010496171/job/157485389195)
build logs show `make LDFLAGS=-static` and glibc linker warnings.
The pinned binaries have no ELF interpreter or dynamic segment and
contain defined, nonzero-size functions in executable file-backed
sections, including `__libc_start_main`, `__libc_malloc`, `__libc_free`,
`__pthread_create`, `_Unwind_Resume`, `__gcc_personality_v0`, `__divti3`
and `__unordtf2`. The parser checks all eight exact symbol sizes,
the GCC compiler comment and reviewed executable hash per architecture
before emitting the two `STATIC_LINK` relationships. The compiler comment
does not establish an exact libc or runtime package version; the packages
remain `NOASSERTION` for license and copyright. This is not an exhaustive
static inventory; runtime loading (for example through dlopen), exact
source provenance and per-file notices remain outside this observation.

The [runner image records](https://github.com/toiroakr/chisel/issues/543#issuecomment-8025939604)
and [Ubuntu snapshot comparison](https://github.com/toiroakr/chisel/issues/543#issuecomment-8026101017)
identify candidate inputs for the Linux build. The comparison reports 226
candidate archive members on x64 and 647 on ARM64 using file names and
matching defined function names, types and sizes. The candidates include
members of `libm-2.39.a`, which the `libm.a` linker script references.
Matching this metadata leaves the original link selection, source and patch
mapping, and any attribution or relinking obligations unresolved. The SPDX
keeps exact runtime package versions unset pending stronger evidence.

The [byte comparison](manyan-linux-runtime-audit.md) goes beyond those
metadata candidates. The signed observation includes separate counts for
functions and read-only data objects, plus a digest covering their exact
matches in the reviewed Ubuntu archives. The two sets of members can overlap.

Changesets updates the root `CHANGELOG.md` in the version PR. That path
triggers this workflow even when the solver pins stay unchanged. Check
all eight read-only observations on the PR. After merging, verify the
eight signed predicates against the exact release commit alongside the
separate npm Release workflow. The two workflows run independently.
This trigger does not backfill attestations for older release commits.

PRs run read-only observation and tests. Main uses the same unprivileged
observation job to generate and schema-validate the SPDX, retaining only
the unsigned document. The separate signer does not install or execute
the validator dependencies. It reacquires the exact upstream executable
from the pinned downloader, regenerates the entire predicate with the
observation creation timestamp, and requires exact semantic equality
with the validated artifact before signing. Main additionally uses GitHub
artifact attestations to sign each exact executable's SPDX 2.3 predicate
and verifies the hosted workflow identity, exact source SHA, subject SHA
and generated predicate. Only SPDX and verification evidence are uploaded
as per-run Actions artifacts, never the executable bytes. Neither the
upstream releases nor Chisel's immutable release assets are modified.
A future upstream solver version needs a reviewed notice/source update.

This is an observed inventory, not the original upstream build's SLSA
provenance, an inventory of every statically linked or inlined component,
or legal clearance. Source-specific attribution and binary redistribution
review remain tracked by #543. Windows Manyan/Z3 have separate audited
build, native test, immutable publication and attestation gates.

## Consumer verification

Use the exact local managed executable corresponding to the installed
Chisel version and architecture, not the upstream archive, a downloaded
installer, or a different solver found on PATH. Compare the binary SHA-256
with that version's reviewed `src/manyan-download.ts` or
`src/z3-assets.json` pin. The downloader also validates the upstream archive
digest; the signed observed SBOM specifically identifies the extracted
executable bytes.

After the main attestation workflow succeeds, take the exact commit from
the reviewed successful run. With a recent authenticated GitHub CLI:

```sh
set -eu
binary=PATH_TO_EXACT_MANAGED_SOLVER
commit=REPLACE_WITH_REVIEWED_SUCCESSFUL_SBOM_RUN_COMMIT
gh attestation verify "$binary" --repo toiroakr/chisel \
  --predicate-type https://spdx.dev/Document/v2.3 \
  --source-ref refs/heads/main --source-digest "$commit" \
  --signer-workflow toiroakr/chisel/.github/workflows/attest-managed-unix-sbom.yml \
  --deny-self-hosted-runners --format json > verified-spdx.json
```

Use the signed predicate in that result and compare it with the SPDX
JSON produced by the successful run. Confirm the observed archive URL,
size and checksum, executable checksum and platform, and the cached and packaged
notice digests against the reviewed downloader and notice files. The SBOM
signature is from Chisel's observation workflow, not a signature from
the original solver build.

For offline use, prepare and verify the exact managed cache and retain its
notice files before disconnecting, as well as the signed bundle and trusted
root if cryptographic verification is required. Missing or invalid bytes
may need a connected download. A manually selected Z3 executable is
outside the managed-download pin checks. Follow GitHub CLI's
[offline bundle download](https://cli.github.com/manual/gh_attestation_download),
[trusted root](https://cli.github.com/manual/gh_attestation_trusted-root) and
[verification](https://cli.github.com/manual/gh_attestation_verify) instructions;
keep the same workflow, ref, commit and predicate restrictions when adding
`--bundle` and `--custom-trusted-root`. A local hash check, unsigned SPDX,
or a cached log is not a cryptographic attestation result.
