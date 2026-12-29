# Observed upstream Unix solver SBOMs

The managed Unix Manyan builds are downloaded from upstream, not built or
redistributed by Chisel. The dedicated workflow observes each of the
Linux/macOS x64/ARM64 Manyan executable bytes through the existing
checksum-verifying downloader. It records the upstream archive identity,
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

The Linux Manyan supplement records the reviewed glibc and GCC notices
distributed with Chisel. It is separate from the upstream archive license.
The downloader also saves it as `manyan-linux-runtime-946ca6a9b3bf.txt`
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

These checks use the files in the signed workflow's source checkout.
Verify an actual npm tarball separately against its
[package SBOM](package-sbom.md).

## macOS external runtime symbols

The observation's `undefinedSymbols` lists each external undefined
symbol and its requested library in Mach-O symbol table order. The
reader bounds the undefined range in `LC_DYSYMTAB` against `LC_SYMTAB`
and resolves each two-level library ordinal in load command order.
Missing or duplicate tables,
flat lookup, unsupported import flags and duplicate names fail the check.

| Executable | Architecture | libSystem |
| --- | --- | ---: |
| Manyan 0.33.2 | arm64 | 159 |
| Manyan 0.33.2 | x64 | 160 |

On macOS, compare `nm -nm "$binary"` entries marked `(undefined)` with
the observation and use `otool -L "$binary"` for library paths. Both
Manyan builds request `___divti3` and `___modti3` from libSystem. These entries describe external references. They do not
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
all four read-only observations on the PR. After merging, verify the
four signed predicates against the exact release commit alongside the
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
review remain tracked by #543. Windows Manyan has separate audited
build, native test, immutable publication and attestation gates.

## Consumer verification

Use the exact local managed executable corresponding to the installed
Chisel version and architecture, not the upstream archive, a downloaded
installer, or a different solver found on PATH. Compare the binary SHA-256
with that version's reviewed `src/manyan-download.ts` pin. The downloader also validates the upstream archive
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
may need a connected download. Follow GitHub CLI's
[offline bundle download](https://cli.github.com/manual/gh_attestation_download),
[trusted root](https://cli.github.com/manual/gh_attestation_trusted-root) and
[verification](https://cli.github.com/manual/gh_attestation_verify) instructions;
keep the same workflow, ref, commit and predicate restrictions when adding
`--bundle` and `--custom-trusted-root`. A local hash check, unsigned SPDX,
or a cached log is not a cryptographic attestation result.
