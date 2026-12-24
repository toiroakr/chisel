# Manyan 0.33.2 Linux runtime audit

The read-only audit compares the Linux Manyan executables pinned by Chisel
with selected static archives from the x64 and ARM64 Ubuntu runner package
versions investigated in [#543](https://github.com/toiroakr/chisel/issues/543#issuecomment-8026101017).
It checks the bytes of the executable, release archive, Ubuntu binary packages,
source descriptors, and all source payloads named by those descriptors.
The audit reads the packages without installing them or running their binaries.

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

## Limits and reproduction

The counts cover exact function and data byte matches. The report does not cover
unmatched code, establish the historical link command or source-to-object
provenance, or determine redistribution terms. The descriptor checks use
pinned hashes and the listed payload hashes. The audit does not verify the
descriptors' OpenPGP signatures.

The [Manyan Linux runtime audit workflow](../.github/workflows/manyan-linux-runtime-audit.yml)
downloads from the [Ubuntu snapshot archive](https://snapshot.ubuntu.com/)
and the [Manyan upstream release](https://github.com/soasme/manyan/releases/tag/v0.33.2).
It retains the JSON evidence for each architecture. Reproduction from the
repository root requires Python with pyelftools 0.32, `zstd`, and `curl`.

```sh
python3 scripts/observe-manyan-linux-runtime.py amd64 ./audit-inputs --fetch
python3 scripts/observe-manyan-linux-runtime.py arm64 ./audit-inputs --fetch
```

## Source notices

Both architectures must reproduce [the packaged notice file](../licenses/manyan-linux-runtime.txt)
byte for byte from the verified source payloads. Each section starts with
`===== path =====` and a newline, followed by the original bytes and a newline.
The sections are sorted by path. The report records each text's SHA-256 under
its originating payload. The seven sections come from:

- glibc 2.39 `LICENSES`, `COPYING` and `COPYING.LIB`
- GCC 13.3.0 `COPYING3` and `COPYING.RUNTIME` inside the nested GCC source archive
- `debian/copyright` in each source package, prefixed by the source package name

Both snapshots supply identical texts despite their different package revisions.
The packaging files describe a broader set of components than the observed
archive members. The audit preserves the supplied terms without deciding which
exceptions apply, or whether further source or relinking materials are needed.

## Comparing the signed SPDX observation

The Linux Manyan SPDX document records `ubuntuArchiveComparison` in its
observation. It identifies the executable, upstream archive, snapshot,
Ubuntu packages and source descriptors by their names or hashes. These
packages are comparison inputs. Matching bytes alone cannot establish
which package the upstream build used.

The read-only audit regenerates the [reviewed summary](../scripts/manyan-linux-runtime-evidence.json).
For `reportSha256`, take the Python report before the workflow adds
`architecture` and `sourceCommit`, sort `matches` and `readOnlyObjects` independently
by archive, member, symbol and length, and serialize with Python's
`json.dumps(report, sort_keys=True, separators=(",", ":"))`.
Hash the resulting ASCII bytes without a trailing newline. The digest
covers function and object identities, byte hashes, file context, static archives
and source payloads, including the notice inventory. Changing just one
match while retaining the same totals changes the digest.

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
