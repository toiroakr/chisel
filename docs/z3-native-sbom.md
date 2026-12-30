# Windows Z3 candidate SBOM

> This is a record of an earlier plan. Chisel built its own Windows Z3 as a
> candidate and never published it. It now downloads the official build. The
> workflows, scripts and inventories described here were removed, and the
> links to them, like the commands below, are for
> [the last commit that had them](https://github.com/toiroakr/chisel/tree/677bc4b3a0d073692e3a4de09733c4630afa42e2).
> The record stays because it explains the notices kept under `licenses/`.

The per-executable SPDX 2.3 documents describe the exact pinned Zig 0.15.2
Windows x64/ARM64 candidate bytes, pinned upstream Z3 source archive,
231 audited Zig/runtime source inputs, 14 notice digests, pinned build tools, and observed PE system DLL imports. Neither
CMake/Ninja nor external Windows system libraries are shipped components.
The documents do not prove the complete retained static-link or header
inventory or clear redistribution obligations.

After independent reproduction and exact Windows native tests, the candidate
workflow generates and verifies the per-executable signed SPDX predicates
for the candidate. It checks exact source SHA and workflow identity, subject
digest and predicate equality. Only evidence is uploaded in the SBOM artifact.

After a successful `gh attestation verify` with the expected signer, source
commit and SPDX predicate type, save its fresh `--format json` output.
From the matching source checkout, run
`python3 scripts/z3-native-sbom.py verify-predicate --binary "$exe" --spdx "$spdx" --verification "$report"`.
The command compares the signed predicate with the supplied document. It
derives the expected subject name from the pinned binary size and SHA-256,
so the local filename can differ. It checks the SPDX root package, executable
file, checksums, verification code and containment. The command itself
does not authenticate a saved report or establish redistribution rights.

To verify a downloaded candidate, check out the source commit used to
build it and add `--candidate "$directory"` to the same command. Keep the
SPDX documents and verification reports outside that directory. Its files
must match the names and SHA-256 digests in `candidateAssetSha256` in the
binary package's JSON comment.

The [WIDL candidate](https://github.com/toiroakr/chisel/actions/runs/51927924749)
contains 18 files. These are the two executables, 14 pinned notices
including `mingw-w64-widl.txt`, a copy of `licenses/README.md` named
`README-licenses.md`, and the original `SHA256SUMS`.
Rewriting the checksum file changes the signed inventory even if all its
lines still verify. Older documents without the inventory support only
the single-executable check.

The workflow retains its signer path, `.github/workflows/publish-z3-windows.yml`.
A main push changing that workflow, `.gitattributes`, the Windows Z3
notice manifest, any of the 14 notice files or the shipped license README
refreshes the candidate. Changes to the candidate build scripts, compiler pins,
notice checks, SBOM inputs and validators, Node version file, Z3 integration
code, native tests, fixture or CLI example also trigger a fresh run. It can complete with signed candidate evidence alone.
The job checks visible release state before and after signing. It rejects
a visible draft, a tag without a visible release, or a change in state.
A manual dispatch still fails for an unpublished candidate. Both triggers
require full read-only verification of an existing immutable release.
The workflow cannot obtain a release App token and the CLI has no write
phase. A successful push run does not establish publication.

The original 16-file candidate (artifact 17673322723) predates the
header supplements. The next inventory added a seventeenth file,
`zig-0.15.2-z3-header-notices.txt`, and updated `SHA256SUMS`. The supplement
preserves the exact ReactOS, Wine, Danny Smith and Lockless attribution
blocks shared by the two architectures, including the original Lockless
disclaimer spelling. It also preserves the exact referenced upstream
MinGW-w64 DISCLAIMER, DISCLAIMER.PD and AUTHORS texts (identical in v13.0.0
and v14.0.0), independently hash-checked. The release inventory and SPDX inputs require the
same pinned bytes. This change leaves the executable pins unchanged.

The current 18-file candidate adds the [WIDL source notices](../licenses/mingw-w64-widl.txt).
The executable pins stay the same. The signed predicates include the new
notice digest and the updated guide and checksum list.

New publication is explicitly blocked until the #543 notice audit and owner
approval of release App permissions are complete. The owner has approved the
release App Administration read permission and installation update; the
[main diagnostic run](https://github.com/toiroakr/chisel/actions/runs/51494067405)
on commit `b70b6fa0c28cb4752b254df56e14fc42321afa2d` successfully requested
a repository-scoped read-only token and checked the immutable release policy.
This resolves the Administration read diagnostic, not the remaining notice
audit or the end-to-end release verification. Removing the blocker requires
a separately reviewed change documenting the completed audit and authorization;
a candidate SBOM is not authorization. Do not retry an old failed publication job or add
a production manifest pin before actual immutable publication and downloaded
asset/provenance verification. Zig 0.17.1 experiment bytes are not supported
by this generator.

## Exact link audit (unpublished candidate)

The earlier Zig 0.15.2 inventory run [51248454566](https://github.com/toiroakr/chisel/actions/runs/51248454566) produced exact-hash verbose relinks. Re-downloading its two evidence artifacts verified the ZIP digests. Both driver logs enumerate 904 Z3 source objects, one direct CRT object and 32 archive inputs; 1,200 x64 and 1,068 ARM64 toolchain-header paths were inventoried. Link inputs alone do not establish which archive members were selected.

The separate **Windows Z3 link audit (candidate evidence only)** PR workflow uses the same pinned build requirements, preserves the original executable, replays the exact verbose driver link with map/trace diagnostics and verifies the replay against the independently established binary hashes. Its evidence includes archive selection, full header file hashes, conservatively extracted header notice comments, raw map/trace and compiler-cache manifests. The added source-object-path fingerprint and archive-name constraints derive from both historical logs. The audit has read-only repository permission and no release or signing steps. Failed evidence is diagnostic, not a verified candidate; a successful replay still requires per-file attribution and review of the selected runtime/archive members and header exceptions. Do not use this workflow as a publication authorization or substitute the Zig 0.17.1 experiment for the pinned 0.15.2 candidate.

The first complete selection run [51413914248](https://github.com/toiroakr/chisel/actions/runs/51413914248)
recorded 110 x64 and 107 ARM64 selected archive-member records (including three
observed import-member records per architecture), and full hashes for 1,200 and
1,068 headers respectively. The two downloaded ZIP digests and raw map/trace
digests are recorded in #532 and #543. The ARM64 header set is a subset of x64,
with identical overlapping file hashes. The audited baseline now pins the
canonical full selected records (including trigger symbols) and header
inventories. It also maps 106/103 selected implementation archive members other
than compiler_rt to 107 distinct reviewed sources: the ambiguous MinGW
`misc.obj` is assigned to gdtoa based on the `__Balloc_D2A` trigger and link map,
not merely the basename. The import-member observations are not the complete
PE import table. Neither archive selection nor header presence proves all
retained code.

The 107 mapped files and 234 reviewed direct CRT/runtime source candidates are
pinned from Zig commit `e4cbd752c8c05f131051f8c873cff7823177d7d3`. Their retrieved
Git blob identities and historical cache input sizes were checked. The new
audit verifies the reviewed paths in its own compiler-cache manifests and their
exact SHA256 bytes in the installed hash-locked Zig wheel. It preserves the raw
evidence before applying this gate and emits verified source metadata only
after success. Of the 234 candidates, 231 are all the nonzero-size compiler_rt source inputs
observed in both historical cache manifests; the other three are the two
direct CRT source candidates and a standard-library math helper. Both histories
also contain exactly 66 zero-size `*_test.zig` entries (not file-content size
observations); the audit pins that distinct path set separately and does not
claim those test bodies were read or linked. All nonzero compiler_rt source
paths, sizes and upstream bytes were independently checked. This is not a
complete standard-library or retained-code dependency closure. The publication blocker remains
in place pending the broader per-file/exception review and owner approval.

### Direct C++ object files

The [original and combined builds](https://github.com/toiroakr/chisel/actions/runs/51884038336)
used the same 904 Z3 C++ object files in the same order on each architecture.
The link audit checks both the original and combined replays against that
architecture's `sourceObjects` entry. The candidate SPDX static runtime
comment records the historical comparison and `sourceObjectsObservedRun`.

To reproduce the fingerprint from `observed-link.json`, take the
`directObjects` array in linker order and omit the separately checked
`crt2.obj`. Each remaining entry contains the relative `path` and the
SHA-256 of the object file in `sha256`. Hash the UTF-8 bytes of
`json.dumps(rows, sort_keys=True, separators=(",", ":"))` with SHA-256.
This checks the files before the linker discards unused sections.
It does not cover archive members or determine which headers contributed
to the final executable.

### Comparing the runtime archive objects

The archive name tables contain build-specific cache paths. Comparing
whole archives can also pick up changes to members the linker never
loaded. For each selected implementation name in the pinned linker trace,
the audit uses `zig ar t` to enumerate the matching paths in that archive.
It then reads the COFF archive independently and requires a one-to-one
match on those full paths. Both `libmingw32:misc.obj` entries count,
including the one outside the gdtoa attribution. Import records are
excluded.

The original and combined replays must match the same per-architecture
fingerprint. The reference comes from the Zig 0.15.2 macOS ARM64 wheel
(SHA-256 `acae2a9ce67ed249ad68d42c21bc73b5f9d51a33ba5ea42f609f78683e8d9bb7`).
A small C++ program writing an integer through `std::cout` generated the
runtime archives with `zig c++ -target <cpu>-windows-gnu -O3 -DNDEBUG -g0
-static -s -Wl,--stack,8388608` for `x86_64` and `aarch64`. I repeated
each build with fresh caches after the combined header substitution.
Ten MinGW objects changed per architecture. None matched a selected
name from [the Z3 trace](https://github.com/toiroakr/chisel/actions/runs/51884038336).

| Target | Selected names | Matching objects | Object bytes |
| --- | ---: | ---: | ---: |
| x64 | 107 | 108 | 2,994,385 |
| ARM64 | 104 | 105 | 2,796,308 |

`runtime-archive-objects.json` contains sorted triples of archive stem
and member basename joined by a colon, byte count and SHA-256 of the
entire member payload. The count and compact JSON digest appear in
`observed-link.json` under `archivePayloads`.

`runtime-archive-inventory.json` lists all objects in `libmingw32`, `c++`,
`c++abi`, `compiler_rt`, `unwind` and `zigc` in the same format. The
[hosted replays](https://github.com/toiroakr/chisel/actions/runs/51898519953)
matched the local inventories for both header configurations. Of 580 x64
objects, 570 were identical across configurations. On ARM64, 520 of 530
were identical.

To reproduce `archiveInventory` in `observed-link.json`, partition the
sorted rows without dropping duplicates. The `headerObjects` group covers
ten `libmingw32` members, each with the extension `.obj`:

- `dmoguids`, `dxguid`, `dxva-uuid`, `ksuser`, `msxml2`, `msxml6`
- `strmiids`, `uuid`, `wbemuuid`, `wia-uuid`

Each must occur once and be absent from the selected implementation names.
Compare the count and compact JSON digest of these rows with the pin for
the replay variant (`original` or `combined`). Compare the remaining rows
with the same `shared` pin for both variants of that architecture. These
checks concern the archive inputs. They cannot establish which bytes
reached the executable or resolve the notice review.

The ten differences also inform the Windows candidate exclusion check.
Four of these MinGW units (`uuid.c`, `strmiids.c`, `dxguid.c` and
`wia-uuid.c`) already contributed to the six original GUID sets. The
check also recompiles `dxva-uuid.c`, `dmoguids.c`, `msxml2.c`, `msxml6.c`,
`wbemuuid.c` and `ksuser.c` with the original headers. On both targets
these twelve units supplied 6,548 distinct nonzero GUIDs and property
keys, including 533 beyond the original 6,015. Their 507 nonzero format
identifiers were unchanged. Each recompiled set matched the corresponding
local archive member. The check pins each set separately and scans the
entire executable for complete values at every byte offset. Partial and
transformed values are outside its scope.

### Additional MinGW constants in the Windows Z3 check

The candidate check also recompiles 52 other C files under
`lib/libc/mingw/libsrc` from Zig 0.15.2. These include `msxml-uuid.c`
and `sensorsapi.c`. Each object must pass the same COFF checks as the
original twelve. The local x64 and ARM64 builds yielded identical sets
per file. The union across all 64 files contains 6,781 distinct 16-byte
values and 1,456 distinct 20-byte keys. That adds 1,689 values and 14
nonzero format identifiers to the original check. Both candidates passed
the scan for all 8,237 values and 521 format identifiers.

To reproduce `Z3_LIBSRC_SHA256`, sort the distinct raw values for each
additional file. Prefix each value with its length as one byte,
concatenate and take the SHA-256 hex digest. Map each C basename,
including the extension, to its digest. Hash this mapping as compact
JSON with sorted keys and no trailing newline. This preserves which
values came from each file even if the union stays unchanged.

The scan covers complete byte strings in the executable. Other objects,
partial values and transformations still need separate evidence. The
Windows Z3 publication block stays in place.

### Checking the runtime comparisons in SPDX

Read the JSON comment on `SPDXRef-StaticRuntime`. The
`runtimeMatchesObservedRun` field identifies the reviewed
[x64](https://github.com/toiroakr/chisel/actions/runs/51806121365/artifacts/17857294028)
and [ARM64](https://github.com/toiroakr/chisel/actions/runs/51806121365/artifacts/17858040873)
replays. The four groups under `runtimeMatches` correspond to the same
keys in each artifact's `verified-reviewed-sources.json`. A new exact
audit recomputes all four groups and checks them against the inventory
used to generate the candidate SBOM.

| Group | Comparison | x64 bytes | ARM64 bytes |
| --- | --- | ---: | ---: |
| `compilerRuntimeData` | Five arrays from Zig sources | 6,952 | 6,952 |
| `mingwData` | Six ranges from MinGW sources | 806 | 806 |
| `contextSave` | Assembled libunwind register save | 218 | 152 |
| `stackProbe` | Assembled compiler runtime probe body | 48 | 28 |

The additional `runtimeDataMatches` field records data from the
[exact and combined replays](https://github.com/toiroakr/chisel/actions/runs/51864415819)
identified by `runtimeDataMatchesObservedRun`. The original observations
contain the Ryu fixed-format tables, gdtoa tables and math errors.
The decimal table records come from comparing those same section maps
with the pinned executables and Zig wheel. The current audit repeats
all four comparisons on both the exact and combined builds.

| Group | x64 bytes | ARM64 bytes |
| --- | ---: | ---: |
| `libcxxRyuData.tables` | 104,903 | 104,903 |
| `libcxxDecimalTables` | 22,224 | 22,224 |
| `gdtoaTables` | 108 | 92 |
| `mathErrors` | 300 | 300 |

The math error record includes the 274-byte message prefix already
present in `runtimeMatches.mingwData`. Count it once. Including both
sets of comparisons gives 135,285 distinct bytes on x64 and 135,183
on ARM64. Older predicates only contain the original comparisons.

After verifying the signed subject, hash `bytes` bytes at each file
`offset` in the corresponding executable and compare with `sha256`.
The ARM64 probe's separate forwarding branch is outside the recorded
body. For each data record, `sourceSha256` identifies the file at
`source` relative to the Zig library directory. These comparisons
overlap the runtime section totals and leave other bytes unattributed.

The `runtimeReferences` field preserves the `stdioOptions` and `crtExit`
records on both targets and `x64HalfSites` on x64. Its
`runtimeReferencesObservedRun` identifies the
[exact and combined observations](https://github.com/toiroakr/chisel/actions/runs/51874776849).
The current audit compares fresh results from the exact and combined
replays with the complete reviewed group before writing the individual
fields in `observed-link.json`. The candidate SBOM
includes those historical records only for the matching PE digest.

Use the PE section table to convert the accessor and exit RVAs to file
offsets before hashing their instruction bytes. The stdio storage offsets
and all three x64 half offsets are already file offsets. The half table
referenced from `exp` also appears in `compilerRuntimeData`. These records
overlap other ranges and do not provide additional coverage totals.

### Zig compiler runtime symbols

The exact-link audit groups every `compiler_rt:compiler_rt_zcu.obj` text
label by its PE address and file offset. In `verified-reviewed-sources.json`,
`compilerRuntimeSymbols` pairs each export with its weak alias or records
a named helper. Each group identifies a candidate Zig file and a declaration
or export name in the verified input. The source hash, labels, address,
file offset and any matching unwind interval are pinned together.

| Target | Text starts | Distinct candidate files | Starts with unwind bounds | Bytes within those bounds |
| --- | ---: | ---: | ---: | ---: |
| x64 | 25 | 23 | 24 | 15,991 |
| ARM64 | 21 | 20 | 19 | 11,572 |

The original builds in [run 51759931083](https://github.com/toiroakr/chisel/actions/runs/51759931083)
and two earlier runs produced identical records for each architecture.
The `___chkstk_ms` entry on both architectures and `__chkstk` on ARM64
have no matching unwind start. The text-start and file counts include
these entries. The two unwind columns exclude them.

The audit separately extracts the Windows assembly for each target from
the pinned `compiler_rt/stack_probe.zig` input and assembles it with Zig
0.15.2. It requires a relocation-free COFF text section and a unique
byte match in the verified executable at the mapped `___chkstk_ms`
offset. The `stackProbe` record includes the body hash, length, file
offset and RVA. On ARM64 it also records the `__chkstk` entry after
checking the four-byte branch to that body.

| Target | Body RVA | Matched bytes through return | Additional branch RVA |
| --- | --- | ---: | --- |
| x64 | `0x160a260` | 48 | none |
| ARM64 | `0x148927c` | 28 | `0x1489278` |

The replay measures the matching instructions through the return. It
does not infer padding or the end of a section from the next label.
The unwind counts above are subsets of the existing runtime ranges. A matching name
cannot distinguish inlined dependencies or prove attribution of every
byte to a particular source file. The publication gate remains in place.

### Executable input sections

The exact and combined replays also request `/lldmap` from the same Zig
0.15.2 linker invocation. The ordinary `/map` groups adjacent input
sections with the same name. A single `.text` entry can span multiple
objects. Exception records also omit some leaf routines.

`link.lldmap` preserves the input layout. For the selected implementation
objects and `crt2.obj`, `runtime-input-sections.json` records each observed
nonempty text contribution, its RVA, file offset, length and SHA-256 of
the bytes in the pinned executable. Direct inputs must match the exact
driver arguments. Archive paths must occur in the corresponding library's
`zig ar t` output. When multiple entries share a basename, only one path
may contribute executable bytes under that member label. The raw map
preserves that path for review. The checker requires every reviewed
runtime text label to land inside a contribution from its own object at
the same file offset. Multiple labels can share one range. Ambiguous
member names, overlapping contributions and non-executable or unbacked
intervals fail the replay.

`observed-link.json` binds the raw map and the canonical JSON records.
The combined experiment includes both files in its unsigned SPDX replay
digests. These are input section boundaries. They can include padding,
several functions or inlined code. The observations leave exclusive source
attribution, data outside text sections and redistribution permission open.

The candidate SPDX evidence pins the canonical section records from
[run 51783163392](https://github.com/toiroakr/chisel/actions/runs/51783163392)
([x64](https://github.com/toiroakr/chisel/actions/runs/51783163392/artifacts/17848753903),
[ARM64](https://github.com/toiroakr/chisel/actions/runs/51783163392/artifacts/17847949738)).
Both the exact and combined replays must reproduce the digest and per-library
counts, including the direct startup object as a separate group.

| Target | Text inputs | Bytes | Labels | Distinct label RVAs | RVAs outside reviewed unwind ranges |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 829 | 517,674 | 2,273 | 2,035 | 2 |
| ARM64 | 824 | 503,368 | 2,260 | 2,026 | 709 |

Each input in these runs had at least one label. Aliases at one RVA count
once in the last two columns. An address inside a reviewed half-open
interval is covered even if it differs from the start. On x64, compiler_rt
and libunwind each account for one address outside the intervals. On ARM64
the counts are 463 for libc++, 195 for libc++abi, 26 for libmingw32, 21 for
libunwind and two each for compiler_rt and `crt2.obj`. Section bytes and
unwind bytes overlap. Adding them would double count code.

### Comparing runtime object code before and after linking

Both the exact replay and the combined header experiment write
`runtime-coff-code.json`. For each nonempty archive text contribution
in the LLD map, follow the full object path into the reviewed COFF
archive. This distinguishes the two MinGW objects named `misc.obj`.
Match the section name and size within that object and use each matching
section at most once. The record includes the one-based section index,
the object digest, the input and output text digests, the linked RVA and
the relocation offsets and types. The combined SPDX evidence includes
the report digest.

| Target | Archive members with text | Sections | Linked bytes | Relocations | Bytes compared |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 95 | 828 | 516,660 | 11,303 | 471,448 |
| ARM64 | 92 | 823 | 502,252 | 13,692 | 447,484 |

The [original maps](https://github.com/toiroakr/chisel/actions/runs/52016034325)
and the [combined experiment](https://github.com/toiroakr/chisel/actions/runs/51998376094)
give the same records per target. Compare each span between relocations
byte for byte, including the first and last spans. The table counts these
whole bytes. In each ARM64 instruction the audit additionally compares the
bits outside the relocation immediate. This checks 142,774 more bits in
13,692 instructions. Four of the relocations are section-relative ADD
instructions in `cxa_exception_storage.obj`. The reviewed executable has
two high-offset ADDs with a 12-bit shift and two low-offset ADDs without a
shift. The audit compares the shift along with the opcode and registers.
The relocation type numbers are listed in the
[PE/COFF format](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format#arm64-processors).

Unknown types, overlapping fields, out-of-range fields and unaligned ARM64
instructions fail the audit. The complete input and output hashes still
cover all bytes.

This check does not reconstruct the relocation targets, count direct
objects such as `crt2.obj`, or attribute inlined header code. The numbers
overlap the mapped sections above. The Windows publication block remains
in place.

### Comparing initialized runtime data

The exact and combined replays also produce `runtime-coff-data.json`.
The [two builds](https://github.com/toiroakr/chisel/actions/runs/52020353270)
give identical records per target. For each file-backed archive contribution
in `.data`, `.rdata`, `.xdata`, `.CRT`, `.tls` and constructor sections,
use the same object path and section lookup as for code. Compare the spans
outside the four-byte and eight-byte relocation fields. Pin the full
record list, including omissions, and bind its digest in the combined SPDX.

| Target | Matched sections | Linked bytes in matches | Four-byte fields | Eight-byte fields | Bytes compared |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 1,289 | 252,740 | 1,698 | 3,175 | 220,548 |
| ARM64 | 1,016 | 242,314 | 530 | 3,165 | 214,874 |

The table excludes these mapped inputs, which remain in the report.

- Multiple COFF sections share a name and size within the same object
  for 18 x64 contributions (1,000 bytes) and four ARM64 contributions
  (372 bytes). Record the candidate indices without choosing one.
- The 48-byte `.rdata` contribution from `tlssup.obj` contains the
  40-byte TLS directory (`_tls_used`) followed by the eight-byte
  `__dyn_tls_init_callback` pointer. Outside the five relocation fields,
  only byte 38 changes, from `0x00` to `0x40` on both targets. Preserve
  the input and output digests for the entire contribution separately.

Direct objects, zero-fill storage and `.pdata` are outside this comparison.
The linker can reorder exception entries. The map alone cannot identify
each final entry by its original position. The existing PE unwind checks
remain separate. Matching data does not establish source attribution for
relocated pointers or change the publication gate.

### Checking absolute pointers in archive data

Both replays also check the eight-byte fields in the table and the five
pointers in each TLS contribution. The [original and combined maps](https://github.com/toiroakr/chisel/actions/runs/52029231973)
give the same results on each target.

| Target | Pointers | Named targets | Local section references | Nonzero addends |
| --- | ---: | ---: | ---: | ---: |
| x64 | 3,180 | 3,107 | 73 | 409 |
| ARM64 | 3,170 | 3,106 | 64 | 401 |

Read the primary COFF symbol for each absolute relocation. Resolve a
named target to a single linker map entry. For a static symbol, check
that the definition belongs to the referencing archive member. For a
local `.rdata` section reference, require a single mapped contribution
from that member with the referenced COFF index and an in-range addend.

At the preferred image base of `0x140000000`, the on-disk pointer must
equal the target address plus the original eight-byte addend. Each row of
`runtime-absolute-pointers.json` records the referencing member, slot RVA,
symbol, defining owner, target RVA and addend. Pin the sorted rows for each
architecture and include the file digest in the combined SPDX. This check
excludes ambiguous input sections, four-byte relocations and load-time
rebasing. The Windows publication gate remains closed.

### Resolving the remaining initialized archive data

For the same mapped, file-backed archive inputs, replay each candidate
section before choosing a COFF index. Check the absolute pointers above,
then reconstruct each four-byte field from the original relocation.

- For x64 REL32, use the referenced text section in the same archive
  member. Add the signed input displacement to the section RVA and
  subtract the RVA immediately after the field.
- For image-relative references in `.xdata`, require a zero addend and
  the RVA of `__gxx_personality_seh0` in `c++abi:cxa_personality.obj`.
- In the 48-byte TLS contribution, require byte 38 to start at zero and
  set it to `0x40` before comparing the entire contribution.

Each mapped span must have one byte-identical reconstruction, with no
reuse of an input section. This resolves the 18 x64 and four ARM64
ambiguous contributions above, plus the TLS contribution on each target.

| Target | Matched sections | Bytes | REL32 fields | Handler RVAs |
| --- | ---: | ---: | ---: | ---: |
| x64 | 1,308 | 253,788 | 1,410 | 530 |
| ARM64 | 1,021 | 242,734 | 0 | 530 |

The pinned `resolvedArchiveData` rows in `observed-link.json` list the
member, mapped RVA and one-based COFF section index. The combined SPDX
binds that file. This comparison excludes direct objects, zero-fill
storage, `.pdata` and load-time changes. It leaves the publication gate
in place.

### Exit forwarding and the invalid parameter handler

Both the exact and combined replays check the last two labels of the
direct `crt2.obj` text input. The [x64](https://github.com/toiroakr/chisel/actions/runs/51799485267/artifacts/17855210844)
and [ARM64](https://github.com/toiroakr/chisel/actions/runs/51799485267/artifacts/17855314615)
maps place `_crt_atexit` in the import thunk for
`api-ms-win-crt-runtime-l1-1-0.dll`. The audit reconstructs the branch
displacement from the mapped addresses and compares the complete sequence
against executable bytes. The `crtExit` record in `observed-link.json`
contains the three RVAs, byte count and SHA-256.

| Target | `atexit` | `__mingw_invalidParameterHandler` | `_crt_atexit` | Bytes |
| --- | --- | --- | --- | ---: |
| x64 | `0x15b0ed0` | `0x15b0ee0` | `0x1630d70` | 22 |
| ARM64 | `0x1433884` | `0x1433888` | `0x14ae3c8` | 8 |

On ARM64 the branch and return account for the two direct CRT labels
outside the unwind intervals. The x64 comparison includes both frame
sequences and the six bytes of alignment padding. These results agree
with the forwarding call and the handler without diagnostics in the
pinned `libc/mingw/crt/crtexe.c`. The comparison stops at the mapped
target. It does not inspect the system DLL, establish which headers
contributed code or change the publication gate.

### Destinations in the MinGW startup code

The link replay verifies all 67 x64 and 102 ARM64 code relocations in
the pinned `crt2.obj` text section. It reads the COFF symbol references,
checks the linked PE addresses and uses the same displacement and immediate
comparison as the [Windows Manyan audit](manyan-windows-link-audit.md#resolving-startup-code-relocations).
The `crtCodeRelocations` report in `observed-link.json` lists the reference
offset, relocation type, symbol name, owner, target RVA and addend. The
canonical digest covers all entries as well as their order.

The comparison identifies where these instructions point in the candidate,
including import thunks and slots. It does not attribute code inside system
DLLs or identify every header that contributed instructions to the build.

### Runtime data inputs

The exact and combined replays also produce `runtime-data-sections.json`.
Each entry identifies the selected archive member or direct `crt2.obj`,
the input section, its RVA and size, and all matching linker map labels.
The file offset and SHA-256 cover bytes in the final PE. Both fields are
null for `.bss` inputs, including named subsections, which must lie entirely
in the virtual tail of `.data`.

The candidate SPDX summary pins the canonical records reconstructed from
the [x64](https://github.com/toiroakr/chisel/actions/runs/51788337161/artifacts/17850602386)
and [ARM64](https://github.com/toiroakr/chisel/actions/runs/51788337161/artifacts/17850891314)
linker maps and the matching candidate executables. The combined
[x64](https://github.com/toiroakr/chisel/actions/runs/51788337161/artifacts/17850801642)
and [ARM64](https://github.com/toiroakr/chisel/actions/runs/51788337161/artifacts/17850217479)
maps give the same records.

| Target | Inputs | File bytes | Zero-fill bytes | Labels |
| --- | ---: | ---: | ---: | ---: |
| x64 | 2,205 | 278,432 | 9,012 | 1,465 |
| ARM64 | 1,658 | 253,514 | 8,972 | 1,456 |

The file counts include exception metadata, thread-local storage and
initialization records. On each target 270 labels in the output `.rdata`
section map to `.xdata` inputs. The digest also covers inputs without
labels. These boundaries identify linked objects. They leave source-level
attribution, header use and redistribution review open.

### Additional charconv data

Both the exact and combined Windows link replays write `charconv-tables.json`.
It reports six more file ranges per target from `c++:charconv.obj`.
For each comparison, check the header hashes relative to Zig's `lib`
directory and hash the indicated byte range at the file offset in the
matching PE. Replays of [these maps](https://github.com/toiroakr/chisel/actions/runs/51975300318)
give the same 5,924 bytes on both targets.

| Input | Bytes |
| --- | ---: |
| Digit alphabet | 36 |
| Special and ordinary precision thresholds for float | 252 + 176 |
| Special and ordinary precision thresholds for double | 1,560 + 2,512 |
| Powers of two and adjacent decimal strings | 19 + 1,369 |

The alphabet occurs seven times per executable. Only the section with
the matching member and label counts here. The first five records use
`to_chars_floating_point.h`, which credits Microsoft under Apache-2.0
with the LLVM exception. The [runtime supplement](../licenses/zig-windows-runtime.txt)
preserves the Microsoft copyright and SPDX lines shared by that header
and `libcxx/src/charconv.cpp`. The [LLVM license](../licenses/zig-libcxx.txt)
contains the full terms. The [Ryu notices](../licenses/zig-libcxx-ryu.txt)
describe separate source files.

The last range starts at `POWERS_OF_TWO`,
immediately after the 696 powers of ten. It compares the 19 exponents
from `str_to_float.h` and the NUL-terminated sequence of an empty string
and the decimal digits of 5¹ through 5⁶⁰ from `high_precision_decimal.h`.
Only the exponents have a label here. The adjacent bytes alone do not
identify a particular string reference.

The ranges are part of the existing runtime data sections. They are
separate audit evidence outside the signed candidate's table comparisons
and do not resolve the redistribution review.

### MinGW standard I/O options

Both replays check the two MinGW accessors against the addresses of their
own eight-byte `options` objects. Both labels have the same name. The audit
uses the archive member to distinguish them, checks the pinned C source
and compares the full text and initialized data contributions in the PE.
The resulting records are under `stdioOptions` in `observed-link.json`.

| Target | Accessor | Text RVA | Bytes | Data RVA | Initial value |
| --- | --- | --- | ---: | --- | --- |
| x64 | `__local_stdio_printf_options` | `0x15b1060` | 13 | `0x2052070` | `0x24` |
| x64 | `__local_stdio_scanf_options` | `0x162e650` | 13 | `0x2052348` | `0x02` |
| ARM64 | `__local_stdio_printf_options` | `0x14339f8` | 12 | `0x1eb2070` | `0x24` |
| ARM64 | `__local_stdio_scanf_options` | `0x14aa710` | 12 | `0x1eb22b0` | `0x02` |

The x64 load-address instruction uses a displacement from the next
instruction, 11 bytes after entry. ARM64 uses the page difference and
the low 12 bits of the target address. Both ARM64 entry points are
outside the unwind intervals. These byte counts overlap the input
section totals above.

In the pinned Zig 0.15.2 wheel, `libc/include/any-windows-any/corecrt_stdio_config.h`
defines the legacy wide specifier flags as 4 for printf and 2 for scanf.
The printf initializer also includes the standard rounding flag (32).
The [notice supplement](../licenses/zig-0.15.2-z3-header-notices.txt)
contains the original opening comments from that Wine header and both
`libc/mingw/stdio/ucrt___local_stdio_*_options.c` files, plus the referenced
`DISCLAIMER.PD`. I compared those comments and the candidate bytes using
the exact and combined maps from [run 51869538554](https://github.com/toiroakr/chisel/actions/runs/51869538554).
This comparison covers the initial values and accessors only. It cannot
identify all uses of the macros or settle redistribution obligations.

### Ryu tables in libc++

The five lookup tables in `libcxx/src/include/ryu/d2fixed_full_table.h`
account for 104,903 bytes of the data inputs on each target. The header
ships in the pinned Zig 0.15.2 wheel. Its copyright and Boost license
text also appear in the [Ryu notice](../licenses/zig-libcxx-ryu.txt).

The [x64](https://github.com/toiroakr/chisel/actions/runs/51807326127/artifacts/17858016444)
and [ARM64](https://github.com/toiroakr/chisel/actions/runs/51807326127/artifacts/17857601652)
maps and both combined experiments from that run gave the same table
contents when compared locally with the candidate executables.

| Array | Element type | Bytes |
| --- | --- | ---: |
| `__POW10_OFFSET` | uint16_t | 128 |
| `__POW10_SPLIT` | uint64_t | 29,376 |
| `__POW10_OFFSET_2` | uint16_t | 138 |
| `__MIN_BLOCK_2` | uint8_t | 69 |
| `__POW10_SPLIT_2` | uint64_t | 75,192 |

Both link replays record `libcxxRyuData` in `observed-link.json`.
Each comparison encodes the header's integers in little-endian order,
checks the corresponding label at the start of a complete `d2fixed.obj`
input section and compares its bytes in the PE. The offsets and hashes
can be checked against `runtime-data-sections.json`. These ranges are
already included in the data totals above. This comparison covers
the tables only and leaves the Ryu machine code unaudited.

### Decimal conversion tables

The replay also compares eight complete Ryu sections and a range
within the read-only data of `charconv.obj`. The inputs are from the
pinned Zig 0.15.2 wheel, relative to `lib/libcxx/`.

| Input | Tables | Bytes |
| --- | --- | ---: |
| `src/include/ryu/d2s_full_table.h` | Double inverse and forward powers of five | 4,672 + 5,216 |
| `src/ryu/d2s.cpp` | Adjustment and maximum shifted mantissa | 309 + 184 |
| `src/ryu/f2s.cpp` | Adjustment and maximum shifted mantissa | 39 + 44 |
| `src/ryu/f2s.cpp` | Float inverse and forward powers of five | 248 + 376 |
| `libc/src/__support/detailed_powers_of_ten.h` | 696 normalized powers of ten | 11,136 |

For the last row, the LLVM header cites a [Wuffs table generator](https://github.com/google/wuffs/blob/788479dd64f35cb6b4e998a851acb06ee962435b/script/print-mpb-powers-of-10.go).
That script covers exponents −307 through 288. All 596 entries in the
[Wuffs snapshot at that revision](https://github.com/google/wuffs/blob/788479dd64f35cb6b4e998a851acb06ee962435b/release/c/wuffs-unsupported-snapshot.c#L11594-L12192)
match the middle 9,536 bytes of the LLVM table (little-endian SHA-256
`a13e946cb24ade2c488308efc3f3c9c0dfa9369c67fcb2cdb64dfcbcde41169b`).
The header extends the range by 41 entries below and 59 above.

The check uses integer arithmetic to independently normalize each
power from 10⁻³⁴⁸ through 10³⁴⁷ to the interval [2¹²⁷, 2¹²⁸), rounding
down. It compares the resulting 128-bit integers with the low and high
words in the header and the exact interval from `DETAILED_POWERS_OF_TEN`
to `POWERS_OF_TWO` in each PE. This tests table values and placement.
It cannot identify the generator used for a build or establish which
implementation code survived the link.

### Decimal conversion references

The [LLVM parser](https://github.com/ziglang/zig/blob/e4cbd752c8c05f131051f8c873cff7823177d7d3/lib/libcxx/libc/src/__support/str_to_float.h#L81-L88)
cites Nigel Tao's Go implementation. In the [Go 1.16 branch snapshot](https://github.com/golang/go/blob/7de0c90a1771146bcba5663fb257c52acffe6161/src/strconv/eisel_lemire.go#L169-L884),
all 696 pairs in `detailedPowersOfTen` match the LLVM table and the two
candidate executables. Encoding each low and high word as a little-endian
64-bit integer gives 11,136 bytes with SHA-256
`3f7be0defb24b49fe3018d816f7ea9aa84b406be6b25788b19dd9c41660fed20`.

The [generator cited by Go](https://github.com/google/wuffs/blob/ba3818cb6b473a2ed0b38ecfc07dbbd3a97e8ae7/script/print-mpb-powers-of-10.go)
differs from the version cited by LLVM only in a Go build directive.
Both use the shorter range above. Running the LLVM reference with only
the count and loop bounds extended to −348 through 347 reproduces the
full table. This does not identify which version was used historically.

The [runtime supplement](../licenses/zig-windows-runtime.txt) preserves
the original Go file credit and Go 1.16 license separately from the newer
Go license for Zig math ports. It also carries the Wuffs generator credit
and the license common to both revisions.

### MinGW data compared with source

The exact replay compares six ranges against three files from the pinned
Zig 0.15.2 wheel. The records in `verified-reviewed-sources.json` under
`mingwData` include the source digest, file offset, RVA and matched bytes'
digest. Both targets matched the same 806 bytes across these ranges in
the [original maps](https://github.com/toiroakr/chisel/actions/runs/51791898751).

| Mapped source under `libc/mingw` | Range | Bytes per target |
| --- | --- | ---: |
| `gdtoa/hd_init.c` | 256 entries at `__hexdig_D2A` | 256 |
| `gdtoa/misc.c` | Three 32-bit integers and 33 binary64 constants at four labels | 276 |
| `crt/merr.c` | Eight NUL-terminated messages at the start of the unlabeled input | 274 |

Matching the four tables adds evidence for the gdtoa assignment of
`misc.obj` despite the repeated basename. Each comparison stays inside
the corresponding input contribution. The six signed ranges exclude the
alignment gaps and the last 26 bytes of the math error input. The [runtime
notice](../licenses/zig-windows-runtime.txt) includes the three source
attributions. These matches leave other data and inline code unaudited.

#### Math error messages and offsets

The exact and combined audits also reconstruct the entire 300-byte
`libmingw32:merr.obj` read-only contribution in `observed-link.json`
under `mathErrors`. The 274 bytes above are part of this range.
Two zero bytes align the following six signed little-endian 32-bit
offsets. Each offset is relative to the start of the table.

The case order in `crt/merr.c` differs from the order of the error
numbers in Zig 0.15.2's `libc/include/any-windows-any/math.h`. In
numeric order (domain, singularity, overflow, underflow, total loss,
partial loss), the messages start at bytes 0, 31, 59, 163, 128 and 91
of the contribution. The table starts at file offset 29,684,352 on
ARM64 and 31,237,272 on x64. Both [exact and combined maps](https://github.com/toiroakr/chisel/actions/runs/51841290215)
match the [candidate](https://github.com/toiroakr/chisel/actions/runs/51827941046).
This comparison does not establish which header the compiler used.

#### Additional gdtoa tables

Both the exact and combined replays record `gdtoaTables` in
`observed-link.json`. I compared the [candidate](https://github.com/toiroakr/chisel/actions/runs/51827941046/artifacts/17866565458)
with the [exact and combined maps](https://github.com/toiroakr/chisel/actions/runs/51819973737)
and two further exact runs ([#699](https://github.com/toiroakr/chisel/actions/runs/51827941040),
[#702](https://github.com/toiroakr/chisel/actions/runs/51829568659)).

| Zig 0.15.2 source under `libc/mingw/gdtoa` | Label | ARM64 file offset | x64 file offset | Bytes |
| --- | --- | ---: | ---: | ---: |
| `strtodg.c` | `fivesbits` | 29,884,652 | 31,439,952 | 92 |
| `g__fmt.c` | `__add_nanbits_D2A.Hexdig` | — | 31,440,144 | 16 |

The audit reads the 23 integers as little-endian signed 32-bit values
and compares the digit array without a trailing NUL. Each comparison
uses the label in the mapped member's own `.rdata` contribution.
The ARM64 map has no corresponding `g__fmt.obj` member. The candidate's
[runtime notice](../licenses/zig-windows-runtime.txt) preserves the
1998–2001 and 1998 Lucent notices respectively. These observations are
separate from the six ranges in the signed MinGW comparison. They do
not identify every retained input or authorize publication.

### Compiler runtime data compared with source

The same report records five more ranges under `compilerRuntimeData`.
The exact replay packs the source literals as little-endian integers or
binary64 values and checks each complete labeled read-only contribution
from `compiler_rt_zcu.obj`. The five arrays occupy 6,952 bytes per target.

| Source under `compiler_rt` | Arrays | Bytes |
| --- | --- | ---: |
| `rem_pio2_large.zig` | `init_jk`, `ipio2`, `PIo2` | 16, 2,760, 64 |
| `exp.zig` | `half` | 16 |
| `exp2.zig` | `exp2dt` | 4,096 |

The first two anonymous label numbers are reversed between architectures.
The x64 PE contains two copies of the bytes for `half`. The comparison uses
the range from the input map and records the matching label and address.
All three files identify musl ports. The [runtime notice](../licenses/zig-windows-runtime.txt)
preserves the wheel's musl copyright text and 45 file-specific notices.

#### Earlier exp2 table

The table in [musl 1.1.19](https://musl.libc.org/releases/musl-1.1.19.tar.gz)
has an individual BSD notice from David Schultz. In that archive, read the
512 hexadecimal literals of `tbl` in `src/math/exp2.c` in source order.
Packing each as a little-endian binary64 value reproduces the full
`exp2dt` table from Zig 0.15.2 and the corresponding 4,096 bytes in
[both candidates](https://github.com/toiroakr/chisel/actions/runs/51927924749).
The [pinned ranges](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/scripts/z3-link-audit-pins.json) have SHA-256
`19876a7d5a51022bcc6f12a056ef2195f77efc54ac642443aabbf39e38165551`.
The same check covers the other four arrays. In both musl archives,
`__rem_pio2_large.c` provides the four signed 32-bit integers in
`init_jk`, all 690 entries of `ipio2` including the conditional tail,
and eight binary64 values in `PIo2`. These reproduce the three Zig
arrays and all 2,840 corresponding bytes in each candidate. The earlier
`exp.c` also contains the `half` pair. That pair alone cannot identify
a source.

The `exp2` table changed in newer musl. The general copyright alone does not
reproduce the earlier terms.

The supplement includes 37 blocks from [musl 1.2.5](https://musl.libc.org/releases/musl-1.2.5.tar.gz)
and eight from 1.1.19. It records the archive digests and source paths.
The selection includes math files cited by Zig's compiler runtime and
related table definitions. For `ln.c`, `lnf.c` and `__tand.c`, which are
absent from both archives, it includes `log.c`, `logf.c` and `__tan.c`
as comparison sources. A byte match does not establish the exact upstream
revision or show that all the comparison sources reached the executable.
The Windows publication gate remains closed.

#### Two copies of the half constants on x64

The [x64 candidate](https://github.com/toiroakr/chisel/actions/runs/51827941046)
contains the binary64 pair `0.5, -0.5` twice. The
[exact map](https://github.com/toiroakr/chisel/actions/runs/51849237469)
locates both copies in `compiler_rt_zcu.obj`. The x64 replay checks the
single object in the linker's `compiler_rt.lib` and records the file
offsets in `observed-link.json` under `x64HalfSites`.

| Candidate file offset | COFF section (one-based) | Evidence |
| ---: | ---: | --- |
| 31,291,232 | 134 | Offset `0x1110` in an unlabeled 5,840-byte read-only contribution. The entire contribution matches the object starting at `0x103bf`. |
| 31,295,544 | 958 | The 16 bytes at object offset `0x348ce` match `__unnamed_5`. The RIP-relative address at file offset 23,101,132 in `exp` resolves to this table. |

To reproduce the comparison, use Zig 0.15.2 `ar t` and `ar p` on the
compiler runtime archive from the x64 driver log. Check the extracted
object against `X64_COMPILER_OBJECT_SHA256` in
[`z3_link_audit.py`](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/scripts/z3_link_audit.py). Inspect the section
headers, symbols and relocations with `llvm-objdump -h -t -dr`.

In `.text$round`, the AMD64 REL32 relocations at offsets `0x63` and
`0x7b` target the section 134 symbol with addends `0x1110` and
`0x1118`. The relocation at `0x6f` in `.text$exp` targets
`__unnamed_5`. Only the latter text section appears in the candidate
map. The data match does not show that the executable calls `round`
or that no other code uses these constants. This comparison leaves
the signed ranges unchanged.

### Register save code in libunwind

The two names `__unw_getcontext` and `unw_getcontext` in
`unwind:UnwindRegistersSave.obj` share a start address. Neither PE
has an exception record starting at that address. To check the code,
the exact replay verifies the pinned Zig 0.15.2 copies of
`libunwind/src/UnwindRegistersSave.S` and its local `assembly.h`, then
uses Zig cc to preprocess and assemble the source for each Windows GNU
target. The relocation-free COFF text must occur exactly once in the
candidate, at the file offset of both labels. The audit also maps the
entire interval back to executable text in the PE.

| Target | RVA | File offset | Matching bytes |
| --- | --- | --- | ---: |
| x64 | `0x1613b94` | `0x1612f94` | 218 |
| ARM64 | `0x14925fc` | `0x14919fc` | 152 |

The `contextSave` entry in `verified-reviewed-sources.json` records each
location, length and SHA-256 digest. These bytes are measured separately
from the exception records. The comparison does not establish which
other parts of libunwind were retained or settle the notice review.

## Static archive evidence in the candidate SPDX

The generator now separates Zig as a build tool from the aggregate
`SPDXRef-StaticRuntime` package. Follow the executable's `STATIC_LINK`
relationship and parse the destination package's JSON comment. The evidence
comes from historical exact-byte replays. The generator checks each PE
against an independent audit digest before attaching that architecture's
records. A future executable needs a new audit even if the toolchain is
unchanged. Earlier signed predicates stay unchanged.

| Observation | x64 | ARM64 |
| --- | ---: | ---: |
| Selected member records including imports | 110 | 107 |
| Mapped implementation objects in libc++, libc++abi, MinGW and libunwind | 106 | 103 |
| Additional runtime source candidates | 234 | 234 |
| Distinct source hashes relative to the Zig `lib/` directory | 340 | 337 |
| Observed headers | 1,200 | 1,068 |
| Distinct matched comment blocks | 177 | 45 |

The package records the mapped paths separately from the runtime candidates.
The 66 zero-size test placeholders contribute no source digests. The notice
inventory uses wheel-relative paths. The generator cross-checks overlapping
hashes after adding the `lib/` prefix. It also checks canonical SHA-256
fingerprints of the [replay inventory](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/scripts/z3-link-audit-pins.json)
and [header index](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/docs/audit/windows-z3-observed-header-comments.json) using
sorted JSON keys, compact separators and ASCII escaping. The selected-member
and header fingerprints in each architecture record still refer to the
original observations. The aggregate has no fabricated archive checksum or
license conclusion. The replay establishes selection and leaves final section
retention and exception applicability open.

### MinGW-w64 source notices

The [runtime supplement](../licenses/zig-windows-runtime.txt) and the wheel
check cover all 57 MinGW C files in the union of the two source inventories.
The verifier checks a separate digest of the 57 paths, sizes and SHA-256
values before reading their original bytes from the pinned Zig 0.15.2 wheel.
Twelve of these appear among the 231 source pins in the build tool entry.
The wheel check covers 276 distinct files across those two lists.

- Twelve gdtoa files share six existing notice bodies. The verifier checks
  those bodies without their decorative opening and closing lines.
- For 43 other files, the supplement groups eight distinct comment blocks
  by exact bytes. The first block is included for each file. The wide
  character wrappers `mingw_wcstold.c`, `wcstof.c`, `wcstoimax.c` and
  `wcstoumax.c` also contribute their second blocks, and `mingw_wcstold.c`
  its third. The original spelling and tab-only line in `pseudo-reloc.c`
  are intentional. The header supplement already contains DISCLAIMER.PD.
- `crt/cinitexe.c` and `misc/mingw_matherr.c` have no leading attribution
  blocks. Their complete files are still checked against the inventory.

These are source observations. They do not settle retention, exception
applicability or authorization to publish the Windows executables.

### Legacy compiler-rt references

Two nonzero compiler_rt inputs from the Zig 0.15.2 wheel reference the
LLVM release_80 branch. `emutls.zig` identifies its source as MIT and links
to `lib/builtins/emutls.c`. The port in `powiXf2.zig` cites
`lib/builtins/powisf2.c`. Both upstream files point to the dual-license
[compiler-rt terms](https://github.com/llvm-mirror/compiler-rt/blob/df52202e77b13320eb05f29519a0b4eed1d31349/LICENSE.TXT).
The runtime supplement preserves those 4,289 bytes. The MIT copyright
years there are 2009–2015, while the libc++ legacy MIT text has 2009–2014.
This source inventory does not establish that either port survives linking.

### Implementation symbol locations

The [PR audit](https://github.com/toiroakr/chisel/actions/runs/51625762114)
and [main audit](https://github.com/toiroakr/chisel/actions/runs/51636054363)
produced matching records for each unpublished candidate. The audit checks
the preferred address of each symbol against the exact PE image base, its
one-based section index and its offset within that section. It records
addresses beyond the section's raw data but within its virtual size as
zero-filled memory.

| Target | Members with rows / selected objects | Rows | Distinct RVAs | File-backed | Zero-filled |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 106 / 107 | 3,700 | 3,458 | 3,527 | 173 |
| ARM64 | 103 / 104 | 3,678 | 3,440 | 3,505 | 173 |

The totals cover libc++, libc++abi, MinGW, unwind and compiler_rt. The
source mapping counts above exclude compiler_rt, which has a separate
candidate source inventory. Neither target has a symbol row for
`libmingw32:pseudo-reloc-list.obj`. Keep its source in the audit.
A missing symbol cannot establish that a member was discarded.

To reproduce `archiveMap.sha256` from `link.map`, keep each selected
implementation row, including aliases, and exclude DLL imports and direct
objects. Record `[archive:member, symbol, section number, section name, section offset, RVA, file offset]`
with the literal map label, integer offsets and JSON `null` for a
zero-filled location. Hash the UTF-8 bytes of Python
`json.dumps(sorted(rows), separators=(",", ":"))` with SHA-256.
The candidate SPDX references this observation by digest. Locations
alone do not establish symbol extents, retained inline code, complete
attribution or publication clearance.

## Which object supplies the Windows entry point?

The linker takes `crt2.obj` directly, so it has no archive selection record.
The audit matches its SHA-256 and all 38 symbol rows on each architecture
against [the earlier main replay](https://github.com/toiroakr/chisel/actions/runs/51636054363).
It requires the map's single entry point to identify `mainCRTStartup` in
that object. The symbol must resolve to the PE header's `AddressOfEntryPoint`
in an executable, file-backed part of `.text`.

| Target | Entry RVA | File offset |
| --- | ---: | ---: |
| x64 | `0x15b0ea0` | `0x15b02a0` |
| ARM64 | `0x143385c` | `0x1432c5c` |

Both targets have 11 file-backed code rows, 20 file-backed read-only data
rows and 7 zero-filled data rows. To reproduce `directCrt.sha256`, use the
row format above with `crt2.obj` in the first field and only that object's
rows. The candidate SPDX includes these observations separately from the
archive totals. This identifies the startup location. Source-level boundaries
and header attribution still require separate review.

### Runtime byte ranges with unwind metadata

The [main replay](https://github.com/toiroakr/chisel/actions/runs/51670448794)
provides the linker maps for the pinned candidate executables. For the
selected implementation archive members and direct CRT, group code labels
by their starting RVA. Only count an interval when its PE exception record
starts at exactly that address. Aliases share one interval.

| Target | Exception records in PE | Distinct runtime text addresses | Exact starts | Bytes in matching intervals |
| --- | ---: | ---: | ---: | ---: |
| x64 | 61,029 | 2,035 | 2,029 | 508,124 |
| ARM64 | 49,437 | 2,026 | 1,313 | 468,540 |

The [x64 records](https://learn.microsoft.com/en-us/cpp/build/exception-handling-x64)
give the exclusive end directly. For these [ARM64 images](https://learn.microsoft.com/en-us/cpp/build/arm64-exception-handling),
the length in instructions comes from a packed record (flag 1) or the
version 0 extended header (flag 0). The audit rejects other formats,
overlaps and ranges outside file-backed executable text.

Each exact replay saves `runtime-ranges.json` in ascending RVA order.
Rows contain start RVA, exclusive end RVA, file offset, SHA-256 of those
bytes and sorted pairs of object label and symbol. Serialize this array
as ASCII JSON with compact separators and no trailing newline to reproduce
`runtimeRanges.sha256` in the candidate SPDX observation.

Some leaf functions have no unwind information. A record can cover only
part of a function. These totals do not measure all linked code or identify
the origin of inline expressions. Unmatched symbols stay in the audit,
and the publication gate remains in place.

## Header comment inventory and generated-source review

The successful follow-up audit [51425583504](https://github.com/toiroakr/chisel/actions/runs/51425583504)
observed 177 matched comment blocks on x64 and 45 on ARM64. Their exact
canonical records, including path assignments, are now pinned; unmatched
paths are also pinned. In each architecture there were six headers without
a keyword-matched block. Independently retrieving all six at the pinned
Zig source commit confirms their exact full-file hashes and sizes.
A missing comment is not evidence of an absence of copyright or obligations.

One of the six, `libc/include/any-windows-any/msxml.h`, is a WIDL-generated
header (436210 bytes, SHA-256
`de47b809f1239080b4d57ed9a1686d77f4cb91e0e6d5025c51f90ce363e4d0eb`).
The three corresponding source IDLs (`msxml.idl`, `xmldom.idl`, `xmldso.idl`)
from the [MinGW-w64 v12.0.0 source commit](https://github.com/mingw-w64/mingw-w64/tree/819a6ec2ea87c19814b287e21d65e0dc7f05abba/mingw-w64-headers/include)
have copyright and LGPL-2.1-or-later statements. The independently obtained
v11.0.0 and v13.0.0 IDL bytes also match those three files. Their combined
35 distinct GUIDs exactly match the generated header.

### Comparing the MinGW headers with the imported revision

For each architecture, take `headers.json` from the exact link audit and
select the 192 keys under `libc/include/any-windows-any/`. Remove that
prefix and compare each size and SHA-256 with the corresponding file at
[MinGW-w64 38c8142f](https://github.com/mingw-w64/mingw-w64/tree/38c8142f660b6ba11e7c408f2de1e9f8bfaf839e).
Both architectures give the same results.

| Location in that revision | Byte-identical files |
| --- | ---: |
| `mingw-w64-headers/include/` | 141 |
| `mingw-w64-headers/crt/` | 46 |
| `mingw-w64-libraries/winpthreads/include/` | 3 |

For the last row use `pthread_compat.h`, `pthread_signal.h` and
`pthread_time.h` from winpthreads. The remaining two headers match
templates in `mingw-w64-headers/crt/` after these substitutions:

- In `_mingw.h.in`, replace `@DEFAULT_MSVCRT_VERSION@` with `0xE00` and
  `@DEFAULT_WIN32_WINNT@` with `0xa00`.
- In `sdks/_mingw_ddk.h.in`, replace `#if MINGW_HAS_DDK` with `#if 1`.

This accounts for all six headers without matched comments, including
`_mingw_stat64.h`, which differs from the April revision below. All 18
files in the pinned wheel's `lib/libc/mingw/winpthreads/` also match
`mingw-w64-libraries/winpthreads/src/` by basename. The
[supplement](../licenses/zig-mingw-pthread.txt) preserves the full
[winpthreads COPYING](https://github.com/mingw-w64/mingw-w64/blob/38c8142f660b6ba11e7c408f2de1e9f8bfaf839e/mingw-w64-libraries/winpthreads/COPYING)
alongside the individual file notices, including the separate 2011
copyright line and the original Lockless disclaimer. Matching source
bytes does not establish which expressions reached the executable.

### Reproducing the MSXML header

The [Zig import](https://github.com/ziglang/zig/commit/0979e56bd284adf161e1765200785a376fd7bb53)
identifies [MinGW-w64 38c8142f](https://github.com/mingw-w64/mingw-w64/tree/38c8142f660b6ba11e7c408f2de1e9f8bfaf839e).
At that revision the last change to `msxml.h` was
[the April 2025 regeneration](https://github.com/mingw-w64/mingw-w64/commit/cd0300c4993c18c0eeaac17aeed7da1b870e51bf).
All four copies match byte for byte, including the one in
[Zig 0.15.2](https://github.com/ziglang/zig/blob/e4cbd752c8c05f131051f8c873cff7823177d7d3/lib/libc/include/any-windows-any/msxml.h).

An offline run on macOS ARM64 reproduced those 436,210 bytes. To repeat the
experiment, use the April commit for both WIDL and the input tree.

1. Build `mingw-w64-tools/widl` out of tree with
   `configure --target=x86_64-w64-mingw32` and `make`. Check that
   `widl -V` reports version 10.4.
2. Configure `mingw-w64-headers` separately with
   `--host=x86_64-w64-mingw32 --with-default-msvcrt=ucrt`.
   From its build directory take `crt/_mingw.h`. The substitutions for
   `DEFAULT_MSVCRT_VERSION` and `DEFAULT_WIN32_WINNT` are `0xE00` and `0xa00`.
3. In an empty directory place that file and the other 20 files listed
   in the [input manifest](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/docs/audit/windows-z3-widl-inputs.sha256), keeping
   paths relative to `mingw-w64-headers`. Take those 20 files from source.
   Keep the existing generated header outside this directory.
4. Set `CHISEL` to the repository root and `WIDL` to the built executable.
   Run the following commands from the directory containing the 21 inputs.

```sh
shasum -a 256 -c "$CHISEL/docs/audit/windows-z3-widl-inputs.sha256"
"$WIDL" --nostdinc -DBOOL=WINBOOL -Iinclude -Icrt -h -o msxml.h include/msxml.idl
shasum -a 256 msxml.h
```

The 20 source inputs also match the May snapshot. Its `_mingw.h.in` differs
under `#ifndef __WIDL__`. Applying the same substitutions to that template
and repeating the run produced the same header.

Removing any one input failed generation. Replacing one file at a time
with an empty file failed in 11 cases, changed the output for the three
MSXML IDLs and left it unchanged for seven inputs, including
`include/msxml2did.h`. That file credits Vijay Kiran Kamuju and Alistair
Leslie-Hughes. The [notice supplement](../licenses/zig-0.15.2-z3-header-notices.txt)
preserves all four LGPL input comments, the LGPL 2.1 text and the shared
disclaimers. The experiment establishes a reproducible source path. It
cannot determine which expressions survived compilation into Z3 or which
terms apply to the executable.

The old exact candidate ZIP and both real maps were checked: none of the
35 complete GUID byte patterns (little/big endian) or ASCII GUID strings,
nor the 898 static-inline wrapper-name substrings in the maps, was found.
The read-only audit now checks those fixed observations against the actual
pinned header and candidate and retains diagnostic JSON before rejecting
a change. These limited searches do not establish that arbitrary optimized
or inlined expressions are absent. Review the generated IDL attribution
and the previously identified stdarg exception before any publication.
See [#543](https://github.com/toiroakr/chisel/issues/543#issuecomment-8008768533)
for source hashes, counts, candidate and map evidence. No release asset or
manifest is changed and the publication blocker remains in force.

### Comparing the generated headers with the WIDL source notices

In [the exact Z3 builds](https://github.com/toiroakr/chisel/actions/runs/51913568530),
each architecture recorded 2,608 references to 108 WIDL-generated headers
in `zig-cache-manifests.tar.gz`. Select rows with library prefix index 1
and a path ending in `.h` whose Zig 0.15.2 file contains
`Autogenerated by WIDL` in the first 130 bytes. Multiple cache entries
can describe the same header.

The 108 files match [MinGW-w64 at 38c8142f](https://github.com/mingw-w64/mingw-w64/tree/38c8142f660b6ba11e7c408f2de1e9f8bfaf839e/mingw-w64-headers/include).
Following the [Manyan comparison procedure](manyan-windows-link-audit.md#widl-source-notices-in-the-windows-manyan-cache)
with this snapshot gives 129 source paths. All their opening notices
match the Manyan set at the same paths. The additional Manyan source is
`include/activscp.idl`. The snapshots differ in source content, including
the decoder interface discussed below.

The digest of the library path to SHA-256 mapping is
`497064dcafd3ae38913448d2072366d0a1e5e34e9aca929af9dd6d9ce842bca0`.
The source path mapping gives
`ffd319e5b183c13307d1fd3458fa837f191043d1fbe4c75e96d3715910e08321`.
Neither cache membership nor a matching attribution identifies retained code.

#### Reproducing the full header set

Build WIDL 10.4 as in the MSXML procedure. Use the 129 source paths
above from 38c8142f, plus `include/winapifamily.h`, `crt/_mingw_mac.h`,
`crt/_mingw_secapi.h`, `crt/vadefs.h` and the configured `crt/_mingw.h`
from that same snapshot. The 134-file input mapping has digest
`ff0d0191653aaa5e6bd43ef99de24f5e37e2c23ef67fd8b76246adbb9ed450a8`.
Run the MSXML command with the output basename and IDL from each
header's first line. Keep all reference headers outside the search path.
All 108 outputs matched the Zig files, totaling 17,425,005 bytes.
Omitting `winapifamily.h` prevented 14 outputs. The five extra opening
notices appear in the [Z3 supplement](../licenses/zig-0.15.2-z3-header-notices.txt).

#### Checking individual runtime inputs

The exact link audit checks the generated header mapping above against
the installed toolchain and the cache. To reproduce the second digest,
start with the distinct sources in `mappedArchiveSources` and add
`libc/mingw/crt/crtexe.c` for the direct startup object. Require a
single-source record for each path (107 x64, 104 ARM64). Aggregate
records can associate one file's dependencies with unrelated sources.
For example, the aggregate for libc++ begins with `algorithm.cpp`,
but that file's own record has no WIDL headers.

Map each source to its sorted list of generated header paths from
library prefix 1. Require repeated records to agree, then omit empty
lists. The same 15 paths use the same 12 headers on both architectures.
The sorted compact JSON digest is
`ea13902f3d4bc46d65e34254680698931f2405f010c967941a9efbd758e32eec`.
The [#755 audit](https://github.com/toiroakr/chisel/actions/runs/51924652248)
provides both exact cache archives.

The original-candidate audit repeats a local control in a separate
copy of the pinned Zig library. It defines `WIN32_LEAN_AND_MEAN` in
just those 15 sources. `Unwind-seh.cpp` also needs `ntdef.h` after
`ntstatus.h` for `NTSTATUS`. The control restores source line numbers,
builds a static iostream probe with empty caches, and records the cache
manifests in `runtime-control-manifests.tar.gz`. The probe is never run.

`runtime-header-control.json` lists the original and modified source
hashes and all added and removed dependency paths for each changed
source. The audit pins the complete mapping of single-source library
dependencies, including sizes and repetitions. All 12 generated headers
must disappear from those records. Other headers disappear too, so
this experiment cannot isolate the effect of any one header.

The original Z3 link selected 107 archive member names on x64 and
104 on ARM64. Both `libmingw32:misc.obj` entries match the same name,
so `runtime-archive-objects.json` contains 108 and 105 payloads,
respectively. The audit uses this list to compare lengths and SHA-256
hashes against the probe's rebuilt archives. All payloads matched
locally. Both cached copies of `crt2.obj` per target also matched the
original startup object. The control does not verify which members
the probe's own linker selects, cover the 904 direct Z3 C++ objects
or determine redistribution obligations.

#### Dependencies outside the direct Z3 build

The same single-source records also identify inputs outside the WIDL
set. For each source, sort all prefix 1 dependency paths except the
source itself. Keep empty lists and repeated paths. The verifier checks
a separate SHA-256 for each architecture over this compact, key-sorted
JSON mapping. Repeated records must agree on paths and sizes.

The [main replay](https://github.com/toiroakr/chisel/actions/runs/51961438832)
and [PR replay](https://github.com/toiroakr/chisel/actions/runs/51957469005)
had 1,411 distinct dependencies on x64 and 1,279 on ARM64. Removing the
paths already covered by the direct Z3 `headers.json` leaves the same
227 files on both targets (2,157,626 bytes). The top-level directories
are `libcxx` (168), `libc` (26), `libunwind` (19), `libcxxabi` (13)
and `include` (1).

The link audit writes `runtime-only-inputs.json` with these library-relative
paths and their [size in bytes, SHA-256] pairs from the pinned Zig wheel.
The SHA-256 of its compact, key-sorted JSON is
`f206e7a3fc45193f131d39983e33126aeb59df672fda7ab005d626379450c3f2`.
The records establish observed dependencies. Per-file attribution,
retention in the PE and redistribution obligations require separate review.

#### Checking the runtime header notices

Both [audits after #788](https://github.com/toiroakr/chisel/actions/runs/51989381958)
contain the same 227 runtime-only inputs. The following inventory counts
each file once.

| Files | Comparison |
| ---: | --- |
| 200 | LLVM exception SPDX identifier, including the Ryu headers and the DWARF constants header with additional credits |
| 21 | MinGW header blocks in [the runtime supplement](../licenses/zig-windows-runtime.txt) |
| 2 | Lucent notices for `gdtoa.h` and `gdtoaimp.h` already grouped with the corresponding sources |
| 4 | No matching attribution block in `gd_arith.h`, `gd_qnan.h`, `libc/mingw/include/config.h` or `libcxx/src/iostream_init.h` |

For the 21 MinGW headers, compare each `RUNTIME_HEADERS` path in
[the verifier](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/scripts/verify-z3-windows-notices.py) without its leading
`lib/` to the size and digest in each architecture's
`runtime-only-inputs.json`. Read the first block comment from the pinned
file, even when an include guard precedes it. Strip spaces and tabs at
line ends and group identical blocks in sorted path order. Eighteen files
share one public domain notice. The other groups preserve the longer
`getopt.h` disclaimer, the status value reference in `ntstatus.h` and the
`pthread_unistd.h` copyright, grant and disclaimer.

This inventory describes the observed build inputs. It cannot determine
which declarations contributed to linked code or settle the applicability
of exceptions. Windows Z3 publication remains blocked.

#### Rebuilding the direct Z3 inputs without generated headers

The [main audit after #755](https://github.com/toiroakr/chisel/actions/runs/51927924554)
has 904 direct C++ objects on each architecture. Three of them depend
on the same 12 WIDL headers as the runtime sources. Their translation
units are `src/util/debug.cpp`, `src/util/memory_manager.cpp` and
`src/muz/base/dl_util.cpp`. The other 901 Ninja targets have no
WIDL header in their recorded dependencies.

The exact audit compares the complete Ninja target set with the direct
link inputs, excluding the separately verified startup object. It checks
each target's sorted dependencies against the same graph digests as
the combined experiment. The path lists matched across the two builds
even though the combined build changed header contents.

After collecting the original evidence, the audit recompiles the three
sources separately with `-DWIN32_LEAN_AND_MEAN=1` and fresh Zig caches.
It requires each object to match its corresponding linked SHA-256 and
checks the compiler dependency file against the original Ninja list.
Each compilation removes the same 64 Zig library paths, including all
12 generated headers, and adds none. The sorted list of removed paths
relative to the Zig library root has compact JSON SHA-256
`70272eec5804f39892fb1bc8a72cbda507a8cea52e5130f6dd5f95b860fdd13d`.

A successful exact audit includes `direct-header-control.json` with
the graph digest, object hashes and removed paths. This comparison
covers those object bytes for the pinned builds. It leaves the
production compiler flags and redistribution review unchanged.

### Tracing the Windows Imaging Component decoder identifier

The MinGW archive build also compiles `libsrc/windowscodecs.c`. Its
`wincodec.h` includes a declaration of `IWICWineDecoder`. The header
was generated from [wincodec.idl](https://github.com/mingw-w64/mingw-w64/blob/cd0300c4993c18c0eeaac17aeed7da1b870e51bf/mingw-w64-headers/include/wincodec.idl).
That IDL credits Vincent Povirk for CodeWeavers. The imported
`dxgiformat.idl` credits Józef Kucia for CodeWeavers. The
[header supplement](../licenses/zig-0.15.2-z3-header-notices.txt)
preserves both LGPL-2.1-or-later notices and the shared disclaimer for
the other five additional inputs.

Repeat steps 1–3 of the MSXML reproduction above. Add the [seven extra
inputs](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/docs/audit/windows-z3-wincodec-extra-inputs.sha256) from the same source
revision. Set `CHISEL` to the repository root and `WIDL` to the built
executable. Run these commands from the directory containing the 28 inputs.

```sh
shasum -a 256 -c "$CHISEL/docs/audit/windows-z3-widl-inputs.sha256"
shasum -a 256 -c "$CHISEL/docs/audit/windows-z3-wincodec-extra-inputs.sha256"
"$WIDL" --nostdinc -DBOOL=WINBOOL -Iinclude -Icrt -h -o wincodec.h include/wincodec.idl
shasum -a 256 wincodec.h
```

The result matched all 275,385 bytes of Zig 0.15.2's header (SHA-256
`e4a0624291bb43389840840cfbdcc686227e626f7422b4252b67f58186d7fa36`).
Deleting any one of the 28 files prevented regeneration.

For a control, remove the `IWICWineDecoder` declaration including its
attribute list in a scratch copy of the IDL. Regenerate the header and
compile `windowscodecs.c` with the same Zig flags as
[`verify-z3-windows-guid-exclusion.py`](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/scripts/verify-z3-windows-guid-exclusion.py)
plus `-I` pointing at the generated header directory. Compare the sets from
`coff_constants` before and after. On x64 and ARM64 the count dropped from
187 to 186. Only `IID_IWICWineDecoder` disappeared
(`0d43bdb9a828d341a1f5f36ee02840bf` in Windows byte order). Changing just
the UUID instead changed only that value. The regular 64-file scan covers
this complete value. The control traces it to an archive input and cannot
exclude inlined code, partial values or other contributions to the binary.
The Windows Z3 publication gate stays in place.

### Whole-build omission counterfactual (candidate evidence only)

The audit workflow also runs a separate matrix with a disposable, newly
hash-installed Zig 0.15.2 venv and empty private global/local compiler caches.
It checks the entire library file inventory, replaces only the reviewed
generated MSXML header with a comment-only file, and invokes the unchanged
pinned build script on a freshly extracted source tree. This covers the
complete build (not just the three direct Z3 translation units); the
ordinary exact audit matrix is unchanged and remains the control.

The variant retains raw build logs and cache manifests when available; Ninja
dependency evidence requires a generated build.ninja. Infrastructure or
verification failures may abort before classification. A completed observation
records the builder exit code and a narrowly classified result: exact pinned
executable bytes, a completed PE that passed the original structural/import
checks but differed at the original hash gate, or a failed build/verification.
It records the replacement header size and observed reviewed source paths
that co-occur with it in cache manifests. A failure is not a successful
build, and a matching hash is not legal clearance. No resulting executable
is uploaded, signed or published. The production wheel, pins, release assets
and manifest remain unchanged. The publication blocker remains in place.

The unchanged exact audit also runs on relevant pushes to main, recording the
event, ref, workflow run and actual checkout commit. Only successful evidence
from a push to refs/heads/main with the exact reviewed merged commit can serve
as canonical post-merge audit evidence. PR and manual evidence is advisory;
the omission experiment does not run on main pushes. Neither successful job
authorizes publication or removes the separate audit/owner gates.

### Completed MSXML counterfactual and separate stdarg substitution

The candidate-only runs 51448786667 and 51450206652 both reproduced each
original pinned executable byte-for-byte after replacing only the generated
MSXML header. The latter run's artifacts 17715145774 (x64) and 17714327197
(ARM64) contain the raw observation; all 173 cache manifests per architecture
record the 72-byte replacement, rather than the 436210-byte original.
See [the exact artifact and digest record](https://github.com/toiroakr/chisel/issues/543#issuecomment-8012030371).
This is evidence of unchanged output, not a determination of license obligations.

A separate disposable matrix now tests substitution of the bundled LLVM
stdarg header (2497 bytes, SHA-256 ce6e43d79dc89b50208ecf259b1ffd519f5a78cd3a2c7fcaac6386f376b89fef)
for the reviewed Windows GCC-derived stdarg header (4456 bytes,
SHA-256 a8d9a1579cba5e022684e5b01b6a210a3939a6513f3a5edb7590bd3fb5b18f4b).
The original LLVM header remains untouched. Cache observations distinguish
the Windows header path from the bundled LLVM path because both are named
stdarg.h. Exact pinned bytes, different verified PE, or incomplete build
are separate outcomes; a successful variant must actually observe the
replacement. These jobs are read-only PR/manual experiments, never main
push or publication inputs. [Run 51480830522](https://github.com/toiroakr/chisel/actions/runs/51480830522)
completed all six jobs on the synthetic PR merge
`12f655a03055c1b6e1df60cb48707c5c66a3c902` (base `335e495bed4f97c451ec8c6a9e2b9911a122634d`,
PR head `8278e58c7b72e20f561c911bce5a9d33ed5e51f1`). All six checkout logs identify
that merge commit. The two independent substitutions
each produced the original pinned executable on both architectures. These
experiments did not apply both changes in the same build.

| Target | Exact replay | LLVM stdarg substitution | MSXML omission |
| --- | --- | --- | --- |
| x64 | [110 selected members, 1,200 headers](https://github.com/toiroakr/chisel/actions/runs/51480830522/job/159092717000) | [417 Windows stdarg manifests](https://github.com/toiroakr/chisel/actions/runs/51480830522/job/159092717320) | [Exact bytes](https://github.com/toiroakr/chisel/actions/runs/51480830522/job/159092716579) |
| ARM64 | [107 selected members, 1,068 headers](https://github.com/toiroakr/chisel/actions/runs/51480830522/job/159092717135) | [417 Windows stdarg manifests](https://github.com/toiroakr/chisel/actions/runs/51480830522/job/159092716949) | [Exact bytes](https://github.com/toiroakr/chisel/actions/runs/51480830522/job/159092716972) |

These observations concern the exact executable bytes. Production build inputs,
release assets and the manifest remain unchanged. The separate notice audit,
release access checks and post-merge verification are still required.


### Combined candidate build

The combined PR and manual audit runs a fresh build for each architecture with
both substitutions in the same disposable toolchain. The two single-header
controls remain independent. The combined job requires the complete library
inventory to differ only at the two reviewed paths, both replacements to
appear at the expected paths and sizes in the fresh cache, and both output
copies to match the original executable pin. Any other result fails the job.

Each `z3-combined-<arch>-attempt-<n>` artifact records the checkout and observed
binary digest in `observation.json`. For a successful run, compare the two entries
under `headers` with the original source pins and retained cache manifests.
This experiment produces no release assets. It cannot establish which code
survived in the original build or settle the applicable license terms.

### Reviewable header-comment evidence

The checked-in [observed header comments](https://github.com/toiroakr/chisel/blob/677bc4b3a0d073692e3a4de09733c4630afa42e2/docs/audit/windows-z3-observed-header-comments.json)
preserve the complete keyword-matched comments and exact paths for both
architectures (177 x64, 45 ARM64 blocks), independently downloaded from
read-only audit run 51459527855. Both lists must match the previously pinned
historical per-architecture fingerprints, and each strict build compares its
observed list with the reviewed view. This is an audit index, not a substitute
for individual retained-code/license analysis or the distribution notices.
The exact full-header hashes, unmatched path list, and all other strict
candidate pins remain mandatory. No experimental artifact is distributable.

### Header review by observed text

These counts partition the pinned comment blocks. A single block can name
multiple files and one file can contain several blocks. The six unmatched
headers per architecture are covered by the [source comparison](#comparing-the-mingw-headers-with-the-imported-revision).

| Text in the header index | x64 | ARM64 | Corresponding evidence |
| --- | ---: | ---: | --- |
| Apache-2.0 WITH LLVM-exception | 158 | 30 | [LLVM terms](../licenses/zig-libcxx.txt) and the additional [NTESS attribution](../licenses/zig-windows-runtime.txt) in `atomic_ref.h` |
| MinGW pthread permission grants | 2 | 2 | [Copyright lines and grant](../licenses/zig-mingw-pthread.txt) |
| Clang intrinsics permission grants | 4 | 0 | Same grant text, no copyright line in these four observed blocks |
| ReactOS, Wine, Danny Smith and Lockless | 5 | 5 | [Verbatim supplement](../licenses/zig-0.15.2-z3-header-notices.txt) |
| Other MinGW disclaimer references | 4 | 4 | [DISCLAIMER and DISCLAIMER.PD](../licenses/zig-0.15.2-z3-header-notices.txt) |
| GCC-derived `stdarg.h` | 2 | 2 | [Terms and exception](../licenses/zig-mingw-stdarg.txt), applicability pending |
| Unicode tables | 1 | 1 | [Unicode terms](../licenses/zig-libcxx-unicode.txt) |
| One-sided binary search | 1 | 1 | Algorithm discussion in `__algorithm/lower_bound.h` |

The four x64-only grants occur in `avx512vlvp2intersectintrin.h`,
`avx512vp2intersectintrin.h`, `avxvnniintrin.h` and `keylockerintrin.h`.
The regression test compares all six grants and disclaimers with the text
already present in the candidate, allowing comment decoration and whitespace.
The comparison establishes text coverage only. It gives no basis for
attributing the intrinsics to the pthread authors.

### Compare the combined build with the unmodified toolchain

The read-only combined job first verifies the source and notice pins in its
clean wheel. Before restoring the wheel, it checks the two changed files
against the [historical combined run](https://github.com/toiroakr/chisel/actions/runs/51533251319).
It requires 173 cache records for the 72-byte MSXML replacement and 417
for the 2,497-byte LLVM replacement at the Windows stdarg path. Each
replacement must appear exactly once per matching manifest. The raw
cache archive must pair both stdarg paths in each of those 417 manifests
and match the reviewed sizes, prefix IDs and Zig cache fingerprints.
The archive contains one empty entry and 1,209 nonempty manifests for x64
or 1,109 for ARM64. The digest covers all compilation records, including
the compiler runtime. It preserves the first input, the sorted
remaining dependencies and the multiplicity of each compilation record.
Only inode numbers and timestamps are excluded from these records. The
remaining 18,098 library files must stay identical. The two single-header
controls retain their separate observations.

The job checks each of the 904 Ninja targets against the
[combined build](https://github.com/toiroakr/chisel/actions/runs/51607046865).
It normalizes only the Zig, pinned Z3 source and generated build roots,
rejects external paths and hashes each target's sorted dependency list.
This binds the input paths independently of build order and timestamps.

For the Zig header inventory the job changes only the two
digest and size pairs in a copy of the observed inventory back to their
original values. The result must match the original per-architecture
fingerprint. The expected comment index drops the two original Windows
stdarg comments and adds the Windows path to the existing LLVM stdarg
comment. This gives 175 expected blocks on x64 and 43 on ARM64. Any other
change, including a change in transitive headers, requires investigation.

For each architecture, check the successful job and the exact checkout in
`observation.json`. The artifact includes `combined-headers.json`,
`combined-comments.json` and an unsigned, schema-checked `combined.spdx.json`
in the `z3-combined-audit` namespace. In the Zig package's JSON comment,
`originalWheelSourceSha256` describes the unmodified wheel and
`combinedHeaderAudit` records the two substitutions, canonical header and
comment fingerprints, and digests of the raw Ninja dependencies, compressed
cache manifests and observation.

While both substitutions are still installed, the combined job relinks
the candidate through the verbose driver and replays the linker with two
maps and a trace. Both results must match the pinned executable. The selected
archive members and triggers, direct CRT object and entry point, mapped
symbols and unwind ranges must match the original audit pins.
`combinedHeaderAudit.linkReplaySha256` binds thirteen additional files.
They are `driver.log`, `link.trace`, `link.map`, `link.lldmap`,
`observed-link.json`, `runtime-archive-objects.json`,
`runtime-archive-inventory.json`, `runtime-ranges.json`, `runtime-input-sections.json`,
`runtime-data-sections.json`, `charconv-tables.json`, `runtime-coff-code.json`
and `runtime-coff-data.json`.
The first build's cache and Ninja observations are
captured before the two relinks. The separate static runtime package still
describes the original replay. Agreement between replays does not establish
which inline code or header terms apply.
Failed jobs retain diagnostics that may be incomplete or unvalidated.

This audit leaves the publication workflow, required native tests,
production build inputs and all fourteen candidate notices unchanged.
It grants no release authorization. Adoption of the changed inputs would
require independent clean candidate builds, review of the new evidence,
native execution, and the existing signed and immutable release checks.

## Standard library inputs to the Windows candidate

The [exact rebuilds](https://github.com/toiroakr/chisel/actions/runs/51713042478)
recorded the same 535 distinct `std/` paths on x64 and ARM64. Of these,
512 files (14,303,598 bytes) match the corresponding sources at the
[Zig revision](https://github.com/ziglang/zig/tree/e4cbd752c8c05f131051f8c873cff7823177d7d3/lib/std).
The remaining 23 test files are empty in the pinned wheel. Their upstream
bodies are outside this comparison.

For each path the link audit checks that every observed length matches the
wheel file. It fingerprints the path-to-`[length, sha256]` mapping with the
same canonical JSON encoding as the archive map. A change requires reviewing
the added or changed sources and their credits. A cache entry alone cannot
establish whether code survives linking.

The comments in `math/log10.zig` and `math/powi.zig` refer to two Rust
revisions. Both [log10](https://github.com/rust-lang/rust/blob/f63ccaf25f74151a5d8ce057904cd944074b01d2/LICENSE-MIT)
and [powi](https://github.com/rust-lang/rust/blob/360432f1e8794de58cd94f34c9c17ad65871e5b5/LICENSE-MIT)
reference the same 1,023 license bytes. The runtime supplement lists both
paths above that text and retains the Rust Project Contributors credit.
