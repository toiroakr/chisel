# Windows Manyan selected archive evidence

> This is a record about the executables in the `manyan-v0.33.2-zig.2` release,
> which earlier versions of Chisel download. Chisel now takes the author's
> official build on Windows and no longer builds its own. The scripts and
> pins named here are at [the last commit that held them](https://github.com/toiroakr/chisel/blob/c7b514462c0414d47abfc3452768d9f121af8f4b/scripts/build-manyan-windows.py);
> check that commit out to run a command below.

The existing Windows Manyan tag is immutable. Do not mutate or replace any of
its assets. This opt-in **audit-only** command records stronger evidence for
issue #543; it does not change the manifest, build flags, normal release
workflow, or authorize distribution of a new tag.

On a Linux x64 host, install the hash-pinned Zig requirements into a clean venv
and run the existing builder with a fresh evidence directory:

```sh
python -m venv /tmp/manyan-audit-venv
/tmp/manyan-audit-venv/bin/python -m pip install --require-hashes -r scripts/zig-requirements.txt
ZIG_GLOBAL_CACHE_DIR=/tmp/manyan-audit-cache ZIG_LOCAL_CACHE_DIR=/tmp/manyan-audit-local \
  /tmp/manyan-audit-venv/bin/python scripts/build-manyan-windows.py \
  --out-dir /tmp/manyan-audit-candidates --audit-dir /tmp/manyan-audit-evidence
```

The compiler uses its usual exact pinned individually hash-pinned source files and patch. The
audit captures the actual linker arguments from the verbose driver, then
replays that command in the same build directory with a new filename, a map
and the linker's verbose member-selection output. For each architecture the original and replayed EXEs must match each other
byte-for-byte and match the manifest. The parser requires the exact
observed static archive-member set and resolving symbols, checks the source
pins for selected MinGW units, and reproduces the supplemental notice file.
Unknown/duplicate members, changed source/notice bytes and missing evidence
are failures. The normal non-audit build path is unchanged.

For both architectures the actual verbose relink and original build matched
the published SHA-256s (x64 `6886ad7067e68249eb80eafc53c2e907fa679c1ab80105264f68c26ed3a170ee`;
ARM64 `1352fc909db8f6ea8b033b6abd3c06dd73136200603d6d4d0e1b0c49cd5ad5e1`).
The selected inventory contains 59/56 MinGW archive members on x64/ARM64 plus
one zigc and one compiler_rt member each. The ambiguous `misc.obj` is resolved
by its trigger `__Balloc_D2A` and gdtoa map symbols, rather than merely
assuming its basename identifies the source. No GUID/UUID/Wine/winpthread
archive member was selected in the observed traces. Import libraries and the
direct objects (including crt2) are not treated as selected static archive
members.

### Initialized data in the executable

The relink also writes `link.lldmap`. For each nonempty `.rdata`, `.data`,
`.CRT` and `.tls` input (including dollar-suffixed subsections), the build
checks the object path against direct inputs or selected archive members.
It distinguishes the selected gdtoa `misc.obj` by its object digest.
The signing check reads the map again for each replica and hashes the
file-backed bytes from the exact PE. The SPDX comment binds both raw
map hashes and the reviewed `initializedData` summary.

| Target | Objects | Contributions | .rdata bytes | .data bytes | .CRT bytes | .tls bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| x64 | 30 | 118 | 192551 | 1206 | 80 | 16 |
| ARM64 | 26 | 102 | 170669 | 1148 | 80 | 16 |

To reproduce the summary digest, encode rows in map order as compact JSON
arrays of object basename, input section name, RVA, length, file offset and
lowercase SHA-256 of those bytes. Hash the outer array with SHA-256.
Build paths vary between replicas and are excluded from this digest.
The rows include application objects and may contain padding or constants
from headers. They exclude zero-fill, unwind metadata and linker-generated
content without a matching input. They cannot establish source-level
attribution or determine redistribution obligations.

### Comparing initialized data with the selected archive members

For each archived input above, the relink compares the executable with
the matching COFF section in the selected object. The direct inputs are checked separately below. The following counts come from
[both replicas](https://github.com/toiroakr/chisel/actions/runs/52021348349).

| Target | Sections | Linked bytes | Four-byte fields | Eight-byte fields | Bytes compared |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 97 | 22,083 | 470 | 21 | 20,034 |
| ARM64 | 81 | 11,719 | 6 | 20 | 11,534 |

Match on name, length and bytes outside relocation fields. Byte 38
of the 40-byte `.rdata$_tls_used` directory in `tlssup.obj` must change
from zero to `0x40`. Exclude it from the comparison total. Check the
four pointer relocations in the directory at offsets 0, 8, 16 and 24.

Resolve contributions with a single candidate first and remove that
section from the other candidates for the same object. For example, two
32-byte `.rdata` sections of `strtodnrp.obj` contribute on x64. The
second contribution fits only section 11, which contains eight relocation
fields. This leaves section 4 for the first contribution. Reject missing
matches, reuse and any unresolved ambiguity. An unsupported relocation
in any candidate also stops the comparison. Discarding that candidate
could make another section appear to be a unique match.

`manyan_zig_text.ARCHIVE_DATA` pins the ordered records, including the
input and output hashes, section index, RVA, relocation positions and
types, and byte count compared. The hashes also cover bytes in relocation
fields. Hash the complete MinGW objects. For `compiler_rt_zcu.obj` and
`zigc_zcu.obj`, independent builds differed in the COFF symbol and string
tables. Pin their bytes up to the start of the symbol table, including
the section headers, contents and relocation entries. These pins do not
cover symbol names or the trailing string table. This comparison does not reconstruct pointer targets
or establish which source supplied a constant.

### Comparing the three direct linker inputs

The audit reads the objects named in the link command and matches their
single `.text` section and each mapped initialized section with the PE.
It pins the COFF section indices, names, addresses, sizes, relocation
offsets and types, and hashes of the original and linked bytes. Each
section must match uniquely and may be used only once.

The counts below come from comparing local Zig 0.17.1 objects against the
published executables using [both hosted maps](https://github.com/toiroakr/chisel/actions/runs/52031833569).
Each pair shows bytes compared out of bytes mapped.

| Target | Object | Code | Initialized data |
| --- | --- | ---: | ---: |
| x64 | `manyan.obj` | 1,119,868 / 1,292,944 | 119,836 / 152,416 |
| x64 | `manyan-std.obj` | 31,800 / 37,876 | 16,750 / 19,210 |
| x64 | `crt2.obj` | 796 / 1,092 | 0 / 144 |
| ARM64 | `manyan.obj` | 954,352 / 1,198,112 | 124,536 / 141,544 |
| ARM64 | `manyan-std.obj` | 28,760 / 36,048 | 16,490 / 18,506 |
| ARM64 | `crt2.obj` | 716 / 1,160 | 0 / 144 |

The table counts whole code bytes outside relocation fields. The x64
comparison skips the four-byte displacement in each code relocation.
On ARM64 it checks the opcode and register bits of all 62,873 instructions
with a code relocation, covering 831,994 additional bits across the three
objects. Only the immediate bits for the branch, page base or page offset
are excluded. The relocation types follow the
[PE/COFF specification](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format#arm64-processors).

The data comparison skips four or eight bytes per relocation. All 18
mapped `crt2.obj` data fields are eight-byte
pointers. Their input and output hashes are pinned, but no unrelocated
bytes remain to compare. The separate check below covers these 144 bytes
per target.

### Resolving startup pointers

For each `.rdata$.refptr.*` section of the pinned MinGW startup object,
the audit requires a zero addend and a single 64-bit address relocation
at offset zero (type 1 on x64, 14 on ARM64). It reads the referenced
external symbol from the COFF symbol table and checks its name against
the section suffix. The linker map must assign the pointer slot to
`crt2.obj` at the exact address in the section map.

One slot holds the PE image base. Its symbol must be linker-defined at
section zero. The other 17 slots refer to definitions in ten MinGW
archive members. The audit checks the member for each symbol and
reconstructs the preferred address from the PE image base, section RVA
and symbol offset. It compares each address with the eight bytes stored
in the executable. A destination can be in zero-filled storage even
though the pointer itself must be file-backed.

The [Check maps](https://github.com/toiroakr/chisel/actions/runs/52033659710)
and [Release maps](https://github.com/toiroakr/chisel/actions/runs/52033659684)
agree for both replicas on both architectures. These checks cover the
on-disk startup pointers only. They do not identify all inlined code,
establish header attribution or resolve other relocation targets.

### Resolving startup code relocations

For the pinned `crt2.obj` text section, the audit also checks all 74 x64
and 111 ARM64 code relocations. It resolves each COFF symbol through the
linker map and checks the corresponding PE address. Locally defined
symbols must come from `crt2.obj`. A symbol defined in the audited text
section must also match its original offset from the section start.

The check compares x64's signed RIP-relative displacements and ARM64's
branch displacements, signed page deltas, and scaled load or store offsets
against the mapped addresses. The prior code comparison covers the ARM64
opcode and register bits. The audit pins each relocation's input offset,
type, symbol, defining object, destination RVA and original addend. The
two build replicas agree for both architectures. Imported calls resolve
to the linked thunk or import slot. This check does not trace code in
system DLLs or establish the source of inlined instructions.

### Matching initialized data to pinned sources

The build checks 806 initialized bytes in the following ranges against
the selected Zig 0.17.1 sources on each architecture. The source hashes and archive triggers
are pinned in `scripts/manyan-windows-link-inventory.json`.

| Source | Input | x64 RVA | ARM64 RVA | Bytes |
| --- | --- | --- | --- | ---: |
| `gdtoa/hd_init.c` | `hd_init.obj` · `.data$__hexdig_D2A` | `0x19b3b0` | `0x171380` | 256 |
| `crt/merr.c` | `merr.obj` · first eight `.rdata` inputs | `0x18ac7a` | `0x164f1a` | 274 |
| `gdtoa/misc.c` | `__pow5mult_D2A.p05` | `0x18fef4` | `0x1679a8` | 12 |
| `gdtoa/misc.c` | `__bigtens_D2A` | `0x18ff00` | `0x1679b8` | 40 |
| `gdtoa/misc.c` | `__tinytens_D2A` | `0x18ff30` | `0x1679e0` | 40 |
| `gdtoa/misc.c` | `__tens_D2A` | `0x18ff60` | `0x167a08` | 184 |

For the first row, compare the active decimal initializer with the
complete hexadecimal lookup table. For the second, compare each string
in source order, including the newline in the format string and all eight
terminating zero bytes. The following 24-byte contribution is compared
separately using the mapped addresses below.

For the four `misc.obj` rows, encode the three integers as little-endian
32-bit values and the 33 decimal powers as little-endian binary64 values.
Compare each initializer with the complete `.rdata$<label>` contribution
of the selected gdtoa object. Both [replica A](https://github.com/toiroakr/chisel/actions/runs/51810772909/artifacts/17858013854)
and [replica B](https://github.com/toiroakr/chisel/actions/runs/51810772909/artifacts/17858476484)
matched the released executables at the RVAs above in local replay.
These are the same 276 bytes covered by the object comparison below.

#### Math error offsets and decimal conversion inputs

The replay compares another 152 disjoint bytes per executable. Both
[check builds](https://github.com/toiroakr/chisel/actions/runs/51844548248)
and [release builds](https://github.com/toiroakr/chisel/actions/runs/51844548193)
matched these RVAs on the released executables.

| Member | Data | x64 RVA | ARM64 RVA | Bytes |
| --- | --- | --- | --- | ---: |
| `merr.obj` | Relative message offsets | `0x18ad8c` | `0x16502c` | 24 |
| `strtodg.obj` | NUL-terminated `nf`, `inity`, `an` | `0x18fac0` | `0x167810` | 12 |
| `strtodg.obj` | `fivesbits` | `0x18fad0` | `0x16781c` | 92 |
| `strtodg.obj` | Three decimal table pointers | `0x18fb30` | `0x167878` | 24 |

For each error number in the pinned MinGW `math.h`, find its case in
`crt/merr.c`. Subtract the table RVA from the corresponding message RVA
and encode the difference as a signed little-endian 32-bit integer.
The entries in numerical order are −274, −243, −215, −111, −146 and −183.

For `gdtoa/strtodg.c`, compare the three string arguments to `match` and
the 23 little-endian 32-bit integers in the power table. Each of the
three 64-bit references must equal the PE image base plus the mapped
RVA of its own `misc.obj` table (`bigtens`, `tens` or `tinytens`).
The comparison excludes other unlabeled inputs and does not establish
which headers contributed executable code.

The
[selected notices](../licenses/zig-0.17.1-manyan-mingw-selected.txt)
include the David M. Gay and Lucent attribution for gdtoa and the public
domain and warranty text for `merr.c`. This check concerns these specific
inputs and leaves the wider header review open.

Read the map and full link trace in the evidence directory. A selected object
can still contain discarded sections. Absence of an archive member is not
by itself evidence that no header-derived code/data was used. The
[version-specific supplemental notices](../licenses/zig-0.17.1-manyan-mingw-selected.txt)
are full relevant source comment blocks from the pinned selected MinGW units,
not a complete license inventory. Direct CRT, all applicable headers (including
the GCC-derived stdarg exception), Zig c/compiler_rt and other required notices
remain separate audit obligations. A release must preserve every applicable
notice and pass the license, reproducibility, native execution, immutable
release and provenance gates; this optional evidence generator alone does not
satisfy those conditions.


## MinGW symbols in the released executable

The native SPDX generator compares both replicas' MinGW map rows with the
published executable pinned in the manifest. For each selected object it
checks the one-based section index, the offset within its virtual size and
the preferred address (image base + section RVA + offset). Following the
[PE section format](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format#section-table-section-headers),
an offset beyond the raw data but inside the virtual section denotes
zero-filled memory. Those addresses have no corresponding file byte.

| Target | Members with a symbol / selected | Rows | Distinct RVAs | File-backed | Zero-filled |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 57 / 59 | 192 | 187 | 166 | 26 |
| ARM64 | 55 / 56 | 186 | 183 | 160 | 26 |

Both replicas in [the release build](https://github.com/toiroakr/chisel/actions/runs/51645361016)
and [a subsequent build](https://github.com/toiroakr/chisel/actions/runs/51647444356)
produced the same per-target records. No row identified `pseudo-reloc-list.obj`
on either target or `fmal.obj` on x64. Keep those members in the notice
inventory. A missing symbol does not establish that all bytes were discarded.
Symbol locations alone cannot establish function lengths, inlined header
contributions or redistribution terms.

To reproduce the `mingwMap.sha256` pin, collect one array per
`libmingw32:` row, including aliases, in the order
`[object basename, symbol, section number, section name, section offset, RVA, file offset]`.
Use integers for addresses and offsets and JSON `null` for a zero-filled
location. Hash the UTF-8 bytes of Python
`json.dumps(sorted(rows), separators=(",", ":"))` with SHA-256.

### Environment pointer in the MinGW runtime

The relink and the SPDX generator check the 16-byte `__p___initenv`
accessor and both file-backed pointers for each build. To reproduce
the comparison, read these RVAs from `link.map` and use the PE section
headers to locate the bytes. I checked both replicas from
[run 51873883375](https://github.com/toiroakr/chisel/actions/runs/51873883375)
and the [Release workflow](https://github.com/toiroakr/chisel/actions/runs/51872854582).

| Symbol | Member | x64 RVA | ARM64 RVA |
| --- | --- | --- | --- |
| `__p___initenv` | `__p___initenv.obj` | `0x1468d0` | `0x12efcc` |
| `.refptr.__imp___initenv` | `__p___initenv.obj` | `0x18ac60` | `0x164f00` |
| `__imp___initenv` | `__initenv.obj` | `0x19b368` | `0x171350` |
| `local__initenv` | `__initenv.obj` | `0x22e390` | `0x204280` |

The x64 load uses a displacement relative to the address 11 bytes after
entry. ARM64 forms the page address in X8 and uses a scaled load. Both
accessors load through the reference and return the pointer in the
import slot. Each stored address includes the PE image base. The final
eight-byte variable lies in the zero-filled tail of `.data` and has no
file bytes to hash.

The source pins identify `libc/mingw/misc/__p___initenv.c` and
`libc/mingw/misc/__initenv.c`. Both opening comments and paths appear in
the [selected MinGW notices](../licenses/zig-0.17.1-manyan-mingw-selected.txt).
The comparison covers the image before runtime initialization. It does
not attribute any environment strings or establish redistribution terms.

## Runtime ranges in the Windows binaries

Both build replicas must reproduce the same ranges as the released
executables. The audit groups selected MinGW, direct CRT, Zig c and
compiler runtime text labels by address. It uses the
[same unwind rules as the Z3 audit](z3-native-sbom.md#runtime-byte-ranges-with-unwind-metadata)
to hash only file-backed intervals whose first byte has a matching label.

| Target | Exception records | Distinct runtime text addresses | MinGW matches | Direct CRT matches | Matched bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| x64 | 1,670 | 192 | 91 | 7 | 55,557 |
| ARM64 | 1,494 | 122 | 69 | 1 | 50,400 |

These counts were reproduced from both maps in
[51645361016](https://github.com/toiroakr/chisel/actions/runs/51645361016),
[51647444356](https://github.com/toiroakr/chisel/actions/runs/51647444356),
[51649586318](https://github.com/toiroakr/chisel/actions/runs/51649586318)
and [51651180446](https://github.com/toiroakr/chisel/actions/runs/51651180446).
No Zig c or compiler runtime label matched an exception record start.
The section comparison below covers a subset of these labels. The musl source
and notice inventory still applies to the audit.

To reconstruct the `runtimeRanges` summary in a new SPDX document,
use the matching replica's `link.map` and the exact executable with
`runtime_ranges` in `scripts/manyan-native-sbom.py`. Pass the binary bytes, architecture,
architecture’s `targets` entry from the link inventory and decoded map
in that order. The second return value gives the intervals
in the order used for the digest. These observations preserve aliases and
do not settle source attribution for inlined or shared code.

## Zig runtime code without relocations

For each build, the audit opens the two static libraries named on the
actual link line. Each must contain exactly one COFF object. The audit
matches named function definitions at offset zero in a nonempty executable
`.text` section with the same symbol and object in the link map. It skips
sections with relocations. The entire section must match file-backed bytes
at the mapped address in the pinned executable.

| Target | Object | Distinct sections | Matching bytes |
| --- | --- | ---: | ---: |
| x64 | `zigc_zcu.obj` | 3 | 88 |
| x64 | `compiler_rt_zcu.obj` | 35 | 7,990 |
| ARM64 | `zigc_zcu.obj` | 3 | 152 |
| ARM64 | `compiler_rt_zcu.obj` | 8 | 2,160 |

These comparisons cover runtime labels without matching unwind records.
For example, both architectures have matches for `wcsnlen`, `strnlen` and
`isnan`. A match establishes a byte range for the input section. It does
not prove an exclusive source attribution or a complete function boundary.
The inventory retains additional source files for the observed labels,
including conversion helpers and the ARM64 `ldexp` implementation.

To reproduce the `zigText` summaries, run the audit with the pinned wheel
and capture the link map before removing the build cache. For each object,
`manyan_zig_text.compare` returns ordered rows containing the RVA, section
size, lowercase SHA-256 of the bytes and sorted matching labels. Aliases at
the same address with identical bytes share a row. Hash the compact UTF-8
JSON array with comma and colon separators. Both replicas must match the
reviewed summaries. The Zig runtime package in the SPDX document records
them under `mappedRelocationFreeText`.

## Comparing linked archive text across relocations

The relink also checks every nonempty archive text contribution in the
LLD map. This comparison includes the sections without relocations above.
Do not add the two counts.

| Target | Sections | Linked bytes | Relocation fields | Bytes compared directly |
| --- | ---: | ---: | ---: | ---: |
| x64 | 185 | 105,424 | 1,744 | 98,448 |
| ARM64 | 114 | 60,348 | 1,241 | 55,384 |

For each input, follow the full path in the current link, including
the separately pinned gdtoa object. Match the section name, size and
a function label at offset zero. Labels at the same RVA can refer to
the same section. Two different section indices are ambiguous, even
if their bytes match. This matters for several 16-byte ARM64 helpers.

Compare the spans before, between and after relocation fields. Each
observed relocation excludes four bytes, including the whole affected
instruction on ARM64. Reject unknown types and overlapping fields.
The digest in `manyan_zig_text.ARCHIVE_CODE` covers the ordered rows from
`code_rows`, including the object basename, one-based section index,
section name, RVA, size, offset and type of each relocation, and hashes
of the complete input and linked text. Reproduce it with
`pe_runtime.canonical_sha256` before removing the build cache.

These results exclude the three direct objects. They do not reconstruct
relocation targets or decide which headers supplied inline code.

## Relocation-free MinGW code

Both Windows builds read the actual `libmingw32.lib` passed to LLD. For a
selected, unambiguous archive member, the audit matches a function symbol
at offset zero in an executable `.text` or `.text$…` input section to the
same member and label in the map. The section definition must agree with
the header. Each match covers the full nonempty section without COFF
relocations. The two `misc.obj` members share a basename. A separate comparison below
uses both object digests to identify the gdtoa member.

| Target | Matched sections | Bytes | Of which gdtoa |
| --- | ---: | ---: | ---: |
| x64 | 7 | 724 | 622 |
| ARM64 | 7 | 840 | 596 |

The gdtoa matches are `__rshift_D2A` and `__trailz_D2A` in `gmisc.obj`,
and `__match_D2A` and `__any_on_D2A` in `smisc.obj`. The selected-source
notice file preserves the corresponding source credit and permission
blocks. Unmatched sections may still contribute code after linking.

The inventory, each replica's `selected.json` and the SPDX audit comment
carry `mingwText` rows of member, RVA, length, SHA-256 and sorted aliases.
The SPDX verifier checks the pinned rows against each map and rehashes
the disjoint, file-backed executable ranges. The archive comparison takes
place at build time while the original objects are available. This evidence
does not establish complete source coverage or redistribution clearance.

### Distinguishing the two misc.obj inputs

The archive contains both gdtoa and winpthreads objects named `misc.obj`.
In the inspected Zig 0.17.1 archives both COFF linker indexes associate
the observed selection trigger `__Balloc_D2A` with the gdtoa member.
The other member defines `_pthread_time_in_ms_from_timespec`. Each build
requires that exact pair of SHA-256 digests, regardless of member order,
and checks the selection trigger before comparing bytes.

For an independent check, extract each member by occurrence into its own
directory. Match the two digests in `gdtoa` in the link inventory. Run
`llvm-objdump -h -t -r` on the gdtoa object to inspect the section sizes,
zero-offset symbol definitions and absence of relocations in the six
input sections. Use `llvm-objdump -s -j '.text$__cmp_D2A'` to inspect
one section. The other names follow the same `section$label` convention.
Each inventory row gives the PE section, label, byte offset within the
object, length, executable RVA and SHA-256 of that range.

| Target | Two code sections | Four read-only data sections |
| --- | ---: | ---: |
| x64 | 281 bytes | 276 bytes |
| ARM64 | 300 bytes | 276 bytes |

The code labels are `__cmp_D2A` and `__b2d_D2A`. The constants are
`__pow5mult_D2A.p05`, `__bigtens_D2A`, `__tinytens_D2A` and `__tens_D2A`.
Each replica compares the input slices with the executable. The SPDX
verifier checks the pinned records again against the executable and
link maps. The document preserves the records under `gdtoa`. This
comparison covers only these ranges and cannot exclude other contributions
from either source.

## Direct CRT and Zig runtime evidence

The second fresh hash-pinned build/relink observed the same exact binary
digests. The linker map includes 30 direct CRT entries on each architecture,
11/15 Zig c entries, and 264/73 compiler_rt entries (x64/ARM64). The audit
pins sorted records for `crt2.obj`, `zigc:zigc_zcu.obj` and
`compiler_rt:compiler_rt_zcu.obj`, including aliases, section offsets and
virtual addresses. Other objects are outside this fingerprint. The full
map is retained for inspection. Two independent replicas from CI
run 51366304315 and two diagnostic replicas from run 51380026866 showed
different compiler_rt anonymous names on otherwise identical map records:
11 x64 and 7 ARM64 anonymous IDs differed by exactly 2**28. Independent
local exact-byte builds compared with CI run 51446908679 also showed a
uniform 3 * 2**26 offset for the same 11/7 identifiers; every low 26-bit
ordinal, both addresses, and every other runtime record matched. The
fingerprint removes the uniform high namespace of decimal 32-bit
`__anon_N` identifiers in compiler_rt, rejects mixed namespaces, and
preserves the low 26 bits, addresses, and multiplicity. This is an
empirical relabeling rule, not a claim about upstream intern-pool encoding.
The pinned fingerprints remain unchanged. Raw names and map files remain
in the audit artifact. Changes to the pinned records fail closed. Exact EXE digests, selected archive
members, and pinned source hashes remain mandatory. Examples include crt2 mainCRTStartup and compiler_rt sqrt,
sin, cos, log and exp on both architectures. The compiler_rt sources
explicitly identify musl ports; the full version-specific wheel
`lib/libc/musl/COPYRIGHT` is retained unchanged. Source digests also pin
the observed direct CRT source, Zig c and compiler_rt entry points and
conservative set of 18 musl port sources, without claiming every one is
linked or all inlined dependencies are identified.

The x64 link map in [the v0.9.8 rebuild](https://github.com/toiroakr/chisel/actions/runs/51750815464)
lists `compiler_rt.mulf3.__multf3` and the `compiler_rt.addf3` symbols
`__subtf3`, `add_f128` and `__addtf3`. The corresponding Zig 0.17.1 files
`lib/compiler_rt/mulf3.zig` and `lib/compiler_rt/addf3.zig` explicitly
credit ports from two different LLVM revisions. The audit pins both Zig
sources and the [supplement](../licenses/zig-0.17.1-manyan-llvm.txt).
It includes the source headers and each revision's complete
`compiler-rt/LICENSE.TXT`. To reproduce, follow each pair of commit URLs,
compare the SHA-256 values of the raw files and compare the first seven
lines of the source and all license bytes with the supplement.
The ARM64 map lacks those labels. That does not exclude inlining or
equivalent code. Both Windows caches include the same notice.

For both Zig objects, group map rows by object, section offset and virtual
address. Each non-anonymous group has one qualified label. The audit requires
a source pin for its module, including `compiler_rt/comparef.zig` and
`compiler_rt/sincos.zig` on x64. Plain exports and weak aliases must share
the group with that label. The map fingerprint covers the standalone `__anon_N` records. The data
comparison below checks a subset separately.

| Architecture | Zig map rows | Groups with a qualified label | Anonymous groups | Distinct module paths |
| --- | ---: | ---: | ---: | ---: |
| x64 | 275 | 94 | 11 | 28 |
| ARM64 | 88 | 25 | 7 | 16 |

The counts include Zig c and compiler_rt only. A shared address can reflect
folded code. A qualified label identifies a source to review, without proving
which bytes came from it or covering all imports and inlined functions.

### Math source notices

The [math supplement](../licenses/zig-0.17.1-manyan-musl-math.txt) preserves
56 source notices, including the Sun permission text and David Schultz's
conversion credit in `atanl.c`. The 13 decimal `aT` literals under
`LDBL_MANT_DIG == 64` in musl 1.2.5 match those in Zig 0.17.1
`std/math/atan.zig` after removing the C suffix. The musl copyright file
lists contributors but does not include all the individual notices.

For the first 46 sections, use the named files in
[musl 1.2.5](https://musl.libc.org/releases/musl-1.2.5.tar.gz) with archive
SHA-256 `a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4`.
The selection covers math sources cited by Zig's compiler runtime and
`std/math/atan.zig`, plus related table definitions and headers. Zig's
`trig.zig` cites `__tand.c`, which is absent in this archive. The supplement
includes `__tan.c` as a comparison source.

The next nine sections preserve earlier notices for exp, log and sqrt
sources in [musl 1.1.19](https://musl.libc.org/releases/musl-1.1.19.tar.gz)
with SHA-256 `db59a8578226b98373f5b27e61f0dd29ad2456f4aa9cec587ba8c24508e4c1d9`.
For example, all 512 binary64 values of `exp2.c`'s table match
`compiler_rt/exp2.zig` in Zig 0.17.1. The full array is absent from both
Manyan executables. This comparison preserves credits for the source
without assuming that the array survived linking.

The final section preserves
the earlier [logf.c](https://git.musl-libc.org/cgit/musl/tree/src/math/logf.c?id=2d7d05f031e014068a61d3076c6178513395d2ae)
cited by Zig's `compiler_rt/log.zig`. Its file SHA-256 is
`9d054cebcf07ad0aa0f63c397dd10d115cc6c76ac706c4425219dd796202db08`.

Compare each section with the original bytes from the start of its file
through the closing delimiter of the copyright block. Include the following
conversion credit in `atanl.c`. The section labels preserve the individual
paths. Both architectures use the same supplement. Inclusion alone does
not show that each implementation was linked or that the referenced
archive was used to build Zig.

### Anonymous compiler runtime data

For each exact relink, the audit reconstructs seven arrays from four
SHA-256-pinned Zig 0.17.1 `compiler_rt` sources. It reads the integer,
decimal and hexadecimal literals and packs them as little-endian i32,
u16 or binary64 values. The complete arrays match 7,208 disjoint bytes
per executable at anonymous compiler runtime labels in `.rdata`.

| Source | Array | Bytes | x64 RVA | ARM64 RVA |
| --- | --- | ---: | --- | --- |
| `rem_pio2_large.zig` | `init_jk` | 16 | `0x18dc70` | `0x165b10` |
| `rem_pio2_large.zig` | `ipio2` | 2,760 | `0x18dc80` | `0x165b20` |
| `rem_pio2_large.zig` | `PIo2` | 64 | `0x18e748` | `0x1665e8` |
| `sqrt.zig` | `rsqrt_tab` | 256 | `0x18e788` | `0x166628` |
| `log.zig` | `tab` | 2,048 | `0x18e888` | `0x166728` |
| `log.zig` | `tab2` | 2,048 | `0x18f088` | `0x166f28` |
| `exp.zig` | `half` | 16 | `0x18f888` | `0x167728` |

The build log records the table names, RVAs, lengths and SHA-256 hashes.
The same records were observed in both replicas of
[run 51768196304](https://github.com/toiroakr/chisel/actions/runs/51768196304)
and two other builds. To reproduce them, pass the pinned wheel's `lib`
directory, architecture, executable bytes and link map text to
`verify_math_tables` in `scripts/manyan_link_audit.py`.

### x64 extended precision coefficients

The x64 audit also pins Zig 0.17.1 `std/math/atan.zig` and compares all 13
`aT` coefficients in `atanExtended80`. It rounds the decimal literals
directly to 64 significant bits and compares each ten-byte extended
precision value at its observed RVA. Each occurs once in the executable.
The slots from `0x18b090` through `0x18b150` are 16 bytes apart, with
even source indices descending from 12 followed by odd indices descending
from 11. The check excludes the six bytes after each value.

In a [local control](https://github.com/toiroakr/chisel/issues/543#issuecomment-8066031836),
replacing just this function body with a trap removed all 13 values.
The source cites musl and Arm optimized routines. This observation does
not determine which upstream work supplied the coefficients, whether
the function is reachable or which terms apply.

### x64 comparison data

The remaining four anonymous x64 labels are targets of RIP-relative
`lea` instructions in the code mapped to `compiler_rt.comparef.__getf2`
(RVA `0x14e6a0`) and `compiler_rt.comparef.__cmptf2` (RVA `0x14e770`).
The link audit checks both function labels, all ten instruction encodings
and destinations, and the first nine bytes at each destination. The
offsets below are relative to the respective function labels.

| Target RVA | Signed little-endian i64 | Next byte | `__getf2` offsets | `__cmptf2` offsets |
| --- | ---: | ---: | --- | --- |
| `0x18f898` | 0 | 0 | `0x52` | `0x52` |
| `0x18f8a8` | 0 | 1 | `0x82`, `0x9f` | `0x98`, `0xc5` |
| `0x18f8b8` | −1 | 1 | `0x79` | `0x84` |
| `0x18f8c8` | 1 | 1 | `0xa6` | `0xcc` |

These observations are consistent with the optional comparison results
in the pinned `compiler_rt/comparef.zig`. They leave the bytes between
the nine-byte ranges unassigned.

### Both copies of the half constants on x64

The x64 executable contains the binary64 pair `0.5, -0.5` twice.
Both copies occur in read-only contributions from `compiler_rt_zcu.obj`.
The [two link maps](https://github.com/toiroakr/chisel/actions/runs/51957469234)
and the local Zig 0.17.1 archive give the following comparison.

| File offset of pair | Contribution RVA | Bytes compared | Offset in contribution |
| --- | --- | ---: | --- |
| `0x18b4f0` | `0x18b1f0` | 10,880 | `0x1300` |
| `0x18e888` | `0x18f888` | 16 | 0 |

The first contribution has 148 AMD64 REL32 relocations. For each
referenced COFF section symbol, use the static function at offset zero
in that section to look up its RVA in the map. The 32 resulting targets
are in executable text. Add the signed 32-bit addend and subtract the
RVA immediately after the four-byte field. Replaying all 148 fields
reproduces the entire contribution, including the bytes between fields.

The second contribution has no relocations. The RIP-relative `lea` at
offset `0xc7` in `compiler_rt.exp.exp` resolves to its start. The audit
does not assign the first copy to that function. These matches do not
establish unique authorship or resolve the remaining notice obligations.

### Header review

The GCC-derived stdarg header is included in the pinned Zig 0.17.1 wheel (under the installed ziglang library). It contains a
special exception referring specifically to GCC; the actual driver
reported Clang 22.1.8. Its exact notice and the direct CRT public-domain
comment are preserved, but no legal inference that the exception applies
to every output is made. Header use/retention and all other applicable
per-file notices remain under review. Existing immutable assets must not
be modified; any corrected release requires the full publication gate.

## Checking Wine-derived GUID and property-key values

The read-only Windows header audit inspects the object cache of each clean
build before discarding the working directory. It checks the same 14
reviewed Wine headers in the raw manifests from the
[baseline and alternate stdarg builds](https://github.com/toiroakr/chisel/actions/runs/51645426098).
They occur in six single-source records and one aggregate record. The
aggregate starts with `crtexewin.c` and includes 427 C inputs on x64 or
386 on ARM64. Its first filename does not identify a seventh direct use.

For `amstrmid`, `dxguid`, `strmiids`, `uuid`, `wia-uuid` and
`wmcodecdspuuid`, the audit requires a single COFF object per stem. Only
the Manyan observation accepts the pinned 72-byte, discardable and
relocation-free CodeView section. The Z3 check still rejects that section.
The audit checks the logical section sizes and collects nonzero
16-byte GUIDs and 20-byte property keys from read-only data.

The `original` and `llvm-header` builds record the header references and
object digests under `guidExclusion` in `observation.json`. The two builds
with reduced dependencies omit this field.
To reproduce a value digest, sort the
distinct byte strings lexicographically, prefix each with its one-byte
length and hash the concatenation with SHA-256. The six objects yield
4,755 distinct 16-byte values and 1,299 distinct 20-byte values. A match
at any byte offset in the exact executable fails the audit.

The Windows Z3 check uses the same encoding to verify each recompiled
Zig 0.15.2 input against its own digest before combining the sets. For the six
shared units, both architectures yield 6,015 distinct Z3 values. Compared with the Manyan
Zig 0.17.1 inputs, `uuid.c` has 32 fewer values and `dxguid.c` has seven
fewer. The other four sets match. A changed property number can preserve
both the total count and the format identifier, so neither check alone
identifies the reviewed inputs.

The [extended Z3 check](z3-native-sbom.md#comparing-the-runtime-archive-objects)
adds six units specific to that audit. The comparison here uses the original six.

The Windows Z3 candidate check and this Manyan audit also search for
the nonzero 16-byte format identifier at the start of each 20-byte
property key. A different or missing four-byte property number used
to prevent a match when the identifier was absent from the standalone
GUIDs. The full key check still includes keys with a zero identifier.

The six units in the Zig 0.15.2 Z3 and 0.17.1 Manyan builds gave the
same 507 distinct format identifiers on both targets. Of these, 484
were absent from the respective standalone GUID sets. Sort the distinct
identifiers by their raw bytes and concatenate them without separators.
The shared verifier requires SHA-256
`ddd21a7ba4f0ad0e8164ebfbff266bd9289b00febc5c25afd1f2e8ffca31239a`
and rejects a match even at an unaligned offset.

This checks those full byte strings. It cannot rule out transformed or
partial constants, other headers or inlined code. No cached object or
experimental executable is uploaded.

### Additional MinGW constant objects

The six units above come from the Wine header inventory. A separate
comparison covers those six plus 57 other constant-only objects from
`libc/mingw/libsrc`. The audit requires one direct C compilation record
in the global cache per reviewed stem and checks each object with the
same COFF rules. It records the 57 other objects in
`guidExclusion.libsrc.additionalUnits`. The original six remain under
`guidExclusion.units`.

To reproduce `guidExclusion.libsrc.unitsSha256`, map each of the 63
stems to its `valuesSha256` from the two groups. Serialize the mapping
as sorted compact JSON without a trailing newline and hash the ASCII
bytes. This catches a value moved between objects even if the union
stays the same.

The local x64 and ARM64 builds both yielded 6,825 distinct 16-byte
values and 1,456 distinct 20-byte values. The union adds 2,227 values
to the six-unit check. The additional 14 nonzero format identifiers
came from `sensorsapi.obj`. The audit scans the exact executable for
all 8,281 values and 521 nonzero identifiers. These counts describe
the reviewed inputs. They do not identify which objects were linked
or whether code in other objects used these headers.

### WIDL source notices in the Windows Manyan cache

The [source supplement](../licenses/mingw-w64-widl.txt) preserves the
opening notices associated with 109 generated headers and 21 additional
files referenced by the IDLs. The npm package installs it alongside the
other ten cache notices. The immutable zig.2 assets have not changed.

To repeat the comparison, use the original and LLVM-header observations
for each architecture from [run 51907199251](https://github.com/toiroakr/chisel/actions/runs/51907199251)
or [run 51910700444](https://github.com/toiroakr/chisel/actions/runs/51910700444).

1. Read each regular file in `cache-manifests.tar.gz` with `parse_manifest`
   in [observe-manyan-stdarg.py](../scripts/observe-manyan-stdarg.py).
   Verify the compilation inputs against the architecture and observed
   stdarg size with `verify_inputs`. Keep header rows with flags 4 and a
   path ending in `.h` whose Zig 0.17.1 library file contains
   `Autogenerated by WIDL` in its first 130 bytes. All eight observations
   yield 1,192 rows each, with the same 109 distinct paths.
2. Compare each header byte for byte with the same basename in
   [MinGW-w64 at 9f99c31](https://github.com/mingw-w64/mingw-w64/tree/9f99c31b34dc0b7c865e7bd6b136980e08da3275/mingw-w64-headers/include).
   The first line names WIDL 11.6 and the corresponding IDL.
   The earlier April regeneration differs in the partition guard in
   `docobj.h`.
3. Starting from those IDLs, follow literal `import` and `#include` lines
   with quoted or angle-bracket basenames under `include/`. Recurse only
   into IDL files. Keep the first block comment or the opening sequence
   of `cpp_quote` lines containing the MinGW disclaimer. The 130 paths
   share 54 distinct blocks. Sixty root IDLs and seven other files have
   LGPL notices. The supplement includes the LGPL 2.1 text.

Map paths to lowercase SHA-256 digests of the complete files. Hash the
sorted-key, compact JSON encoding without a trailing newline. The Zig
library paths relative to `lib/` give
`b80b336dc7a519050cfcf156e8b48f5de0bc70c5cc13e9cc820e5e544216d9aa`.
The 130 source paths relative to `mingw-w64-headers/` give
`e49b32df566d49ffce55b05e60d1a1c1888139488975fc10470e32c98fdc3295`.

This comparison identifies a matching source snapshot. It does not
reconstruct conditional preprocessing, identify all transitive inputs or
determine which generated expressions survived linking. The references
include aggregate cache entries. They are not counts of linked objects.

### Reducing the Windows headers used by the selected runtime

I compared the single-source cache records above with the selected
members in the [main build after #758](https://github.com/toiroakr/chisel/actions/runs/51931848290).
Nine selected MinGW members and the startup source `crtexe.c` use the
same 12 generated headers. The two startup records agree. The aggregate
cache records also mention headers used only by other translation units.

The Windows header audit runs a third build in the disposable Zig 0.17.1
environment. It restores the original Windows `stdarg.h`, then defines
`WIN32_LEAN_AND_MEAN` before the first line of the ten sources listed
in `CONTROL_SOURCES`. A line directive keeps the original source line
numbers. The script checks the full library inventory around the build
and restores the original files even after a failed comparison.

To check the archived records, read `original` and `lean-runtime` in
the same observation artifact. Verify the complete compilation input
digests with `input_digest` and compare the single-source records for
the ten paths. In the local control all twelve WIDL paths disappeared
from each of those records. Each x64 source lost 65 library inputs.
On ARM64 six sources lost 65 inputs, two lost 69 and two lost 71.
No source gained a dependency. The local and hosted caches use
different paths for the same generated `builtin.zig`. The hosted check
retains its exact path in the digest.

The fourth build, `combined`, keeps the ten modified sources and replaces
the Windows header with the LLVM copy in a fresh cache. Verify the same
189 Windows header records as in `llvm-header` and the same normalized
compilation input digest as in `lean-runtime`. The digest normalizes the
Windows header only after validating its cache fingerprint. The library
inventory must differ from the original at exactly eleven paths.

For each target, compare `runtime-objects.json` in `original`,
`llvm-header`, `lean-runtime` and `combined` and verify its SHA-256 against
`runtimeObjectsSha256` in the corresponding `observation.json`. The
four files must agree even if a changed archive member would be
discarded during linking. They contain the
sorted list of member names and SHA-256 digests for all 440 x64 or
388 ARM64 MinGW archive members, including both `misc.obj` entries,
and hashes of both copies of `crt2.obj`. All four builds for each target
must reproduce the published executable. Only evidence is uploaded.
The control leaves the production sources, notice set and release
assets unchanged.
