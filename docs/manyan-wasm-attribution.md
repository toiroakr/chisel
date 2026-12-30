# Manyan 0.38.2 WASM attribution observation

This is read-only evidence for #543, separate from the Windows executable
publication gates. It does not authorize publication, replace an installed notice,
establish legal clearance, or prove complete post-optimization retention.

## Exact subjects and independent observations

The observed npm package is `@soasme/manyan@0.38.2` (828223-byte tarball,
SHA-256 `00870d0cb8de4b88ffe95016f8404025f814a97c7f685a366db8c74afb63080b`).
Its actual 2537099-byte WASM and 76443-byte generated JS have SHA-256
`15207f9710508b533dbcc307b610935751906eb7a27668a7ace5da051a67d49c` and
`7667647de2f56588bc34aa5cebdb6a9f2a819f2ca074fcf3b4c5da9e17ae20af`.
The package LICENSE is 1063 bytes, SHA-256
`f8f2da286645aed0a9132bbabf4c89096ad1f798513a7450dde121d05ab6fd68`.

The pinned SDK image reproduced both files byte for byte, with and without
the linker trace and map. The [observation workflow](../.github/workflows/manyan-wasm-observation.yml)
repeats both builds on GitHub-hosted runners. Its uploaded trace and map
differ between runs only in the Emscripten temporary directory name.

The version before this one, 0.33.2, is described by this file at commit
[`2939470`](https://github.com/toiroakr/chisel/blob/2939470e886847ce19601cc732439a800944a6b5/docs/manyan-wasm-attribution.md),
with the runs that first reproduced it. Compared with it, 0.38.2 compiles a
third source file, `manyan-cli.c`, and selects ten more archive members:
`atoll`, `emscripten_memmove`, `ferror`, `getc`, `getcwd`, `log10`,
`readlink`, `realpath`, `sscanf` and `vsscanf`. Two of their sources,
`emscripten_memmove.c` and `log10.c`, carry notices the corpus already held.

## Data in the published WASM

The attribution check reads `manyan.wasm` next to the supplied
`manyan.mjs`. It checks both product hashes before comparing data.
It builds the initial memory image by applying active segments in order
to zero-filled memory, without executing the module. This handles gaps
left by the optimizer inside a mapped range.

For each SDK data contribution, the check looks up the archive member in
the pinned SDK and identifies its data segment by name from the object's
linking section. It compares that segment with the initial memory at the
address from the map. The SHA-256 pin covers the ordered address, size and
full archive/member/segment spelling of all 74 rows. Each line uses the
map's hex digits, single spaces between fields and a final LF.

| Range | Count | Bytes | Checked 32-bit relocations |
| --- | ---: | ---: | ---: |
| `.rodata` | 35 | 26,270 | 16 |
| `.data` | 8 | 452 | 16 |
| `.bss` | 31 | 4,203 | 0 |

The check covers all 26,722 initialized bytes and verifies that 4,203
bytes of storage start at zero. It compares each of the 32 mapped
`reloc.DATA` records with a reviewed offset, kind, object symbol index
and addend. It writes the expected little-endian word into a copy of the
object data before comparing the complete range with the module.

* Twelve `tre_macros` pointers select pooled strings. The check pins the
  observed addresses and compares the bytes through the terminating NUL
  with the corresponding string segments in `regcomp.o`. Multiple copies
  of a short string may exist.
* Five stream pointers use mapped file addresses, three buffers use their
  mapped starts plus eight, and the locale pointer uses `__libc` plus 32.
  The initial break equals the end of the last mapped byte of
  `finished_atexit` (exclusive), aligned up to 16, plus the 64 MiB stack.
  It also matches the module's initial mutable stack pointer.
* Ten function pointers select seven table slots. The active element
  segment starts at slot one. The check pins the observed final function
  indices for slots 335–338, 344–345 and 348 to 1927, 1926, 1928, 1930,
  1273, 1855 and 1827, respectively.

Symbol indices refer to the pinned SDK objects. Pooled addresses and
function indices are observations of this particular build. They do not
prove a unique source for identical constants, file-backed zero storage,
preservation of a particular function body or use after startup.

## SDK and actual object evidence

Emscripten SDK 7.0.0 AMD64 image manifest
`sha256:3803e37bf748ddee14d31cf712fcab09ca367fca83bbefeb78ce4c1f284e6f3f`,
SDK revision `777e6e5db7b4990bcaeb1b9998ed642cc84e6629`.
The independently retrieved 591987759-byte SDK layer has SHA-256
`f93093ffbbcb749a0b045d66d1e5e7327e1c81b1e915171aeeb655b509713795`.
The exact source archive at that revision has SHA-256
`80dc86d6a15382f234688fd491bd30692dc1c9f019c67563ae701176b9964d16`.
The source selection rules in `tools/system_libs.py` (SHA-256
`73b216379190b18c2fbf43bdc5ee56ac74fa6ac826e0fc9f0ac8db8fd08afcae`)
were inspected as data and independently transcribed, not executed.
Full archive input name/multiplicity matching, and actual selected-object
DWARF source identity provide separate corroboration.

| Archive | Full members | Trace members | Map members |
| --- | ---: | ---: | ---: |
| libc.a | 1075 | 214 | 203 |
| libclang_rt.builtins.a | 156 | 18 | 18 |
| libdlmalloc.a | 2 | 2 | 2 |
| libemcc-legacysjlj.a | 7 | 5 | 3 |
| libstubs.a | 2 | 2 | 2 |
| Total | 1242 | 241 | 228 |

All 241 selected members have an exact archive member SHA-256 and corresponding
SDK source SHA-256 in `docs/audit/manyan-wasm-runtime-members.json`.
240 objects have the exact matching compile unit in actual DWARF; the
`__c_longjmp.o` assembly object has no parsed compile unit but identifies
its exact source in the line-file table. 200 sources are in musl, 18 in
compiler-rt and 23 in the Emscripten/allocator portion. All 241 source bytes
independently match the pinned Emscripten source archive. The inventory
contains the actual pre-Binaryen map membership and line-table filenames;
it is not a final binary symbol-to-source proof.

## Headers and generated JS

`docs/audit/manyan-wasm-observed-headers.json` records 138 unique
header/include paths (85 from actual object line tables, of which 18 have a
nonzero line reference; 61 from a separate dependency-only observation of
the three upstream Manyan TUs with the same SDK Clang and direct target/source
flags; overlap 8). The actual upstream Manyan source revision is
`dfffbf1244656137db61029758a6ca32bcaa7fd1`.
The direct dependency-only observation does not claim to be the historical
Emscripten driver transcript, and the object line table does not capture
all preprocessor dependencies. The 52 installed sysroot headers have exact
byte-matching source candidates in the SDK. The link-map verifier checks
the installed headers and their SDK source candidates and compares the
source candidates with the pinned upstream archive. The earlier observation at
[6f8f6d8b](https://github.com/toiroakr/chisel/commit/6f8f6d8b48cc291e615d18d19a5cdd7fb56f174f)
records the external source comparisons made for Manyan 0.33.2: 231 selected SDK source
paths plus 65 direct header path records explicitly checked against the
Emscripten source archive, and 19 Clang resource headers compared with
`clang/lib/Headers` at LLVM revision
`84ba7b37f02df5a5567e31a1bcfa0f607e578f12`. The 231 + 65 count
excludes the separate SDK metadata/notice files, sysroot alias candidates,
LLVM headers and JS observations; it is not a total verifier path count.

The link-map job now repeats the LLVM comparison after verifying the
installed SDK headers. It downloads the 19 files under `clang/lib/Headers`
at that revision and checks the same sizes and SHA-256 digests used for
the installed files under `/emsdk/upstream/lib/clang/24/include/`. The
files total 57,742 bytes. The SHA-256 of the compact, sorted JSON map
from basename to `[size, sha256]` is
`98244dcbf54fd71dbd53472073bdb99793c530f2870756c1fe0862080cd5d203`.
The job writes the revision and inventory digest to `attribution.log`
only after every file matches. If a raw download hits curl's size limit
or still returns HTTP 500, 502, 503 or 504 after retries, the observer
discards the response and requests the same path and revision from the
GitHub Contents API. Both the Manyan and LLVM source downloads use this
rule. A size or digest mismatch in a completed download fails the check. These comparisons establish byte equality
for the observed headers. They do not identify every preprocessor input
or show which header code survived optimization.

The cached WASI header is a modified copy:
the named wasi-libc revision `2c2fc9a2fddd0927a66f1c142e65c8dab6f5c5d7`
upstream header SHA-256
`cdc5d567c1cdd274e844d480b6a9d1595e465a10605a75aacde29d255dfd7705`
differs from the observed SDK header SHA-256
`ed9dd6b6c20a48aab7c4d2b3eb9e2444543c49d22ae625da80532427caae964b`.
The SDK header explicitly records the origin and CC0 dedication.

`docs/audit/manyan-wasm-observed-js.json` records 19 candidate source files
with exact SHA and distinctive named/string anchors shared with the exact
generated JS. 131 SDK JS source files were independently compared to the
upstream archive. These shared anchors are evidence of corresponding code
families, not an exhaustive attribution of every generated JS byte. The
actual package glue has no copyright/license/SPDX token; the Emscripten
LICENSE includes the Node/Joyent MIT notice for the path code, which is
visibly present in the exact output.

## Replaying the upstream comparison

The link-map job retrieves the [Emscripten source archive](https://codeload.github.com/emscripten-core/emscripten/tar.gz/777e6e5db7b4990bcaeb1b9998ed642cc84e6629)
separately from the SDK image. Both the downloader and the verifier check
the compressed length (33,022,062 bytes) and SHA-256 above. For a local
replay, pass that file to `verify-manyan-wasm-attribution.py` with
`--upstream` alongside the SDK, Manyan source, trace, map and glue inputs.
The verifier reads members in memory without unpacking or running them.

The comparison covers 241 object sources, 65 directly named headers,
52 source paths for installed headers, 19 JS candidates, four notice
files and `tools/system_libs.py`. Some header paths occur in both groups.
After checking that repeated paths have the same pins, the verifier
compares 366 distinct files (1,645,870 bytes). Each must have exactly
one regular entry at the expected path with the expected size and hash.

The SDK records the version as `"7.0.0"` and includes
`emscripten-revision.txt`. The upstream archive has `7.0.0-git` and no
revision file. The verifier checks those two SDK files separately.
The archive comparison establishes source file identity for this set.
It cannot determine which inline expressions survived optimization.

## Notice corpus and test boundary

`licenses/emscripten-7.0.0-manyan-wasm.txt` is the conservative corpus,
required in future package notice inventories. It preserves original Emscripten LICENSE and
AUTHORS, musl COPYRIGHT, compiler-rt license, LLVM/Clang license texts
from the exact LLVM revision, CC0 legal text, and 90 distinct observed
source/header/JS attribution comment groups covering 120 paths. The long
dlmalloc design comment contributes its exact author/dedication/version
paragraph, not the unrelated design discussion. The corpus includes Sun
Microsystems math, Arm MIT math/data, Lynn Ochs smoothsort, Ville Laurikari
TRE sources and header (two-clause BSD), LLVM Apache-2.0 with LLVM
exceptions, Emscripten MIT/NCSA, the allocator CC0 origin and WASI CC0 origin.
The verifier compares each of the 90 blocks with the bytes of every
listed source, header or JS file. It uses the files already checked against
the inventories, including the 19 Clang resource headers in the SDK. It
never opens a path from the notice text. For dlmalloc the comparison covers
only the excerpt above.

The separate SHA-256 pin covers all 120 assignments. To reproduce it,
write one line per path containing the block's lowercase SHA-256, one
space, the exact UTF-8 path and LF. Sort the lines by byte value and hash
their concatenation. Reordering groups preserves these assignments.
Dropping a path or moving it to another group changes the digest even
if the package notice pin is updated. This checks the reviewed assignments
and cannot detect an attribution that was never inventoried.

The standalone verifier compares all archive/member/source/header/JS
hashes, exact trace/map lists (independent fixed fingerprint), actual
DWARF line files and direct dependency paths, and the pinned corpus bytes.
The exact SDK Clang and llvm-dwarfdump binaries are digest-pinned. Local
verification used the verified SDK layer and both exact upstream source
and product bytes in a network-disabled Linux user/mount namespace with
read-only inputs and no credentials. Six independent unit/negative tests
passed. No Manyan source or generated WASM/glue was executed. The pinned
SDK compiler only emitted dependencies; llvm-dwarfdump only inspected objects.

The hosted link-map observation requires this verifier to succeed after
reproducing both exact public products and the selected-member list.
It retains a separate attribution diagnostic log. The npm package notice
policy requires the corpus for future releases; exact historical notice
exceptions are unchanged. Existing immutable releases and native
publication gates are unchanged.
