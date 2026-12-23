# Windows Z3 candidate SBOM

The per-executable SPDX 2.3 documents describe the exact pinned Zig 0.15.2
Windows x64/ARM64 candidate bytes, pinned upstream Z3 source archive,
conservatively audited 207 Zig/runtime source inputs and 12 original notice
digests, pinned build tools, and observed PE system DLL imports. Neither
CMake/Ninja nor external Windows system libraries are shipped components.
The documents do not prove the complete retained static-link or header
inventory or clear redistribution obligations.

After independent reproduction and exact Windows native tests, the release
workflow generates and verifies the per-executable signed SPDX predicates
for the candidate. It checks exact source SHA and workflow identity, subject
digest and predicate equality; the candidate's 16 existing release assets
are unchanged. Only evidence is uploaded in the SBOM artifact.

New publication is explicitly blocked until the #543 notice audit and owner
approval of release App permissions are complete. Removing this blocker
requires a separately reviewed change documenting that evidence; a candidate
SBOM is not authorization. Do not retry an old failed publication job or add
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
