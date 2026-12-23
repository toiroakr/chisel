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
