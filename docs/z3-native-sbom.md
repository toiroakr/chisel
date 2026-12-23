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
