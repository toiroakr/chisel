# Security and dependency verification

The npm tarball does not include the managed Manyan or Z3 native executables.
They are fetched separately by platform when the corresponding backend is
needed. A package attestation does not prove the provenance of a subsequently
downloaded executable. See [native notices](../licenses/README.md) for the
current pinned sources and audit obligations.

## Dependency advisories

The Security Audit workflow scans both the complete locked npm graph and the
production graph with the public npm advisory service. It also submits exact
Manyan, Z3 and pinned Python build-tool versions to OSV, and exact upstream commit
queries where those commits have been recorded. Each reported advisory, invalid
response, or unavailable service fails its corresponding job; review findings
rather than suppressing them. Results include build-only tooling, separately
from native/runtime component queries. A scan with no advisories means that
the queried service returned none for the submitted identifiers at that time,
not that the software or its native transitive runtime is vulnerability-free.

The native scan does not infer an upstream compiler's version from the Python
wrapper's package identity. For Zig versions without a confirmed upstream
commit in the audit, only the pinned ziglang distribution is queried. Inlined
runtime code and headers require separate source/notice/advisory review. Adding
or updating a Chisel-published Windows native artifact also requires the independent
builds, native execution, release digest and attestation checks described in the
notices. For upstream Unix downloads, check the pinned upstream release identity,
archive and extracted binary digests, applicable notices and native execution;
do not imply that Chisel produced an upstream attestation. The scan is not release
authorization.

## Consumers

Install from a locked dependency graph and use `npm audit signatures` to check
registry signatures and available package provenance. A matching registry
integrity digest alone is not a publisher signature.

For the Windows Manyan release, download the expected asset from the exact tag
in the published package's manifest. With authenticated GitHub CLI, verify the
immutable release, verify the downloaded asset against that tag, and verify
the executable's build provenance using the repository and the known
workflow/source commit for the applicable attestation. Consult the release and
build records to distinguish historical release-tag provenance from a later
byte-identical audited rebuild. Do not substitute a digest from a mutable tag.
Unix Manyan and Z3 are pinned upstream downloads; Chisel does not claim to have
created those upstream signatures. Windows Z3 remains gated until the exact
distribution is verified and its manifest is updated.

The downloader checks the pinned archive/binary digests, including cache reuse.
Offline use of a managed native executable requires a previously verified
compatible cache; a cache miss cannot fetch upstream files offline. Manyan
can fall back to WASM, and Z3 can use an explicitly configured CHISEL_Z3 or PATH
executable. Recheck signatures,
attestations, and digests using the correct published manifest before staging a
cache from another host. SBOMs will have their own exact-artifact attestations;
an inventory of sources alone is not proof of a complete linked SBOM.
