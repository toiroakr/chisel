# Security and dependency verification

The npm tarball does not include the managed Manyan or Z3 native executables.
They are fetched separately by platform when the corresponding backend is
needed. A package attestation does not prove the provenance of a subsequently
downloaded executable. See [native notices](../licenses/README.md) for the
current pinned sources and audit obligations.

## Dependency advisories

The Security Audit workflow scans both the complete locked npm graph and the
production graph with the public npm advisory service. It separately scans the
full locked SPDX schema validator graph under `scripts/spdx` as build-only
tooling, retained as `npm-spdx-validator.json` in the npm audit artifact.
Those dependencies are not runtime dependencies of the published package.
It also submits exact
Manyan, Z3 and pinned Python build-tool versions to OSV, and exact upstream commit
queries where those commits have been recorded. Each reported advisory, invalid
response, or unavailable service fails its corresponding job; review findings
rather than suppressing them. Results include build-only tooling, separately
from native/runtime component queries. A scan with no advisories means that
the queried service returned none for the submitted identifiers at that time,
not that the software or its native transitive runtime is vulnerability-free.

A pull-request run is a candidate observation, not an independent security
authorization: GitHub runs PR-selected workflow code. Both scan artifacts
include policy identity metadata (`policy.json`): the exact tested checkout,
the exact event base commit for pull requests, and changed workflow/audit
entry-point paths. On main push, schedule, and dispatch runs `baseCommit` is
`null`, because there is no pull-request event base.
A bootstrap or policy-changing PR is explicitly marked
`pr-candidate-policy-changed`; a matching policy is
`pr-policy-matches-base`. An adversarial PR could change its own reporting,
so even a matching-policy claim must be checked against the actual Git diff
by a reviewer. Neither status is an independently trusted PR gate. Do not
approve a policy-changing PR merely because its own audit is green; inspect
the actual policy and regular required checks. After merge require the
canonical main push audit to succeed, with `main-policy-scan` metadata
and the exact merged main commit. Scheduled or manually dispatched scans
are main-policy scans only when their ref is `refs/heads/main`; dispatch
on another ref yields `non-main-advisory` and is not a substitute for the
post-merge audit. No `pull_request_target` checkout or privileged
execution of PR-controlled code is used. npm scans use only the package and
lock metadata in a clean directory, no install scripts or PR npm config, and
the explicit public npm registry.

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
cache from another host. Exact-artifact SBOM attestations are a separate
follow-up requirement, not a control provided by this workflow. Until those
attestations are implemented and verified for a particular artifact, do not
treat an SBOM signature as available evidence. An inventory of sources alone
is not proof of a complete linked SBOM.
