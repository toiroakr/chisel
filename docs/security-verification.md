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

Install from a locked dependency graph and run `npm audit signatures` to check
registry signatures and available package provenance. Verify each separately
downloaded file against its own signed inventory. Choose the commit from the
reviewed successful main workflow run that issued that inventory. It can differ
from the package's release commit.

| File to verify | Evidence and instructions |
| --- | --- |
| Chisel npm tarball | [Compare the signed SPDX predicate with the release job's inventory](package-sbom.md#verify-the-signed-artifact), including packaged notices. |
| Windows Manyan executable | [Verify the immutable release, asset and build provenance](windows-manyan-sbom.md#online-exact-windows-manyan-release), then verify the SPDX observation of the same bytes. |
| Linux or macOS Manyan or Z3 executable | [Verify the extracted executable](managed-unix-sbom.md#consumer-verification) for the installed version and architecture. Chisel signs the observation. The original build belongs to the upstream project. |

The dependency audit and a PR's unsigned inventory cannot establish that
a particular release has a signed SBOM. Check the exact subject and workflow.
A signed inventory can still have gaps in static code or header attribution.
Windows Z3 remains a candidate pending the distribution audit, verified
publication and production manifest update.

Before going offline, prepare a verified cache for the destination platform.
Keep the matching notices, signed evidence, reviewed pins and trusted root
with the [offline verification instructions](windows-manyan-sbom.md#offline-preparation).
The downloader rechecks the pinned digests on cache reuse. A missing or invalid
executable may require a new download. Manyan can fall back to WASM. An
explicit `CHISEL_Z3` or a Z3 executable on PATH needs separate verification.
