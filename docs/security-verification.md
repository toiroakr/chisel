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
The workflow queries OSV for exact Manyan, Z3 and Python tool versions
and for the upstream commits recorded in the audit. The `wasm-toolchain`
query covers the Emscripten source revision used in the [Manyan WASM
reproduction](manyan-wasm-attribution.md). The audit compares that pin
with both WASM scripts and checks the reproduction's Manyan revision
against the reviewed commit of the version in `src/manyan-download.ts`. That
version is queried as the npm package, the PyPI package and the commit the
PyPI attestation names. The libraries built into the Manyan executables are
not queried. A WASM pin mismatch fails the scan and
leaves a diagnostic alongside the other query results. A commit query cannot cover the full SDK
image or identify every library linked into the published WASM.

The Linux Z3 runtime
audit installs a [hash-pinned ELF reader](../scripts/elf-audit-requirements.txt).
The advisory report lists pyelftools under `audit-tool`. The reader
inspects the binaries and is absent from the distributed package. Each reported advisory, invalid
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

Inlined runtime code and headers require separate source, notice and advisory
review. Adding or updating a Chisel-published Windows native artifact also requires the independent
builds, native execution, release digest and attestation checks described in the
notices. For upstream Unix downloads, check the pinned upstream release identity,
archive and extracted binary digests, applicable notices and native execution;
do not imply that Chisel produced an upstream attestation. The scan is not release
authorization.

### Zig advisory identities

Each pinned Zig toolchain has two separate OSV queries, one for the
`ziglang` Python distribution and one for the reviewed upstream Zig commit.
The audit requires the Linux x64 wheel digest in that version's requirement
and a source mapping. A toolchain upgrade needs a new review of both.
For Z3 see [the Zig 0.15.2 source inventory](z3-native-sbom.md).

Zig 0.17.1 builds the Windows test fixture, and built the Windows Manyan of
earlier releases. Its [0.17.1 tag](https://codeberg.org/ziglang/zig/src/tag/0.17.1)
resolves through annotated tag `4fe56ac80cdd98e7cfb267acfebaaf9fc5255279`
to [be248cc1](https://codeberg.org/ziglang/zig/commit/be248cc1fdc3cc654f9ec8ba68514bcb93b204fe).
To repeat the comparison, resolve both refs with
`git ls-remote https://codeberg.org/ziglang/zig.git 'refs/tags/0.17.1*'`.
Check the following downloads with SHA-256.

| Input | Digest |
| --- | --- |
| [Linux x64 wheel](https://pypi.org/project/ziglang/0.17.1/#files) | `ea6cc5d87b033cf0aedfbc8f9549a908cae6c50ac31f1698188fa48a74524b54` |
| [Official source archive](https://ziglang.org/download/0.17.1/zig-0.17.1.tar.xz) | `1e89bf06610b769a8c77676c6c8d54b093a0db60f4891f2f91014829012f0e24` |

Compare regular files under `ziglang/lib/` in the wheel to the same paths
under `lib/` in both source trees. All 19,515 paths were present in both
trees and agreed between them. The wheel matched 19,427 files byte for byte.
The other 88 were empty placeholders for `test.zig` or `*_test.zig` files.
Another 120 source files under `lib/` were absent from the wheel. The top-level
`LICENSE` matched. For reproducible inventory digests, hash the UTF-8 encoding
of `json.dumps(mapping, sort_keys=True, separators=(",", ":"))` mapping each
wheel library path (starting with `lib/`) to its lowercase SHA-256 hex digest.
The wheel gives `325346e42c9f5f8a0199e3b72a5bf165cce5bde311ed48456d5eea96ba63ce2b`
and the same paths with source digests give
`eca47f8bf6847c01b0ffecc80c472d5843c76220107f7bd31e41431cc6e6109d`.

This comparison supports querying that source revision. It does not
establish the provenance of the compiler executable, the contents of
other wheels, or which library code survived linking. The advisory scan
uses these reviewed identifiers without downloading the archives again.

## Consumers

Install from a locked dependency graph and run `npm audit signatures` to check
registry signatures and available package provenance. Verify each separately
downloaded file against its own signed inventory. Choose the commit from the
reviewed successful main workflow run that issued that inventory. It can differ
from the package's release commit.

| File to verify | Evidence and instructions |
| --- | --- |
| Chisel npm tarball | [Compare the signed SPDX predicate with the release job's inventory](package-sbom.md#verify-the-signed-artifact), including packaged notices. |
| Windows Manyan executable | Chisel takes it from the author's PyPI wheel; check its [PyPI attestation](https://pypi.org/project/manyan/0.38.2/#files) and the digests in [`src/manyan-download.ts`](../src/manyan-download.ts). |
| Windows Manyan executable of an earlier Chisel release | [Verify the immutable release, asset and build provenance](windows-manyan-sbom.md#online-exact-windows-manyan-release), then verify the SPDX observation of the same bytes. |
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
