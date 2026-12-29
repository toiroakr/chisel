# Published npm package SBOM

The Package SBOM workflow runs after Release verifies the main package
tag, or on a manually requested main-branch run. A separate release PR
inspection can fail while a verified package remains eligible for these
checks. The workflow verifies an immutable GitHub source
tag and the actual npm registry tarball's integrity, publish attestation and
SLSA provenance before issuing an SPDX attestation for those exact bytes.
After npm verifies the signatures, the workflow checks claims in the
signed provenance. It requires the GitHub Actions workflow v1 build type,
the GitHub-hosted builder and the numeric repository and owner IDs
(`1375054096` and `3090700`) alongside the main push, release workflow
and tag commit. These IDs distinguish the original project from a reused
name. The script does not independently extract IDs from certificates.
A transfer or builder change requires reviewing these pins.
It checks the issued SBOM attestation before reporting success. Attestations
are stored separately by GitHub; this workflow has no release-write or
npm-publish permission and does not change immutable release assets.

Before Changesets runs, an offline pack checks the Chisel LICENSE and every
tracked file under `licenses/` against the exact Git commit. After publication,
the SBOM generator repeats the comparison on the downloaded registry bytes
using the immutable tag. Missing, altered or extra notices stop attestation.
The immutable source commits for v0.9.0 and v0.9.1 require their original
eight and eighteen files respectively. The v0.9.0 package lacked the Chisel
LICENSE. The v0.9.2 and v0.9.3 commits require 22 notices, including the [Manyan header
comments](../licenses/zig-0.17.1-manyan-headers.txt), [referenced MinGW-w64
terms](../licenses/zig-0.17.1-manyan-mingw-references.txt) and [Z3 header
supplement](https://github.com/toiroakr/chisel/blob/v0.9.36/licenses/zig-0.15.2-z3-header-notices.txt), and the [Manyan WASM
observed attribution corpus](../licenses/emscripten-7.0.0-manyan-wasm.txt).
The v0.9.4 through v0.9.7 commits also require the [Linux Manyan runtime
notices](../licenses/manyan-linux-runtime.txt), bringing the total to 23.
The v0.9.8 commit also requires the [Linux ARM64 Z3 supplement](https://github.com/toiroakr/chisel/blob/v0.9.36/licenses/z3-linux-arm64-runtime.txt)
and the [Linux x64 Z3 supplement](https://github.com/toiroakr/chisel/blob/v0.9.36/licenses/z3-linux-x64-runtime.txt)
for a total of 25. The v0.9.9 through v0.9.24 commits also require the
[Windows Manyan LLVM notices](../licenses/zig-0.17.1-manyan-llvm.txt), for a total of 26.
The v0.9.25 through v0.9.27 commits add the [WIDL source notices](../licenses/mingw-w64-widl.txt)
for Windows Manyan and Z3, bringing the total to 27. The v0.9.28 through v0.9.36 commits
also require the [Windows math source notices](../licenses/zig-0.17.1-manyan-musl-math.txt)
for a total of 28. Later builds no longer use Z3 and require the 16
notices that remain. Removing any
required file from both the source and tarball fails verification.
The package check does not establish license completeness or change
the separately published executable assets.

## Recovering an incomplete npm verification

The version metadata, tarball and npm attestation endpoint can become
available at different times. Before the audit, the downloader waits only
for HTTP 404 responses, sharing 30 waits of 30 seconds across those three
requests. It discards the attestation response. The signature audit fetches
and verifies the bundles independently.

Each online signature audit uses a fresh temporary npm cache. This prevents
a partial local response from being reused between attempts. An upstream
registry or intermediary may still return an incomplete response. If only
one required predicate is present and verified, the job waits 30 seconds
and checks again, up to four attempts in total. Both publish and provenance
must verify together in a single report. An invalid signature, mismatched
subject or failed npm command stops the job immediately.

If the job still reports a missing predicate, inspect the exact version,
immutable release, npm metadata and previous signing runs. When main still
identifies that version and no signing run is pending, use the dedicated
Package SBOM workflow on main to repeat verification on a fresh hosted
runner. This cannot publish the package. Check the new run's source SHA
and artifact, and record the original failure separately.

## Verify the signed artifact

Run this example from the root of a reviewed Chisel checkout with Python 3,
npm and an authenticated GitHub CLI. It uses [the v0.9.5 release run](https://github.com/toiroakr/chisel/actions/runs/51645361016).
For another version, choose the run and exact main commit together. Check that
the package SBOM job succeeded for that version. A later verification can
sign the same tarball from a different commit.

```sh
set -eu
repo=toiroakr/chisel
version=0.9.5
run=51645361016
commit=52a6eb51a916a6ad5b0acb383cf8960721cdb126
out=$(mktemp -d)
npm pack --ignore-scripts --registry=https://registry.npmjs.org/ \
  --pack-destination "$out" "@toiroakr/chisel@$version"
tarball="$out/toiroakr-chisel-$version.tgz"
gh run download "$run" --repo "$repo" --name "package-sbom-$version" \
  --dir "$out/artifact"
gh attestation verify "$tarball" --repo "$repo" \
  --predicate-type https://spdx.dev/Document/v2.3 \
  --source-ref refs/heads/main --source-digest "$commit" \
  --signer-workflow "$repo/.github/workflows/attest-package-sbom.yml" \
  --deny-self-hosted-runners --format json > "$out/verified.json"
python3 scripts/package-sbom.py verify-predicate --tarball "$tarball" \
  --spdx "$out/artifact/chisel.spdx.json" --verification "$out/verified.json"
```

The final command compares the signed SPDX document with the downloaded JSON.
It checks the sole subject's registry filename and SHA-256, even if npm saved
the tarball under a different local name. It reads the archive without
extracting files to disk and recomputes the root package checksums,
verification code, file entries and containment relationships. The package
name, version and declared license must match the archived manifest.
Each package URL must identify its listed name and version. Each dependency
must have one checksum and may not claim analyzed files. The inventory
excludes snippets and alternate file lists. This check does not reconstruct
the source lock graph or verify the dependency downloads. It expects fresh output
from the successful `gh attestation verify` command. Never use an untrusted
verification JSON file as evidence of signature validity.

The workflow retains the SPDX JSON and npm signature report for 90 days.
Copy the inventory and tarball from `$out` to durable storage to repeat
the comparison after the artifact expires. If the artifact is unavailable, you can still verify
the signed predicate with GitHub CLI while the attestation remains available.
That alone does not compare it with a separately retained inventory.

The SPDX document lists every regular file in the published tarball with
SHA-1/SHA-256, the tarball digest, and the non-dev package entries (including
optional platform packages) of the immutable source tag's lockfile. The lock
entries are **not** a claim that all these dependencies are physically bundled,
installed on every platform, or resolved identically by consumers. File-level
license conclusions are deliberately NOASSERTION where no file-by-file license
determination was made. If npm collapses two distinct non-dev lock paths with the same name and version
into a single SPDX package, the workflow deliberately fails closed and reports
the missing paths instead of attesting incomplete coverage. Upgrade or replace
the inventory generator to preserve those paths before retrying; a matching
name and version alone is not sufficient. Separate native tools downloaded by Chisel need their
own artifact-specific SBOM, license and attestation evidence.
