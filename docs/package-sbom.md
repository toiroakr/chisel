# Published npm package SBOM

The Package SBOM workflow is called after the successful main-branch Release
publishing job has verified the original main package tag, or on a manually requested main-branch run. It verifies an immutable GitHub source
tag and the actual npm registry tarball's integrity, publish attestation and
SLSA provenance before issuing an SPDX attestation for those exact bytes.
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
supplement](../licenses/zig-0.15.2-z3-header-notices.txt), and the [Manyan WASM
observed attribution corpus](../licenses/emscripten-7.0.0-manyan-wasm.txt).
Subsequent releases also require the [Linux Manyan runtime
notices](../licenses/manyan-linux-runtime.txt), bringing the total to 23. Removing any
required file from both the source and tarball fails verification.
The package check does not establish license completeness or change
the separately published executable assets.

After a successful run for your version, download and verify the artifact:

```sh
npm pack --ignore-scripts --registry=https://registry.npmjs.org/ @toiroakr/chisel@0.9.0
# Replace with the reviewed workflow run commit (not necessarily the release tag).
SBOM_COMMIT=REVIEWED_WORKFLOW_COMMIT_SHA
gh attestation verify toiroakr-chisel-0.9.0.tgz \
  --repo toiroakr/chisel \
  --predicate-type https://spdx.dev/Document/v2.3 \
  --source-ref refs/heads/main --source-digest "$SBOM_COMMIT" \
  --signer-workflow toiroakr/chisel/.github/workflows/attest-package-sbom.yml \
  --deny-self-hosted-runners
```

Use your installed version rather than the example version. A recent GitHub CLI
and authenticated GitHub access are required. The signed predicate can be
retrieved with GitHub's artifact attestation APIs; the Actions workflow also
retains the SPDX JSON and npm signature report for 90 days.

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
