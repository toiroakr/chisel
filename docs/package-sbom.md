# Published npm package SBOM

The Package SBOM workflow is called after the successful main-branch Release
publishing job or on a manually requested main-branch run. It verifies an immutable GitHub source
tag and the actual npm registry tarball's integrity, publish attestation and
SLSA provenance before issuing an SPDX attestation for those exact bytes.
It checks the issued SBOM attestation before reporting success. Attestations
are stored separately by GitHub; this workflow has no release-write or
npm-publish permission and does not change immutable release assets.

After a successful run for your version, download and verify the artifact:

```sh
npm pack --ignore-scripts @toiroakr/chisel@0.9.0
gh attestation verify toiroakr-chisel-0.9.0.tgz \
  --repo toiroakr/chisel \
  --predicate-type https://spdx.dev/Document \
  --source-ref refs/heads/main \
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
determination was made. Separate native tools downloaded by Chisel need their
own artifact-specific SBOM, license and attestation evidence.
