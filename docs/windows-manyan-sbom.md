# Verify native solver artifacts and retain offline evidence

## What a successful verification means

Keep the exact Chisel version (or reviewed source commit), its downloader
pins, and the solver version/platform/architecture together. A matching
SHA-256 establishes byte identity, not who built the artifact. A GitHub
release attestation binds a published release and its assets; SLSA build
provenance identifies a build workflow; an SPDX attestation is a signed
inventory claim about particular bytes. None by itself establishes that an
artifact is free of vulnerabilities or that every redistribution notice is covered.

For Windows Manyan, the existing immutable release has already undergone
independent byte reproduction and native execution. See the [notice audit
issue](https://github.com/toiroakr/chisel/issues/543) for unresolved attribution
constraints. Do not modify that release or infer license clearance from the
new SBOM. New tags remain blocked until the separate notice review succeeds.

## Online: exact Windows Manyan release

With a recent authenticated GitHub CLI, use a clean directory. The following
is a historical x64 example for the published `manyan-v0.33.2-zig.2` tag.
For another Chisel version or ARM64, obtain the asset name, release tag,
size and SHA-256 from that version's reviewed
[`src/manyan-windows.json`](../src/manyan-windows.json).
Do not substitute the latest release or an experimental executable.

```sh
set -eu
repo=toiroakr/chisel
tag=manyan-v0.33.2-zig.2
asset=manyan-0.33.2-windows-x86_64.exe
gh release download "$tag" --repo "$repo" --pattern "$asset"
node --input-type=module -e '
  import { readFileSync } from "node:fs";
  import { createHash } from "node:crypto";
  const b = readFileSync(process.argv[1]);
  if (b.length !== 1701888 ||
      createHash("sha256").update(b).digest("hex") !==
        "6886ad7067e68249eb80eafc53c2e907fa679c1ab80105264f68c26ed3a170ee")
    throw new Error("Unexpected Manyan x64 bytes");
' "$asset"
gh release verify "$tag" --repo "$repo"
gh release verify-asset "$tag" "$asset" --repo "$repo"
# Historical independent build-provenance verification run 51364297407:
build_commit=c6afdcdd46f53bacdfb49941031461edc4fa5536
gh attestation verify "$asset" --repo "$repo" \
  --predicate-type https://slsa.dev/provenance/v1 \
  --source-ref refs/heads/main --source-digest "$build_commit" \
  --signer-workflow "$repo/.github/workflows/publish-manyan-windows.yml" \
  --deny-self-hosted-runners
```

The release tag's historical source commit and the commit of a later
byte-identical reproduction are different identities. Review the actual
successful workflow before selecting a build or SBOM source commit; do not
use a mutable branch name as the only source identity.

After a successful main SBOM workflow run, select that run's exact commit
and verify its signed SPDX predicate separately:

```sh
sbom_commit=REPLACE_WITH_REVIEWED_SUCCESSFUL_SBOM_RUN_COMMIT
gh attestation verify "$asset" --repo "$repo" \
  --predicate-type https://spdx.dev/Document \
  --source-ref refs/heads/main --source-digest "$sbom_commit" \
  --signer-workflow "$repo/.github/workflows/publish-manyan-windows.yml" \
  --deny-self-hosted-runners --format json > verified-spdx.json
```

The verifier returns the actual authenticated predicate; compare it with
the SPDX document from that run, not merely the predicate type. Per-run
evidence is retained for 90 days; use the signed predicate and retain
the bundle rather than relying on temporary CI artifacts indefinitely.
The observed static-link/CRT and external system DLL inventory is scoped
by the audit; it is not a complete header inventory.

## Offline preparation

There is no automatic signature lookup while offline. The managed
downloaders check their embedded SHA-256 pins; this is not an automatic
Sigstore or release-attestation verification. First prepare the exact
version and architecture on a trusted connected system. Preserve the
verified cache directory (including notices), npm package and dependencies
needed for the intended offline use, and the reviewed pins. Test that
setup offline before relying on it. An absent or corrupt cache may require
a network download; stop and recover it from trusted pinned bytes rather
than weakening checks. Explicit Z3 overrides and executables found on
PATH are user-managed, not established by Chisel's managed-download pins.

For cryptographic artifact verification without network access, first
download the signed bundles on the connected system and save the current
trusted root from GitHub CLI. Keep the bundles for each predicate type
separately (the CLI writes a digest-named JSONL file; move it to the
appropriate evidence directory before downloading another type).
```sh
gh attestation trusted-root > trusted_root.jsonl
gh attestation download "$asset" --repo "$repo" \
  --predicate-type https://spdx.dev/Document
```

Record the exact bundle filename printed by the CLI, retain it with
the artifact and trusted root, and transfer this evidence securely.
On the offline system, repeat the exact same workflow/source/predicate
constraints and use the local files (replace the placeholder):
```sh
gh attestation verify "$asset" --repo "$repo" \
  --predicate-type https://spdx.dev/Document \
  --source-ref refs/heads/main --source-digest "$sbom_commit" \
  --signer-workflow "$repo/.github/workflows/publish-manyan-windows.yml" \
  --deny-self-hosted-runners \
  --bundle PATH_TO_SAVED_BUNDLE.jsonl \
  --custom-trusted-root trusted_root.jsonl
```

This verifies the saved artifact attestation, not the current state of
a GitHub release or repository ownership. Verify the live release and
assets online before transfer, and refresh trusted roots and evidence when
reconnecting. Never treat a saved command transcript, unsigned SPDX JSON
or missing signature as a successful cryptographic verification.

CLI reference: [release verify](https://cli.github.com/manual/gh_release_verify),
[verify-asset](https://cli.github.com/manual/gh_release_verify-asset),
[attestation verify](https://cli.github.com/manual/gh_attestation_verify),
[bundle download](https://cli.github.com/manual/gh_attestation_download),
[trusted-root](https://cli.github.com/manual/gh_attestation_trusted-root).
