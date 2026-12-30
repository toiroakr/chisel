# Verify native solver artifacts and retain offline evidence

> The Windows Manyan sections are about the executables in the
> `manyan-v0.33.2-zig.2` release, which earlier versions of Chisel download.
> Chisel now takes the author's official wheel from PyPI, whose size and
> SHA-256 are pinned in [`src/manyan-download.ts`](../src/manyan-download.ts),
> and no longer builds, signs or publishes its own. The workflows, scripts and
> pins named here are at commit `c7b514462c0414d47abfc3452768d9f121af8f4b`.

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
SBOM.

## Online: exact Windows Manyan release

With a recent authenticated GitHub CLI, use a clean directory. The following
is a historical x64 example for the published `manyan-v0.33.2-zig.2` tag.
Chisel 0.9.0 through 0.9.36 all pin that tag with the same digests. For
ARM64, obtain the asset name, size and SHA-256 from the reviewed
[`src/manyan-windows.json`](https://github.com/toiroakr/chisel/blob/c7b514462c0414d47abfc3452768d9f121af8f4b/src/manyan-windows.json).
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
set -eu
repo=toiroakr/chisel
asset=manyan-0.33.2-windows-x86_64.exe
sbom_commit=REPLACE_WITH_REVIEWED_SUCCESSFUL_SBOM_RUN_COMMIT
case "$sbom_commit" in
  *[!0-9a-f]*|'') echo "Use the reviewed SBOM commit SHA" >&2; exit 1 ;;
esac
[ "${#sbom_commit}" -eq 40 ] || { echo "Expected a full commit SHA" >&2; exit 1; }
gh attestation verify "$asset" --repo "$repo" \
  --predicate-type https://spdx.dev/Document/v2.3 \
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

For a Chisel version that downloads this release, keep all twelve files listed in
[`src/manyan-notices.json`](https://github.com/toiroakr/chisel/blob/c7b514462c0414d47abfc3452768d9f121af8f4b/src/manyan-notices.json) beside `manyan.exe`.
Under `CHISEL_MANYAN_CACHE`, the directory is
`<releaseTag>/windows-<arch>` (`x64` or `arm64`). These supplemental
notices come from the matching Chisel package, including its header
attributions, musl math source notices, LLVM compiler-rt notices and MinGW references.

When preparing an older verified cache, Chisel can restore missing notices
offline on a writable filesystem with hard links. A conflicting notice or
symlink fails verification. Stop Chisel, check the packaged file against
the recorded size and SHA-256, then copy it under its listed `cacheName`
and keep the verified executable. For read-only media, prepare and verify
the complete directory before transfer. If managed preparation fails,
Chisel warns and falls back to WASM. An explicit `CHISEL_MANYAN`
executable path bypasses managed preparation and is user-maintained.

For cryptographic artifact verification without network access, first
download the signed bundles on the connected system and save the current
trusted root from GitHub CLI. Keep the bundles for each predicate type
separately (the CLI writes a digest-named JSONL file; move it to the
appropriate evidence directory before downloading another type).

```sh
set -eu
repo=toiroakr/chisel
asset=manyan-0.33.2-windows-x86_64.exe
gh attestation trusted-root > trusted_root.jsonl
gh attestation download "$asset" --repo "$repo" \
  --predicate-type https://spdx.dev/Document/v2.3
```

Record the exact bundle filename printed by the CLI, retain it with
the artifact and trusted root, and transfer this evidence securely.
On the offline system, start a fresh shell in the transferred directory.
Use the reviewed full commit SHA from the successful main SBOM run.
Set `bundle` to the saved SPDX bundle filename. The x64 example below
uses the same published asset as the online check. For ARM64 use the
reviewed ARM64 name and its matching bundle.

```sh
set -eu
repo=toiroakr/chisel
asset=manyan-0.33.2-windows-x86_64.exe
sbom_commit=REPLACE_WITH_REVIEWED_SUCCESSFUL_SBOM_RUN_COMMIT
case "$sbom_commit" in
  *[!0-9a-f]*|'') echo "Use the reviewed SBOM commit SHA" >&2; exit 1 ;;
esac
[ "${#sbom_commit}" -eq 40 ] || { echo "Expected a full commit SHA" >&2; exit 1; }
bundle=PATH_TO_SAVED_BUNDLE.jsonl
gh attestation verify "$asset" --repo "$repo" \
  --predicate-type https://spdx.dev/Document/v2.3 \
  --source-ref refs/heads/main --source-digest "$sbom_commit" \
  --signer-workflow "$repo/.github/workflows/publish-manyan-windows.yml" \
  --deny-self-hosted-runners \
  --bundle "$bundle" \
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

## Candidate-only header evidence

The read-only Windows Manyan header-audit workflow builds the exact pinned
Zig 0.17.1 executables and checks the binary hashes and PE imports. In the
same pinned source directory, it subsequently runs a separate preprocessor
dependency pass for each of the two translation units using the original
compile flags (not the link-only flags). It checks project dependency hashes,
requires other paths to resolve inside the installed toolchain, and preserves
each raw dependency rule, stderr, full file SHA-256 inventory and conservatively
matched notice comments. This is a preprocessor observation, not a record
of retained header expressions or an exhaustive compiler-runtime source
closure. The audit makes no release writes or signatures. A new immutable
notice-complete tag must be separately reviewed; do not replace the six
historical immutable assets, and do not switch the managed pin before
verification of the actual new published bytes, complete notices and attestations.


The original read-only run [51426016161](https://github.com/toiroakr/chisel/actions/runs/51426016161)
passed both architectures with the historical executable SHA-256 pins.
Downloaded ZIP hashes matched the Actions metadata: x64 artifact 17701033274
(`837005e653c1f7020fd0d1184c9a0d84f478ba8350bd24f55f2674371d1a9639`),
ARM64 artifact 17701243037
(`e738657e58be6f04062c7c56c754453ad4aba6f4b55dd21fe9bdba126ab9376d`).
The x64 observation contains 274 distinct toolchain paths and 160 matched
comment blocks; ARM64 contains 148 paths and 34 blocks. All 148 common paths
have identical bytes and hashes. The two translation-unit maps (including
project/file hashes and notice observations) are now fingerprint-pinned;
new observations must match or retain the changed raw evidence and fail.

Both architectures observed the historical GCC-derived MinGW stdarg header
and LLVM stdarg headers; observing them does not show which inline code
survives or establish applicability of a GCC-specific exception to Clang.
They also observed MinGW pthread compatibility headers with MinGW and
Lockless Inc. attribution text, and ReactOS/Wine public-domain markings.
Those require separate notice/retention review even though the link trace
did not select a winpthreads archive member. Do not treat an observed header
as proof that the whole file was linked, or an absent archive member as proof
that no header content was retained. The header fingerprint is not legal clearance.

The checked-in [observed comment index](../licenses/zig-0.17.1-manyan-headers.txt)
retains the exact matched comment blocks and every architecture, translation-unit
and toolchain-relative path association from the reviewed observations. The
read-only PR comparison checks the index against both architectures. The
publication comparison checks it against both matching independent replicas
before native execution and signing. The index is audit evidence,
not a replacement for source files, applicable full license texts, or the
separate redistribution review; it is not an additional historical release
asset and does not change the downloader pins.


Each CI replica records one random execution identifier across both architectures
along with its matrix label, workflow run, attempt and source commit. The signed
inventory records both identities. The check rejects copied evidence, swapped
labels, mixed architectures and foreign runs or attempts. When rerunning
the SBOM job, rerun the full workflow so both build replicas come from
that same attempt. These records detect assembly mistakes and depend on the
integrity of the build workflow. Failed header diagnostics are retained for
seven days in separate per-replica, per-attempt artifacts.

### Retrieve evidence from a specific publication attempt

Record the successful publication workflow run ID, its attempt number N and
its full source commit. Select that attempt in the Actions job history and
check that both builds, comparison, native tests and attestation succeeded.
Download `manyan-native-sbom-attempt-N` from that run for the two SPDX
documents and verification results. The corresponding build inputs are
`manyan-publication-{a,b}-attempt-N`, `manyan-link-evidence-{a,b}-attempt-N`
and `manyan-header-evidence-{a,b}-attempt-N` (one per replica). The comparison
also saves `manyan-publication-candidate-attempt-N`,
`manyan-validated-sbom-attempt-N` and `manyan-header-supplement-attempt-N`.
Check both identities embedded in the verified SPDX document against that
run, attempt and commit. Archive the evidence before the 90-day retention
period expires. A later attempt of the same run uses separate artifacts.

After a successful `gh attestation verify` with the expected signer, source
commit and SPDX predicate type, save its fresh `--format json` output.
From the matching source checkout, run
`python3 scripts/manyan-native-sbom.py verify-predicate --binary "$exe" --spdx "$spdx" --verification "$report"`.
The command compares the signed predicate with the supplied document. It
derives the expected subject name from the pinned binary size and SHA-256,
so the local filename can differ. It checks the SPDX root package, executable
file, checksums, verification code and containment. The command itself
does not authenticate a saved report or establish redistribution rights.

### Windows cache notice inventory

The SPDX document comment carries `cacheNotices` in its audit evidence.
It identifies the managed release tag and the twelve files Chisel installs
beside the Windows executable. Each row includes the source path in the
npm package, the cache filename, the size and the SHA-256 of the exact bytes.
The executable remains the only file described as part of the binary package.

To check a new predicate, verify the signature and subject first. Compare
`cacheNotices.releaseTag` with `src/manyan-windows.json` and the ordered
`windows` rows with `src/manyan-notices.json` at the signing revision.
Encode the rows as compact JSON arrays of `[source, cacheName, size, sha256]`
in that order. The SHA-256 of the UTF-8 outer array must equal
`cacheNotices.inventorySha256` and the Windows Manyan inventory pin in
`src/native-notices.ts`. Check each file in the matching npm package
and cache against its size and digest.

Older attestations omit this field. It does not add files to the historical
immutable release or establish that all redistribution requirements are met.

### Supplemental header notices for review

The standalone header audit produces `manyan-header-supplement` and the
publication comparison produces `manyan-header-supplement-attempt-N`. Compare the SHA-256 of
`manyan-header-notices.txt` with `headerSupplement.sha256` in the verified
SPDX comment. Both architectures reference the same file. It includes
the pinned MinGW-w64 COPYING text, the referenced upstream DISCLAIMER,
DISCLAIMER.PD and AUTHORS (exact shared v13.0.0/v14.0.0 source texts),
the Apache 2.0 and LLVM exception
text from the repository's LLVM license copy, and the full observed
index with all 160 comment blocks and source paths. The index preserves
the original Lockless Inc. wording in pthread_compat.h, the MinGW-w64
grants, and the ReactOS, Wine and Danny Smith credits.

This candidate supplements the solver, selected runtime and toolchain
notices. It does not establish which header expressions survived compilation
or whether an exception applies. It leaves the historical release untouched
and the new-tag publication block in place.

### Candidate-only stdarg counterfactual

The PR/manual-only header audit also compares independent, clean, full
baseline and single-header replacement builds on both Windows target
architectures. The production pinned wheel and builder remain unchanged.
A disposable Linux x64 Zig 0.17.1 venv replaces the exact reviewed Windows
`stdarg.h` with the already bundled LLVM `stdarg.h` for the
header-only and combined builds, validates the whole library file inventory and restores the
original bytes. The strict binary-cache parser binds evidence to the
reviewed cache source and exact Windows header path, size, digest and
observed manifest count.

The audit compares all 467 x64 or 415 ARM64 cache manifests with
[run 51514614137](https://github.com/toiroakr/chisel/actions/runs/51514614137)
and [run 51521027733](https://github.com/toiroakr/chisel/actions/runs/51521027733).
For each architecture, `original` and `llvm-header` must match the same
`compilationInputsSha256`.
The digest includes the cache label, first record, sorted remaining records
and multiplicities. Each record contributes its path, size, Zig digest and
prefix flags. The comparison strips the common temporary directory from
the four Manyan sources and restores the original size and digest only
for the verified Windows header. The other inputs must match, including
those in manifests that never reference this header.

A third build restores the original Windows header and
[reduces the runtime header dependencies](manyan-windows-link-audit.md#reducing-the-windows-headers-used-by-the-selected-runtime).
Its `lean-runtime` observation has a separate `compilationInputsSha256`
per architecture because ten source files and their dependencies change.
A fourth build applies the LLVM header replacement to those ten modified
sources in the same toolchain. Its normalized digest must match
`lean-runtime`. Compare the MinGW and startup object hashes in all
three variants with the original build.

Actions retains the raw manifests and logs as advisory artifacts and
discards the variant executables. The experiment fails if
any build differs from the historical executable. Identical output
does not establish a license exception, complete attribution, or
permission to distribute; the #543 release gate remains in force.
