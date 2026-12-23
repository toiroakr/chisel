# Observed upstream Unix solver SBOMs

The managed Unix solvers are downloaded from upstream, not built or
redistributed by Chisel. The dedicated workflow observes each of the
Linux/macOS x64/ARM64 Manyan and Z3 executable bytes through the existing
checksum-verifying downloaders. It records the upstream archive identity,
executable SHA-256, known notice digest, and the dynamic library and loader
names from the ELF64 or Mach-O64 executable. These libraries are external;
the workflow does not package or establish their installed versions.

PRs run read-only observation and tests. Main additionally uses GitHub
artifact attestations to sign each exact executable's SPDX 2.3 predicate
and verifies the hosted workflow identity, exact source SHA, subject SHA
and generated predicate. Only SPDX and verification evidence are uploaded
as per-run Actions artifacts, never the executable bytes. Neither the
upstream releases nor Chisel's immutable release assets are modified.
A future upstream solver version needs a reviewed notice/source update.

This is an observed inventory, not the original upstream build's SLSA
provenance, an inventory of every statically linked or inlined component,
or legal clearance. Source-specific attribution and binary redistribution
review remain tracked by #543. Windows Manyan/Z3 have separate audited
build, native test, immutable publication and attestation gates.
