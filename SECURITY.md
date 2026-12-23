# Security policy

## Supported versions

The latest stable Chisel release published to npm is the supported version for
security fixes. Earlier releases may be affected and should be upgraded; there
is no promise of backports or a fixed response deadline. Native solver
components have their own upstream security policies. Check the Chisel release
notes for updates to the exact managed binary pins.

## Reporting vulnerabilities

Use [Report a vulnerability](https://github.com/toiroakr/chisel/security/advisories/new)
for private disclosure if the repository has enabled that feature. If the form
is unavailable, open a public issue asking the maintainer for a private contact
channel, without including vulnerability details, secrets, exploit material,
or affected private data. Do not publish sensitive details in an issue or PR.

Include the affected release and platform, the native solver version if
relevant, reproduction steps and observed impact in the private report.

## Verification

See [security verification](docs/security-verification.md) for the audit scope,
native dependency advisory checks, and consumer verification instructions.
