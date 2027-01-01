# Working on chisel

## Progressive demo

The [hotel reservation demo](../examples/progressive-demo/README.md) runs the complete declaration → generation → human answer → refinement → implementation sequence.

```sh
npm run demo
```

## Publishing

Versions are managed with [Changesets](https://github.com/changesets/changesets): a change that reaches the published package adds a changeset (`npm run changeset`). Before 1.0, a patch is any change that breaks nothing and a minor is a breaking change. On every push to `main`, the `release.yml` workflow opens or updates the `chore: release` pull request while changesets are pending; merging it publishes `@toiroakr/chisel` to npm, running the type check, tests and build through `prepublishOnly`, and creates the GitHub release.

Configure an npm Trusted Publisher for `@toiroakr/chisel` with:

- Provider: GitHub Actions
- Organization or user: `toiroakr`
- Repository: `chisel`
- Workflow filename: `release.yml`
- Environment name: `release`
- Permission: allow publishing

The workflow authenticates with OIDC and publishes provenance; no npm token secret is required.

## CI native coverage

The required `check` workflow always runs its ordinary Node test matrix. Its
native-coverage planner additionally runs the Linux, macOS (ARM64 and Intel),
and Windows native matrix for source, tests, dependencies, build and CI
changes, unknown changes, and every main or manually dispatched run. A PR
limited to the [explicit document allowlist](../.github/scripts/native-plan.mjs),
reviewed notice paths or version-only metadata can omit the
dedicated native jobs; the planner uses the policy from its base commit and
the aggregate check verifies the expected job outcomes. A missing, failed,
or cancelled required job is not a passing check. This optimization does not
replace independent reproducibility, exact-asset execution, licensing or
release-attestation gates.
