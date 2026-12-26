# Check release access before publishing

After changing the GitHub App or its installation, run [Verify release access](https://github.com/toiroakr/chisel/actions/workflows/verify-release-access.yml) on `main`. Use the run for the intended main commit. This manual check uses the `release` environment without checking out code or requesting publication, OIDC, or attestation permissions.

The workflow requests a token scoped to this repository with read-only Administration access. It then reads the [immutable releases setting](https://docs.github.com/en/rest/repos/repos#check-if-immutable-releases-are-enabled-for-a-repository). Only a successful response containing the boolean `enabled: true` passes.

- If token creation fails, check the App credentials in the release environment and verify that the installation has accepted the requested permission. Review which repositories the installation covers before changing shared App permissions. Restricting a workflow token to one repository does not narrow the installation.
- If the API call fails, check repository access and the immutable releases setting. A missing or inaccessible setting is a failure. An older immutable release cannot establish the current setting.

This check cannot publish a release or validate write access. Each publication still has to pass the release workflow's live checks.

## Recover a Windows Manyan download failure

The publisher downloads each existing release asset into a fresh directory.
For HTTP 500, 502, 503 or 504 it retries the download after one second and
then two seconds. It checks the downloaded bytes before proceeding. A digest
or notice mismatch stops verification immediately.

If the download still fails, check that the same immutable asset is readable
and matches the candidate before rerunning the entire Release workflow.
The Windows jobs look up artifacts by run attempt. Rerunning just the failed
job leaves the new attempt without its build artifacts. Keep the attempts
separate so the attestations refer to the builds that were actually verified.
