# Concurrent changes to a release PR

Main releases run serially. An older job can reach the Changesets step
after the version PR it would generate has already merged. If the current
package has an immutable release and the checkout has changeset notes,
the workflow checks main before running Changesets. A newer main takes
over versioning. The older job still checks the published package. New
package publication does not use this skip condition.

Main can advance during version generation or the subsequent GitHub write.
The version script checks main again after generating metadata. The workflow
also checks after a PR update. If main advanced during the write, inspect the
reported PR before merging. A failed release run is not a publication receipt.

## Resolve a reported duplicate

1. Read the failed run's summary. Check the original release PR's merge
   commit and the replacement PR's live head. Verify both PRs belong to
   the release bot and use this repository's version branch and main.
2. Compare both commits' parents and complete Git trees again. Check that
   main still contains the merged release, the reported head is unchanged
   and no outstanding change would be discarded. If anything changed,
   leave the PR open and review the current diff.
3. Close a confirmed duplicate without merging. Check the release workflow
   on the actual merge commit and verify the published version and SBOM.
   Do not retry the older versioning job to publish the release.

The workflow only reports duplicates. GitHub's PR state update does not
take an expected head SHA, so a branch update between inspection and an
automatic close could otherwise discard a legitimate release PR.
