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

When versioning is deferred, follow the newest main Release through the
Manyan gate and check that pending notes reach the version PR. If the new
run fails or is cancelled, diagnose it on current main. Restore that run
or land a reviewed correction on main and check its successor. Replaying
a superseded run cannot take over versioning.

A read-only PR inspection error still fails Release. For an already
verified immutable package, the independent Package SBOM job can still
run after a failed preflight or a failed inspection following a successful
Changesets step. Its own tests, tag, npm provenance and signing gates
remain mandatory. A successful SBOM does not resolve a PR inspection error.

## Resolve a reported duplicate

1. Read the failed run's summary. Check the original release PR's merge
   commit and the replacement PR's live head. Verify both PRs belong to
   the release bot and use this repository's version branch and main.
2. Wait until all queued and running Release writers finish. Coordinate a
   quiet window with maintainers and other automations, including merges
   to main and Release reruns. If exclusive access cannot be established,
   keep the PR open. Never disable protection or cancel publication.
3. Compare both commits' parents and complete Git trees again. Check that
   main still contains the merged release, the reported head is unchanged
   and no outstanding change would be discarded. If anything changed,
   leave the PR open and review the current diff.
4. Close a confirmed duplicate without merging. Immediately recheck main,
   the PR head and outstanding notes. If concurrent work was closed,
   restore its review path on current main. Check the release workflow
   on the actual merge commit and verify the published version and SBOM.
   Do not retry the older versioning job to publish the release.

The workflow only reports duplicates. GitHub's PR state update does not
take an expected head SHA, so a branch update between inspection and an
automatic close could otherwise discard a legitimate release PR.

## Pending notes on a release merge

The required changeset job checks the simulated merge for pending notes
on a release PR. Require a single-parent release commit that consumes
notes. Regenerate it through Changesets if the inputs change. Merging
main into the PR would hide the original parent. The check compares
the notes and package.json on the base and the release commit's parent
to detect changes withdrawn on main, even when both branches deleted
the same file. Before merging, also compare current main
with the release PR's parent in case main advanced after that check.
If a stale version PR nevertheless lands with new notes, Changesets can
select version generation or do nothing for empty notes. Before running
Changesets on an unpublished version, require only README.md and
config.json in .changeset. A missing publication of the current main
version also fails post-publication verification. The version script
requires the current package tag to have passed immutable release
verification before it can generate another version.

If this guard stops a release, inspect npm and GitHub for the current
version first. Preserve the unconsumed notes. When the current version
has never been published, separate the pending notes in a reviewed fix
so that the intended version publishes first. Restore the pending notes
after verifying that publication. Resolve any partial publication before
proceeding. Never change the contents of a published version.
