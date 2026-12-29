# Native CI coverage

`check` remains the required aggregate status. Every PR still runs the Node
version matrix (typecheck and tests), Changeset validation, and the existing Lean
policy. For native tests, the default is full coverage: Linux x64/ARM64,
macOS x64/ARM64 and Windows x64/ARM64, including both independent Linux
reproductions of Windows Manyan and execution of the exact verified build.
Unix Manyan and Z3 use one job per architecture, with shared checkout and Node
setup; Unix does not depend on the Windows build. Windows retains native
Manyan and the Z3 lifecycle fixture. Main pushes and manual dispatches always
run the full matrix.

A PR can omit the dedicated native platform jobs only if its entire diff consists of reviewed
non-runtime paths: selected existing Markdown documentation, regular changeset
prose, regular license notices, or a version-only change to the matching root
package and lockfile. All publication scripts/workflows and Actions lockfile
changes require full coverage. Added or deleted fixed paths, executable modes,
symlinks, submodules and unknown paths also fail closed. Changes to any dependency (including development
dependencies), source, tests, build scripts, toolchain pins, or unclassified
files run all native jobs. The policy deliberately does not infer independence
between Manyan and SMT: the SMT tests also exercise the Manyan fallback.
Publication-specific validation and release gates are separate and unchanged.

The planner checks the PR merge checkout against its base SHA, using both sides
of renames, and uses the policy already on the base branch. Empty or unavailable
diffs, missing base policy, and invalid package metadata run the full matrix.
The aggregate check accepts native skips only when the successful planner
explicitly says no dedicated native platform jobs are required; failure, cancellation,
unexpected skips and missing outputs fail the check. A policy change itself
requires the full matrix. The regular test matrix and publication validation
are never replaced by this optimization.

Full Unix coverage uses two macOS runner allocations instead of four, reducing
runner contention without removing either solver's tests. Exact savings depend
on queue time; metadata-only PRs avoid the dedicated platform runner allocations,
not the ordinary Node matrix. That matrix still prepares Manyan and executes
its existing native tests; no standard test is disabled.

## macOS native CI recovery

The required `check` still waits for actual native Manyan and Z3 tests on
Apple Silicon (`macos-26`, previously `macos-15`) and Intel (`macos-15-intel`)
whenever the native plan requires them. The ARM job checks both host and Node
architecture. A local advisory result cannot turn a failing check green.

Each PR check cancels its superseded runs. Main pushes and manual runs
use their own groups and complete independently.

**Recover macOS ARM64** is scheduled every 20 minutes. Scheduled runs
can arrive hours apart. Each scan reads the last 12 hours of check runs,
then examines the newest run for each event, branch and commit. It reads
all pages before making any requests to rerun jobs. A changed count,
duplicate ID, incomplete page or more than 1,000 results stops the scan
without a retry. A maintainer can dispatch the same scan on
main. It uses the default branch's script with no PR checkout, build, artifact or comment input. It
checks the workflow ID, current same-repository PR head or main, and exact
attempt. An ARM cancellation with no runner, no steps, at least
14 minutes elapsed and GitHub's hosted runner acquisition failure annotation
matches the roughly 15-minute queue expiries in #583.
The aggregate must have failed. If both macOS jobs have this same evidence,
the scan requests Intel first and reserves a second attempt for ARM64. After
Intel succeeds, GitHub can copy the cancelled ARM64 job into the new attempt
with a new job ID, a null runner and a completion time from the earlier
attempt. The scan can retry this job if the prior attempts lead to evidence
of both expiries and the copied ARM64 result still matches the original.
If Intel expires again before starting, the scan can retry it with the same
evidence and limits. GitHub may report the copied cancellation as the
workflow conclusion even though the aggregate ran and failed. A manually
cancelled workflow, assigned runner on a cancelled job, real test failure,
stale ref or incomplete job list does not qualify.

The script checks ref freshness just before requesting the job and its
dependents, including the aggregate. GitHub's rerun API accepts a job ID,
so the ref can still advance between the preflight check and dispatch.
It serializes all scans and stops at five total attempts including manual reruns.

A dropped connection, timeout, temporary DNS failure or HTTP 502, 503 or
504 can interrupt a read. The scan retries the list or restarts the affected
run inspection after one second, then two seconds. A restarted inspection
checks the original attempt and current ref again. This backoff never
replays a rerun request, even if GitHub drops the response.

A retry request is not success. Inspect the latest original check run and
the recovery summary after each attempt. Failure to dispatch or exhaustion
leaves the original check red. If no scheduled scan runs, inspect the
original run directly.

Use the run ID from the PR or main check URL. The jobs endpoint includes
previous attempts with `filter=all`:

```sh
gh api --paginate "repos/toiroakr/chisel/actions/runs/$RUN_ID/jobs?filter=all&per_page=100" \
  --jq '.jobs[] | select(.name | startswith("Native Manyan and Z3 (macos-")) |
    [.run_attempt,.name,.conclusion,.runner_id,(.steps|length),.created_at,.started_at,.completed_at] | @tsv'
gh run view "$RUN_ID" --repo toiroakr/chisel --exit-status
```

For unassigned jobs count creation to completion as queue time, even if
GitHub populated a start timestamp. For assigned jobs compare creation to
start and start to completion separately. Record the runner label, attempts
and both durations on #583. If the queue stops progressing, check provider
status and capacity before further attempts. When recovery itself fails,
confirm that the ref and attempt are still current and no retry is pending,
then use `gh run rerun "$RUN_ID" --repo toiroakr/chisel --job "$JOB_ID"`
only for the unstarted job within the same budget. Investigate real failures
in their own logs. Verify the final aggregate and both macOS jobs before
merging.
