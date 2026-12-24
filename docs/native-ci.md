# macOS native CI recovery

The required `check` still waits for actual native Manyan and Z3 tests on
Apple Silicon (`macos-26`, previously `macos-15`) and Intel (`macos-15-intel`)
whenever the native plan requires them. The ARM job checks both host and Node
architecture. A local advisory result cannot turn a failing check green.

Every 20 minutes, **Recover macOS ARM64** scans the latest 100 check runs
created in the last four hours, newest first. It ignores earlier runs on
the same event, branch and commit. Scheduling delays and high volume can
leave runs outside the window. A maintainer can dispatch the same scan on
main. It uses the default branch's script with no PR checkout, build, artifact or comment input. It
checks the workflow ID, current same-repository PR head or main, and exact
attempt. An isolated ARM cancellation with no runner, no steps and at least
14 minutes elapsed matches the roughly 15-minute queue expiries in #583.
The aggregate must have failed. A cancelled workflow, assigned runner, real
test failure, stale ref or incomplete job list does not qualify.

The script requests just that job and its dependents, including the aggregate.
It serializes all scans and stops at five total attempts including manual reruns.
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
