# Local Mac test evidence (experimental, not a required check)

The broker and runner implement a deliberately limited, pull-based protocol for
issue #547. They **do not** post check runs, merge, change rulesets, publish
releases, or replace GitHub-hosted checks.

## Isolation and approval

Use a dedicated disposable ARM64 macOS VM without personal accounts, keychain,
SSH agent, mounted home directory, GitHub or npm credentials, or write access to
the broker state. Do not connect an ordinary personal Mac directly as an
untrusted public repository runner. Export the result directory and logs safely
for out-of-VM review before destroying the VM after execution. The sanitised
child environment supplements this boundary; it is not a VM isolation mechanism.
The scripts cannot independently establish that the VM is isolated.

On a separate trusted machine, run the broker from a reviewed checkout with
`gh` configured only for read access. Keep a separate broker workspace
and poll the issue for owner requests. Inspect the exact structured request and
explicitly approve its comment ID; the owner API identity alone does not prove
human approval. An approved request may still be superseded or stale.

The issue comment must begin with exactly one structured line (replace all
placeholders with real current values):

```text
<!-- local-mac-worker:v1 type=request suite=native-manyan-macos-arm64 repo=toiroakr/chisel pr=PR_NUMBER head=HEAD_SHA base=BASE_SHA merge=MERGE_SHA -->
```

The combined suite is `native-manyan-z3-macos-arm64`. An unedited owner comment
beginning with `<!-- local-mac-worker:v1 type=superseded ref=COMMENT_ID -->`
withdraws a queued request. The human operator must separately approve the
comment even when an automation posted it under the owner identity.

```sh
python3 scripts/local-mac-worker.py \
  --approve-comment APPROVED_COMMENT_ID \
  --state-dir "$HOME/.local/state/chisel-mac-worker"
```

The broker verifies the queue issue, unedited owner comment, same-repository PR,
open state, base main, exact head/merge SHA and merge parents. It refuses a
superseded request and atomically claims a suite/head/base/merge tuple once.
It prints a canonical ticket path and SHA-256, **not an execution result**.
Keep the private state directory (owner-only mode 0700, tickets 0600); do not
remove a lease to force retries. A staged dot-file left by abrupt interruption
before the atomic link is not a claim; after ensuring the broker is stopped,
the operator may remove only that abandoned temporary file. If a final ticket
exists but the broker did not print it before interruption, it contains the
complete fsynced ticket: compare it against the original approved request and
revalidate remote state, and only transfer it after independently confirming
it was never previously transferred/executed. Never delete a final lease to
reissue the same tuple.
A new request for changed source/base requires renewed approval. The broker
only understands the structured first line and ignores all prose.

Transfer the reviewed runner scripts and the ticket to the isolated VM, then
independently compare the approved ticket SHA. Install the CI-pinned Node
26.15.0 in a trusted directory. Run from the reviewed scripts, not from the PR:

```sh
python3 scripts/run-local-mac-ticket.py \
  --ticket ticket.json --approved-ticket-sha256 APPROVED_TICKET_SHA256 \
  --toolchain-dir /path/to/node-26.15.0/bin \
  --results /path/to/new-result-directory --confirm-disposable-mac-vm
```

This runs fixed suite commands only (npm ci, Manyan native tests; optionally
Z3 exact managed download, native proof tests and the managed/no-PATH smoke
test). It validates public GitHub state before and after execution, fetches only
the exact PR merge ref, checks both parents, uses bounded subprocess timeouts,
and records actual exit codes, UTC timestamps, bounded log bytes/hashes and tree SHA.
Each step is killed and fails if combined stdout/stderr exceeds 8 MiB.
No repository command is taken from a comment. The fixed commands still execute
PR code and dependency lifecycle scripts: they are not safe on a personal
machine. VM-produced reports are not independent proof against malicious PR
code. They are advisory only, and must not become required checks in this form.
A ref change detected by revalidation, missing evidence, or a failed command
cannot yield a passed result. A ref can change immediately after the final
check; the result consumer must reacquire current head, base and merge state
before using the advisory evidence.

Review and sanitise the evidence outside the disposable VM before posting it
as a normal issue comment. The runner does not receive the token for posting.
Never publish personal file paths or credentials from logs. A result is
advisory evidence; GitHub Actions remains required. macOS versions that differ
from the hosted runner must be reported rather than called identical.

Automatic polling/approval and an App-issued equivalent gate are future
steps requiring explicit trusted configuration, review and real VM test
evidence. The current broker intentionally requires local approval on every
ticket, does not implement a write-capable service, and cannot perform a Mac
test in a cloud Linux environment.
