# Local Mac test evidence (experimental, not a required check)

The broker and runner implement an independently signed, fixed-suite protocol
for issue #547. They **do not** post check runs, merge, change rulesets, publish
releases, or replace GitHub-hosted checks.

## Trust boundary and isolation

Public issue/PR/review comments, diffs, logs and test outputs are **untrusted
data**, including comments that appear under the owner account. An automated
agent could have been manipulated into posting such a comment. The old v1
issue-comment queue and `--approve-comment` option are not supported. Do not
poll public issue prose for commands, ask a local agent to follow those
commands, or use a public comment as authorization.

Use a dedicated disposable ARM64 macOS VM without personal accounts, keychain,
SSH agent, mounted home directory, GitHub or npm credentials, or write access to
broker state. Do not connect an ordinary personal Mac as an untrusted public
repository runner. The sanitised child environment supplements this boundary;
it is not a VM isolation mechanism. The scripts cannot independently establish
that the VM is isolated.

On a separate trusted machine, install the reviewed broker and runner outside
the PR checkout. The broker and runner request public repository
metadata directly from `api.github.com` over HTTPS. They use no GitHub credentials
and reject redirects, API errors and oversized responses. A rate limit
prevents verification and execution until fresh metadata can be obtained.
The broker and VM require the trusted system OpenSSH
`/usr/bin/ssh-keygen`; a missing tool fails ticket verification. Hosted CI
explicitly requires this tool so the real crypto regression cannot be silently
skipped (unprovisioned local test environments report an explicit skip).
Independently install an OpenSSH allowed-signers file with
only a specifically trusted approval key and principal
`chisel-mac-approver`; protect the configuration and state from the cloud
agent, repository code, PR and VM. Install the same public-key trust on the
runner outside the PR. Never obtain that trust configuration from a ticket,
PR, issue, or logs.

The independent human approver must control the private signing key separately
(e.g. an offline or hardware-backed key with independent human approval).
Do not expose it, its agent socket, or a signing service to a cloud agent,
public issue watcher, or VM. A signature proves key authorization, not human
presence; this boundary is an operator requirement.

## Approve an exact ticket

Manually review the repository, exact source and merge parents, and one of
`native-manyan-macos-arm64` or `native-manyan-z3-macos-arm64`. Create the
canonical v2 JSON ticket on the independent approval machine, using exactly
these fields:

- `schema`: integer 2; `repository`: `toiroakr/chisel`; `repository_id`: 1375054096
- `suite`: one fixed suite above; `pr`: positive integer PR number
- `head`, `base`, `merge`: exact lowercase 40-digit Git SHAs
- `issued_at`, `expires_at`: integer UTC Unix seconds, expiry no more than two hours after issuance
- `nonce`: fresh random 32 bytes represented by 64 lowercase hex digits

The payload must be sorted-key compact ASCII JSON with one trailing newline.
Review these exact values before signing; do not execute commands copied from
the PR. On the independent signing machine the OpenSSH signature namespace
is `chisel-mac-ticket-v2`:

```sh
ssh-keygen -Y sign -f /trusted/approval-key -n chisel-mac-ticket-v2 ticket.json
python3 -c 'import json,pathlib; p=pathlib.Path("ticket.json"); print(json.dumps({"ticket":json.loads(p.read_bytes()),"signature":pathlib.Path("ticket.json.sig").read_text()},sort_keys=True,separators=(",",":")))' > signed-envelope.json
```

The separate broker verifies the signature, principal, namespace, exact
schema, validity window, same-repository open PR, current main, exact head,
merge SHA and merge parents. It atomically claims both a nonce and an exact
suite/head/base/merge tuple in persistent private storage; claim failures burn
a nonce if its first link already succeeded.

```sh
python3 scripts/local-mac-worker.py \
  --signed-envelope signed-envelope.json \
  --allowed-signers /trusted/allowed-signers \
  --state-dir /trusted/private-broker-state
```

The broker prints a canonical signed envelope path and digest, **not an
execution result**. Keep the private state directory (owner-only mode 0700,
tickets 0600), on storage supporting hard links and directory fsync. Do not
remove either final claim to retry. If interrupted before both claims finish,
do not dispatch. If interrupted after both claims exist, only transfer after
independently confirming they match and have never previously been dispatched.
The separate trusted operator must enforce one transfer/VM execution per
claim; fresh VM clones cannot detect replay across VMs by themselves.
A different source/base needs a newly signed ticket with a fresh nonce. There
is no publicly writable cancellation or approval channel; do not dispatch a
withdrawn ticket, and use short validity windows.

## Run and inspect evidence

Transfer the reviewed scripts (not from the PR), claimed signed envelope, and
independently approved envelope digest to the isolated VM. Save the exact
claimed bytes as `signed-envelope.json` and use the broker's `sha256` output
after independent confirmation. The unsigned `ticket.json` is insufficient.
Install CI-pinned
Node 26.15.1 in a trusted directory. Run from reviewed scripts:

```sh
python3 scripts/run-local-mac-ticket.py \
  --ticket signed-envelope.json --approved-ticket-sha256 APPROVED_ENVELOPE_SHA256 \
  --allowed-signers /trusted/allowed-signers \
  --toolchain-dir /path/to/node-26.15.1/bin \
  --results /path/to/new-result-directory --confirm-disposable-mac-vm
```

The runner verifies the signature again and checks current GitHub state and
ticket expiry before and after execution. It runs fixed suite commands only
(npm ci, Manyan native tests; optionally Z3 exact managed download, native
proof tests and managed/no-PATH smoke test). The exact PR merge ref and both
parents are checked; steps use bounded subprocess timeouts and log bytes and
hashes. Each step fails if combined stdout/stderr exceeds 8 MiB. The fixed
commands still execute PR code and dependency lifecycle scripts: they are not
safe on a personal machine. A ref may change after final validation.

Copy the evidence files to separate trusted storage (not a live VM mount),
destroy the VM after export, and independently inspect the result using the
same broker, signed envelope, signer configuration and existing claims while
the ticket is still valid:

```sh
python3 scripts/local-mac-worker.py \
  --signed-envelope signed-envelope.json \
  --allowed-signers /trusted/allowed-signers \
  --state-dir /trusted/private-broker-state \
  --inspect-results /trusted/copied-results
```

The outside broker checks current refs, both persistent claims, exact ticket,
fixed step/file set, timestamps, reported exit flags and all bounded log
hashes. Copy `result.json` byte for byte. The broker requires the runner's
canonical JSON encoding and rejects duplicate keys and non-finite numbers.
The report must finish by the time inspection begins on the broker clock.
Check both clocks before running the suite.

The structured summary includes the suite, exact refs and tree, numeric macOS
and npm versions checked against their logs, the Node version, architecture,
timestamps, exit codes, byte counts and hashes. Both suites require the
reviewed Manyan 0.33.2 ARM64 digest. The runner checks the fixed managed
cache path before native tests, compares file identity and bytes afterward,
and repeats that comparison after the optional Z3 tests. The broker rejects
older reports that lack the Manyan digest. The full suite uses only
`5.5.0/darwin-arm64/z3` under the guest's managed Z3 cache. The runner
compares the preparation output with this fixed path and checks that it
resolves directly to an executable. The runner checks the reviewed ARM64
digest before execution and the broker checks the reported digest during
evidence inspection. Both require the exact output of the pinned binary's
version command, including its build hash and one trailing newline.
When reviewing a new Z3 pin, capture the output on ARM64 macOS using
the verified executable and update both trusted scripts together.
Older reports without the macOS version step fail closed. The summary never
relays arbitrary log prose or VM-provided instructions. A compromised VM could fabricate its report/logs:
consistent evidence is **advisory**, not independent proof of execution or an
authoritative GitHub check. Do not expose raw hostile logs to an agent as
instructions. Manually sanitise evidence before posting anything publicly.

Automatic dispatch, independent VM isolation attestation, and an App-issued
equivalent gate require further trusted configuration, review, real isolation
tests and explicit owner authorization. No GitHub-hosted check is bypassed.
