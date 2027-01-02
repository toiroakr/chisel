# Verifying a machine for every value in Lean (`proveMachine(spec, { backend: "lean" })`)

> The comparison with tla-ts below is historical. The current default is Manyan for small finite induction, and Lean for other supported proofs. See [proof backends](proof-backends.md).

Issue #212 asked for what Quint's Veil backend does: an invariant proved for every value of the constants, with the proof checked by Lean, not by enumeration. This page records what the spike found and what the backend claims.

## What it does

`proveMachine(specification, { backend: "lean" })` (and `chisel prove-machine <file> --backend lean [--lean <path>]`, or `$CHISEL_LEAN`) writes each obligation of the induction as a Lean theorem over the machine's schemas, using the translation of `src/lean-prove.ts` (the rule and model trees chisel already reads, with the schemas' promises as hypotheses), runs one `lean` per obligation it can translate (an obligation the translation refuses is `undetermined` without asking Lean), and reads `#print axioms`:

| Obligation | Statement (for every state `s` and command `c` the schemas allow and that keeps every invariant) |
| --- | --- |
| `initial` | every initial state keeps every invariant (an `initialFrom` schema is listed first, its `derive` fields set from the drawn ones, within `domainLimit`; past it the proof is `undetermined`) |
| `state contract` | the next state keeps what the state schema promises (ranges, enum values, `max`, …) |
| `emitted commands` | each emitted command keeps what the command schema promises |
| each invariant | the next state keeps it |
| each transition | `s = next ∨ transition(s, next)` |
| each transition over the records of a field (`each`) | three obligations: the keys are distinct initially, a step keeps them distinct, and (given distinct keys) every pair of records with one key is equal or satisfies the condition |
| each `requires` | the command changes the state only if the precondition holds, and holds only if it changes it (two obligations) |

A command with effects is read since #250: the obligations are stated of every state the effects can end in (all succeeded, each failure, and with `crashes` each effect's state), `state contract` of every state they write. A transition over `each` is the three obligations above, closed with the `key_unique` lemma and `List.mem_map`.

The result is `proved` only when every obligation closes with axioms among `propext`, `Classical.choice`, `Quot.sound` (a `sorryAx`, `Lean.ofReduceBool` or an unreadable axiom list is `undetermined`), `undetermined` with the first obligation that did not close and its reason (the Lean error, `Lean has no translation of …`, or `no lean executable was found`), and `broken` with the trace when `checkMachine` (run first, `search: false` turns it off) finds a violation. The Lean obligations enumerate nothing, except that the `initial` obligation lists the starts of an `initialFrom` schema (within `domainLimit`); the bounded `checkMachine` that runs first for the `broken` answer does, up to its own limits (`search: false` skips it; the CLI always runs it). Nothing is enumerated by the proof itself: a state `int().min(0).max(10_000_000_000_000)` takes 1.6 s.

## Spike: which machines close, and how long

Lean 4.36.0, Apple silicon, obligations run four at a time, wall time of the whole proof (one `lean` start costs about 0.5 s of it). The issue named "five machines from `examples/`"; `examples/` holds two (`open-machine`, `order-machine`), so the rest are the machines of `test/` and small ones written for the spike (`test/lean-machine.test.ts`).

| Machine and property | Lean backend | `proveMachine` (tla-ts) |
| --- | --- | --- |
| `open-machine`, `state >= 0` (open `int`) | proved, 0.6 s | proved, 0.06 s |
| stock counter `int().min(0).max(1e9)` with a guarded increment, `state <= 1e9` | proved, 0.8 s | proved, 0.08 s |
| the same with `max(1e13)`, `state <= 1e13` | proved, 1.6 s | `undetermined`: `TLA+ translation cannot represent the integer 10000000000000: TLC reads integers from -2147483648 to 2147483647` |
| `order-machine`, `received <= ordered` | proved, 1.2 s | proved |
| `order-machine`, transition `received never drops` | proved, 1.4 s | proved, 0.06 s |
| `order-machine`, `requires` of `allocate` and `receive` | proved, 1.7 s (7 obligations) | proved, 0.1 s |
| `order-machine`, `phase != issued or received <= 1` (reachable violation) | `broken`, 3 commands (from `checkMachine`) | `undetermined` |
| stock counter with `<= 10` | `broken`, 11 commands | |
| account `balance: int().min(0)` plus an unbounded deposit, `balance >= 0` | `undetermined`: `state contract` | `undetermined` |

What does not close, and why:

- **An unbounded `int` that a step can grow.** `int()` promises a safe integer (±(2^53 − 1)), and `balance + amount` leaves that range, so the next state breaks its own contract: the obligation `state contract` is `undetermined` and says so. That is a true fact about the machine (chisel throws there), not a limit of Lean; the machine needs a `max` or a guard. Every invariant obligation of the account still closes (it only needs `balance >= 0`).
- **Obligations the translation does not read** are `undetermined` with `Lean has no translation of …`: what `lean-prove.ts` refuses, an effect that is not written out as `effect(...)`, and an `each` the code cannot pair (a key that is not text, an enum or a whole number, a path through an optional or a sum, a record paired by a field), each named in the reason. A record in the state is no longer among them: it is `List (String × V)`, with `hasKey` and `length` read (see the README). This is the class an Apalache backend could be asked about; among the machines above, every obligation the translation read, Lean closed except the true failure below, so the spike does not make the case for a second backend. Where Lean differs from the tla backend is the range: tla-ts reads 32-bit integers only (the `max(1e13)` row), while Lean's `Int` and rationals have no such bound.
- A non-inductive invariant (true in every reachable state but not preserved from every state that satisfies it) is `undetermined` at that invariant, not `broken`: Lean does not return a counterexample. The result carries one found by the bounded checker instead (`induction`): a state that satisfies every invariant, a command, and the state it ends in that breaks the open invariant (`chisel prove-machine` prints it as `counterexample to induction: …`; `examples/non-inductive-machine.spec.ts`). `reached` is `false` when `checkMachine`, which runs first, explored every state and found that state as a settled state of no run, and `"unknown"` when it was cut off or `search: false` skipped it; the state is never claimed reachable here (a reachable one within the searched region would already be `broken` with its trace; beyond a cutoff it may be reachable), and the answer never becomes `proved` or `broken` from it. Either strengthen the invariant with one more `invariant` (the machine then closes) or the machine is wrong. The search enumerates up to `domainLimit` states (default 10000) over the state and command schemas, so a state space past it may yield none, and then the answer is the plain `undetermined` as before.

- **A long update over a list.** Each case of the update is taken apart before the statement is written out, so a case that leaves a field alone closes by the promise it had, and the search meets one case at a time. A machine with 12 commands over a record that may be there, a list of records in it and a history of at most five events closes in about 15 s (10 obligations, Lean 4.37.1, four at a time on four cores), one of them a law comparing a fold over the history, with a fold inside each of its steps, with a fold over the records. `maxHeartbeats` is raised in the source, so `timeoutMs` is what bounds a search.

## What `proved` says

It is the statement of the table, over Lean's `Int` and exact rationals, for states and commands that keep the schemas' promises. As for `proveEquivalent`, a step that throws in chisel (an integer past the safe range inside an expression, a value a bound schema refuses) is outside the claim, except where `state contract` and `emitted commands` rule it out for the result; `-0` is not told from 0; a command's emitted commands are checked against the command schema, not run. `liveness`, `reach`, `terminal`, `interleavings` and `crashes` are not read (as in the tla backend), so `proved` says nothing of them.

## Not done

The optional parts of the issue, a bounded symbolic check of `k` steps for every value (Quint's `--symbolic`) and invariant synthesis (`--synthesize-invariant`), are not implemented: every obligation here is 1-inductive, and a machine that needs a stronger invariant states it (the strengthened invariant is one more `invariant`).
