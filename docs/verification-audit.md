# Machine verification audit

The TypeScript machine is the source of the update. A specification adds laws to it. A useful check has to distinguish three failures. The declared plan can be invalid, the model can violate a law, or the translation can change a result. A fourth failure happens when an exported trace exercises a different command.

## Findings and regression cases

| Priority | Reproduction | Result after the change |
| --- | --- | --- |
| P0 | Force the second buyer to wait until the first finishes. The last-unit race disappears while the original six state and command pairs still agree. | Exercise the emitted `Next` with labeled actions. Missing or extra choices cause a mismatch. An unexpected dependency on another copy’s status prevents validation. |
| P0 | Drop one initial state, substitute another, or start with a nonzero depth. | Run the emitted `Init` with a stuttering action. Check membership and cardinality against all distinct starts, even when the step validation samples. |
| P0 | Swap the generated modules of the same effectful machine with and without `crashes`. Previously both could be reported as `held`. | Compare the entire `Outcomes` set on each selected valid plan. Missing and extra branches both produce a `mismatch`. |
| P0 | An effect writes `{ n: 1 }` and declares `{ n: 2 }` on failure, with `n` restricted to 0 or 1. The interleaving checker accepted the plan even though the runtime refused it. | Execution and both interleaving checkers reject the plan before a write. TLA+ checks the failure state even on a successful path. |
| P0 | Change `Transition0` or `Req0` in the translated order example to `FALSE`. Validation previously agreed on all 20 state and command pairs. | Validation reports `mismatch` before exploration. A separate test weakens a broken transition to `TRUE`. |
| P0 | Change the guard of `Req0` so only the first command is checked. A queued command can now violate the precondition silently. | Bind only the test for depth zero. An unexpected dependence on command depth prevents validation. |
| P0 | `idle` and `issue({ n: 1 })` both leave the state alone. Only the latter violates its precondition. ITF replay chose `idle`. | The TLA+ trace retains `last`. Replay checks the whole command and preserves the argument in `mbt::nondetPicks`. Ambiguous legacy traces with preconditions are refused. |
| P1 | Replace a negated goal with `TRUE` or weaken the terminal predicate. Neither was compared with TypeScript. | Check the positive goal and the terminal predicate on the validation walk. If a later state omits a field, keep a witness only when the native evaluator can replay its trace and confirm the goal. |
| P1 | Flip `hasWrites` while `writes` is empty. Comparing only the list conflated an explicit empty write set with inferred writes. | Compare the flag and list separately. |
| P1 | With two states, two commands and a budget of two, a stride of two always tested the first command. | Distribute the pairs across states and cycle through commands. The report still says `sampled`. |

The deliberate mutations above test the validator. They do not imply the unmodified compiler emitted those constants. See [law tests](../test/tla-laws.test.ts) and [ITF replay tests](../test/tla-itf.test.ts).

## What the evidence establishes

- **Executable model.** Following [Souther's checked construction of domain values](https://github.com/souther-lang/souther), a plan is accepted as a whole. The same parser validates successful writes and recovery states before either runner uses them.
- **Finite checks.** [TLA+ invariance](https://lamport.azurewebsites.net/tla/high-level-view.html) provides a way to look for witnesses by checking the negation of a goal. A translation mismatch invalidates the verdict. A law that fails under both readings is a model counterexample.
- **Reachability.** [Lean proofs](../lean/ChiselTla/Reach.lean) relate command boundaries in the two formal models. `creached_sound` requires accepted plans and well-typed reachable configurations. `cunreached_sound` requires complete translation of reachable steps and a defined, true negated goal at every translated configuration. Both use the same command budget. [The trust boundary](../lean/TRUSTED.md) includes the handwritten runtime semantics, the printer and the checker.
- **Concurrent schedules.** [Lean](../lean/ChiselTla/Schedule.lean) proves equality of finite schedules and weakly fair timelines for an arbitrary finite copy list under [explicit hypotheses](../lean/README.md). Both models take at most `copies × maxCommands × (1 + longest declared plan)` real steps if those hypotheses hold. Idle ticks are unrestricted. A maximal schedule can deadlock under these premises alone. [Completion](../lean/ChiselTla/Completion.lean) adds a finite command check and domain assumptions. For each listed start, a common fair timeline exists and every fair timeline settles all copies. Guarded copies may refuse. With the stricter unguarded check every copy finishes. [Deterministic replay](../lean/ChiselTla/InterleaveReplay.lean) agrees with legal Lean runs and is tested against the native explorer on a [two-copy fixture](../lean/conformance/interleavings.ts). A [finite closure check](../lean/ChiselTla/InterleaveClosure.lean) proves target safety from domain and command budget checks. The Lean fixture satisfies all completion premises for any finite number of copies of its plan command. The [runtime graph check](../src/tla-validate.ts) compares one supplied instance and does not discharge the Lean premises.
- **Replay.** [Quint's trace metadata](https://github.com/quint-co/quint/blob/main/skills/quint-lang/guidelines/simulations.md) distinguishes an action from its choices. Matching only the state and queue can preserve the path but lose the input that caused a violation.

## Additional checks and their limits

- [Control tests](../test/tla-control.test.ts) run the actual `Next` once and check both the set of allowed successors and its cardinality. Reversing queue order, losing a successor at the command limit or retaining a queue on death fails these tests. Per-machine translation validation checks `Init` and `Outcomes`. Arbitrary scheduling, `Stuck` and `Quiet` remain outside that comparison.
- For enumerable commands the interleaving validator runs `Next` with `Begin(p)` and `Run(p)` replaced by actions that record the copy index and action kind. It checks that the set has exactly two choices per copy and no other choices. This tests the scheduler with all actions enabled.
- The native concurrent walk records every initial configuration and every edge, including edges to previously visited configurations. The validator runs the real `Init` and `Next` with an extra predecessor index. Each projected successor must match a native target of that predecessor, and the distinct edge count must agree. This catches a disabled action even if another schedule reaches its target. The projection keeps shared and previous state, version, ordered queues, statuses, command counts, running plans, read versions, observed states, emitted commands and the truth of transition predicates. Inactive scratch fields and the path to a configuration are ignored.
- The comparison covers fixed input copies and starts. If the command domain cannot be enumerated, validation compares just the fixed graph and its laws and reports `sampled` with zero independent pairs. It assumes the generated actions do not consult inactive scratch fields. It does not prove fairness, unbounded concurrency or equivalence to an external scheduler. Validation is sampled when the native walk stops early, exceeds `validationLimit` configurations or needs more than 2,000,000 characters of configuration data. In those cases the graph comparison is skipped and a successful TLC run yields `undetermined`. An incomplete pair sample can still accompany a complete graph comparison.
- The concurrent fixture compares `Run` with the native `written` function over 6 observed states × 6 current states × 6 proposed states × 5 write selections. Separate tests cover stale guarded writes, field removal, explicit overwrites and the previous effect of a multistep plan.
- Lean reads back and evaluates goals and terminal conditions for the generated modules. [PredicateMeaning.lean](../lean/ChiselTla/PredicateMeaning.lean) proves the two quantified predicates in the counter for arbitrary list lengths when the result is defined and parser fuel is sufficient. General compiler correctness and the external evaluator remain outside the proof. The evaluator is now Manyan; the independent SMT and Lean source lowerings also remain outside this proof.
- `sampled` describes a subset of state and command pairs. For an effectful command the engine reports `unreached` only after an exhaustive goal run and complete validation of accepted plans. A write hidden between effects keeps the result `undetermined` if it could satisfy that particular goal. With crashes enabled, every prefix appears among the outcomes. See the [goal tests](../test/tla-goals.test.ts).

## Reproduce

Run from the repository root with the pinned Node.js and Lean toolchains.

```sh
npm ci
npm run check
npm run build
node --import tsx lean/conformance/generate.ts lean/conformance/vectors.json lean/conformance/pairs.json
cd lean
lake build ChiselTla conformance validate
lake exe conformance conformance/vectors.json
lake exe validate conformance/pairs.json 3000 10 5 11
```
