# What each engine proves, and what it costs

> Historical page (before issue #524): the engine descriptions, commands and measurements below describe the previous tla-ts-based release, including the Lean timings from that release. They have not been rerun against the new backend. See [the current proof backends](proof-backends.md).

Chisel has four ways to settle a claim about a model, and they answer different questions. This page says which engine answers what, and gives measurements of the cost on the same models. The numbers were taken with `bench/engines.ts` (raw output: `bench/results.json`), on an Apple M3 (8 cores), Node.js 26.13.1 and Lean 4.36.0, while the machine was busy with other work (load average 32 to 38 on 8 cores). Wall-clock times moved a lot with that load, so the tables give the CPU time (user plus system, of chisel and of the `lean` child) next to it, which moved much less. Repeat the run on a quiet machine before quoting a wall-clock number; the shape of the results (what grows with what) does not depend on the load.

```sh
CHISEL_LEAN=$(which lean) npx tsx bench/engines.ts > bench/results.json
```

## What each engine answers

| Engine | Claim | Answers | Where it stops |
| --- | --- | --- | --- |
| native enumeration (`domainOf` and `interpret`, what `verify` and the refutation step of `proveEquivalent` do) | a model, or two models, over the values of a schema | a proof when the domain is finite and fully enumerated (`exhaustive`), a counterexample otherwise | a schema with an unbounded integer or list has no exhaustive domain, so a pass is a sample |
| `verify` (native) | the constructions and postconditions of one implementation | `verified`, `refuted` or `undetermined`, by exhaustive finite domains and symbolic proofs | one implementation against its own contract, not two models against each other |
| `checkMachine` / `checkMachineTla` (tla-ts) | invariants of a machine over its reachable states | `held`, `broken` with a trace, `undetermined` | the state space must be finite and enumerated; `checkMachineTla` also compares the translation with TypeScript first |
| `simulateMachine` (`chisel model-check <file> --simulate`) | invariants of a machine over randomly sampled runs, for a space too large to enumerate | `broken` with a trace (a violation, or a stuck non-terminal state when every command was enumerated), shrunk by replay unless `shrink: false`, goals `reached` with a trace, `undetermined` (never `held`, never `unreached`) | the seed reproduces the runs; a violation it does not draw is not found |
| `checkMachine` with `sampleStarts` (`chisel model-check <file> --sample-starts N [--seed S]`) | invariants of a machine from a random sample of its `initialFrom` starts, each searched exhaustively unless `maxStates` or `maxMemory` cuts it off (reported per start), where the starts are too many to list | `broken` with the shortest trace from the start that breaks it, otherwise `undetermined` naming the sample (never `held`) | the starts not drawn are not searched; the seed reproduces the sample |
| `proveMachine` (tla-ts) | invariants of a machine by induction over any state of the schema | `proved` or `undetermined` | what the translation covers |
| `proveEquivalent`, `proveProperty` (Lean) | two models equal, an algebraic law, a fold or map invariant, for every input of the schema | what the translation covers (see [Proving laws and inductions with Lean](./guide/lean-proofs.md#proving-laws-and-inductions-with-lean)); anything else is `undetermined` naming the construct, and it needs a `lean` the caller has |

Lean is not an engine for machine invariants. For machines it is what justifies the TLA+ translation: `lean/` proves that, given the translation validation, what tla-ts reports as held or broken is true of the TypeScript machine (`lean/TRUSTED.md` says what that rests on). tla-ts has no way to say "these two models are equal", and the native side has no equivalence API, so equivalence is compared with native enumeration, which is what chisel does without Lean.

## Two models equal, for every input

Two spellings of a maximum (`a >= b ? a : b` and `b <= a ? a : b`) over two integers in `0..n`, and two spellings of a sum (`acc + x` and `x + acc`) over a list of integers in `0..3` of at most `m` elements. "Native" enumerates the whole domain and compares both answers; "Lean" is `proveEquivalent` with `candidates: 1`, which cuts the sampling step to a single input (a fraction of a millisecond, as the refuted row below shows), so the time is the Lean call. Times are in milliseconds: wall (median of 7 for native, 5 for Lean; the minimum for Lean in brackets) and CPU.

| Workload | Inputs | Native wall / CPU | Native result | Lean wall (min) / CPU | Lean result |
| --- | --- | --- | --- | --- | --- |
| max, `n = 3` | 16 | 0.8 / 1.8 | exhaustive | 6213 (2028) / 484 | proved |
| max, `n = 15` | 256 | 3.5 / 4.7 | exhaustive | 7739 (3937) / 502 | proved |
| max, `n = 63` | 4,096 | 304 / 71 | exhaustive | 2040 (633) / 444 | proved |
| max, `n = 255` | 65,536 | 1913 / 788 | exhaustive | 5142 (1924) / 487 | proved |
| max, `n = 1000` | 1,002,001 | 9294 / 11006 | exhaustive | 491 (437) / 313 | proved |
| max, unbounded integers | infinite | 1.2 / 1.2 | 117 values, not exhaustive | 941 (724) / 421 | proved |
| sum, `m = 4` | 341 | 6.7 / 12 | exhaustive | 406 (378) / 304 | proved |
| sum, `m = 6` | 5,461 | 115 / 145 | exhaustive | 462 (370) / 321 | proved |
| sum, `m = 8` | 87,381 | 3247 / 2803 | exhaustive | 694 (491) / 392 | proved |
| two models that differ | | | | 0.2 | refuted by chisel's own run, Lean not asked |
| `quotient` (outside the translation) | | | | 0.6 | undetermined: `Lean has no translation of the operation quotient` |

Reading it:

- Native enumeration costs in proportion to the number of inputs, and it is the cheaper proof while the domain is small: up to a few thousand inputs it takes from milliseconds to a few hundred milliseconds of wall time under this load (at most 145 ms of CPU), against about 0.3 to 0.5 s of CPU for a Lean call. Around 65,000 inputs the two cost alike in CPU time (788 ms against about 490 ms), and past that Lean is cheaper, because its cost does not depend on the domain (300 to 500 ms of CPU for every row above, 1,002,001 inputs included).
- A Lean call that is made costs about 0.3 to 0.5 s of CPU on this machine whatever the claim. Starting `lean` on a one-line file (`echo '#check 1' | lean --stdin`) takes 0.47 to 0.57 s of CPU by itself (user 0.14 to 0.15 s, system 0.33 to 0.43 s, three runs), so the start accounts for essentially all of it for these small statements, and the proof search is a small part.
- Only Lean answers for an unbounded domain. Native enumeration of `int().min(0)` is a sample (117 values), and a pass says nothing about the rest.
- A difference is found by chisel itself in well under a millisecond, before Lean is asked, and Lean never reports one. A construct the translation does not cover costs nothing: the answer is `undetermined` at once.

## Laws and inductions

`proveProperty` over the same kind of models: commutativity of `add` over two integers in `0..n`, and the claim that the sum of a list of non-negative integers is non-negative (a fold invariant, proved by induction on the list).

| Workload | Inputs | Native wall / CPU | Native result | Lean wall (min) / CPU | Lean result |
| --- | --- | --- | --- | --- | --- |
| commutativity of add, `n = 15` | 256 | 2.2 / 2.3 | exhaustive | 649 (382) / 352 | proved |
| commutativity of add, `n = 255` | 65,536 | 480 / 699 | exhaustive | 932 (499) / 372 | proved |
| sum of a list stays >= 0, at most 4 elements in `0..3` | 341 | 6.5 / 8.5 | exhaustive | 1209 (472) / 453 | proved |
| sum of a list stays >= 0, at most 8 elements in `0..3` | 87,381 | 3803 / 2049 | exhaustive | 1751 (877) / 453 | proved |
| sum of a list stays >= 0, list of any length of integers `>= 0` | infinite | 0.3 / 0.7 | not exhaustive | 1060 (752) / 443 | proved |

The induction is the case native enumeration cannot reach at all: the property is about lists of every length, and no enumeration of lists is the whole domain. The cost in Lean is the same as for one equation.

## Machine invariants

A counter `0..n` that steps by one up to `n` and the invariant that it never passes `n`, checked with the native `checkMachine`, with `checkMachineTla` (the translation validation and tla-ts) and with `proveMachine` (an inductive proof in tla-ts). Wall time in milliseconds (median of 7 for `checkMachine`, 3 for the others).

| States | `checkMachine` | `checkMachineTla` wall / CPU | `proveMachine` wall / CPU |
| --- | --- | --- | --- |
| 3 | 0.09 | 42 / 66 | 63 / 128 |
| 9 | 0.19 | 8.1 / 14 | 34 / 59 |
| 33 | 0.62 | 7.8 / 19 | 29 / 48 |
| 129 | 1.7 | 16 / 34 | 28 / 44 |
| 513 | 7.9 | 56 / 118 | 51 / 67 |
| 2049 | 34 | 283 / 448 | 31 / 50 |
| open: an integer state and an integer command | | undetermined | proved in 47 / 40 |

- The native checker is the fastest for a finite machine by a factor of ten or more, and grows in proportion to the states. `checkMachineTla` is slower and also grows in proportion to the states; what it adds is an independent checker (tla-ts) and the Lean-proved translation, not speed.
- `proveMachine` does not depend on the number of states (28 to 63 ms here), and it is the only one that answers where the state space is not finite: `checkMachine` and `checkMachineTla` are both `undetermined` for the open machine.

## The native verifier

`verify` on a model that counts the true flags among `k` booleans (it enumerates the `2^k` inputs, since the domain is exhaustive): `k = 2` takes 0.3 ms, `k = 4` 1.1 ms and `k = 8` (256 inputs) 10 ms. It reads one implementation against its own result schema and clauses; it has no counterpart in Lean, which is asked about two models, or a law of one, rather than about a result schema.

## What the Lean development itself costs

This is the cost of keeping the proof of the TLA+ translation (`lean/`), not of using `proveEquivalent`:

| Step | Time |
| --- | --- |
| `lake build` from nothing (12,707 lines, 80 jobs) | 23 s wall, 44 s user, 11 s system, 669 MB at most in memory |
| `lake build` with nothing changed | 0.2 s |
| generating the conformance vectors (55,695 vectors from 6,591 rules, a 39 MB file) | 138 s wall, 200 s user (load average 12 on 8 cores during the run, so the wall time moved with it, so the wall time is not comparable with the earlier 52 s) |
| `lake build conformance` from nothing (35 jobs) | 12 s |
| `lake exe conformance` over the vectors (0 differ from chisel, 0 differ from tla-ts) | 3.3 s |
| `lake exe validate` over the 4,267 pairs (0 differ) | 1.7 s |
| the `Lean proof` job in CI (a run on `main`) | 245 s: install Lean 9 s, build 29 s, conformance (generating the vectors and running them) 192 s, `validate` under 1 s, the `proveEquivalent` test 3 s |

## Choosing

The recommendation that follows from these numbers, and how chisel routes by default:

- **Default: the native verifier and `proveMachine`.** `verify` and the native enumeration need nothing installed and are the cheapest proof for a finite domain (milliseconds up to a few thousand inputs). `proveMachine` is the proof of machine invariants that does not depend on the number of states and answers where the state space is not finite, and it needs no Lean either. Neither of them asks the caller for anything.
- **Lean is opt-in.** Reach for `proveEquivalent` or `proveProperty` when the domain is large or has no bound (a claim about every integer, or a list of every length), or when a kernel-checked answer is wanted. A call that reaches Lean costs about 0.3 to 0.5 s of CPU, nearly all of it starting `lean`, so it is not worth it for a small finite domain (a sampled counterexample or an unsupported construct returns before Lean starts), and a `lean` has to be available (`options.lean` or `CHISEL_LEAN`); without one the answer is `undetermined`, never a proof.
- **No Mathlib.** The statements `proveEquivalent` and `proveProperty` write are closed by tactics of the Lean core (`omega`, `split`, `simp`, `grind`, and the induction the translation writes; the generated source has no `import Mathlib`), and the proof of the TLA+ translation (`lean/`, 23 s to build from nothing) does not depend on a library either, so a Lean installation is all that is needed.
- A machine invariant over a finite machine: `checkMachine`; over a state space that is not finite: `proveMachine`; `checkMachineTla` when a second checker (`tla-ts`, with its runtime translation validation) is wanted; `lean/` is a separate soundness argument for the translation, not something this checker runs behind.
- Whatever the engine, an `undetermined` names what it could not read, and none of them reports a proof from a failed search.

## How fast `checkMachine` steps

The engines above are measured on proofs. The speed of the exhaustive search itself is measured by `bench/model-check.ts` (`npm run bench:machine`): a deploy flow of two tables of three boolean flags and two counters, 102,400 states and 1,228,800 transitions, which prints the states per second of the best of `BENCH_REPEATS` runs (3 by default; `BENCH_COUNTER` sets the counters' range and so the size). Taken on an Apple M3 with Node.js 26.13.1, 3,902 states per second before the update, the invariants and the preconditions were compiled once and plain states were compared and keyed on a faster path, and 14,219 after, for the same report. Compare two runs on one machine: the figure belongs to the machine and its load.
