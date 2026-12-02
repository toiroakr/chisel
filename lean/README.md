# ChiselTla

A Lean 4 development proving that `src/tla.ts` translates a chisel machine to TLA+ faithfully.

The model is in `ChiselTla/Core.lean` (the source semantics of `src/rule.ts` and `src/model.ts`, the TLA+ semantics, and the
translation of `Compiler`). `ChiselTla/Agree.lean` proves that, for a rule or expression the translator accepts over a state and
a command that keep what the schemas promise, the translated TLA+ is defined and means what TypeScript computes.

Covered so far: booleans, integers, enum tags, null (the empty set in TLA+, so that it differs from every other value), arrays (sequences) and records nested to any depth, read through paths (`state.a.b`); `==` and `!=` of two values of one kind (records by their fields in any order, arrays element by element), and the four orders of integers; integer linear terms (`2 * a + b + 3`); add, subtract and multiply of whole numbers (`Arith`, with the range of an integer TLC holds); a field that may be left out (one record per presence); array lengths (`Len`); `and`, `or`, `not`; `bind` and `map` (soundness only, like the quantifiers); `all` and `any` over arrays (soundness only: the schema here does not give the kind of the elements, so the typing leaves them to the translation validation); `choose`.
`ChiselTla/Run.lean` adds the commands a step emits, the queue they wait in and the budget on the length of a run, as `follow` in
`src/machine.ts` and the `Next` of the translated module have them: the head of the queue is run and what it emits goes to the end.
A state or an emitted command the schemas do not take is reported by TLC as `TypeOK` broken, so when TLC reports a run as held, `TypeOK` is part of what it found held. Given
the validation (`Machine.CComplete`), what TLC reports as held keeps every invariant at every state of every run TypeScript makes
and every transition and every command's precondition at every step (`cheld_sound`), and what it reports as broken by an invariant,
a transition or a precondition is a violation of that machine (`cbroken_invariant_sound`, `cbroken_transition_sound`,
`cbroken_requires_sound`). A transition is not held to a step that leaves the state as it was; the precondition of a command must
agree with whether it changed the state, and a command that stopped (an effect failed or the process died) may have written nothing
yet, so only the other direction holds of it.

The machine-level result is in `ChiselTla/Machine.lean`: for a machine of that fragment (a finite list of states and commands,
a step that writes each field of the next state as an expression) the states TLC reaches are exactly the writings of the
states TypeScript reaches (`reach_iff`), and TLC finds every invariant kept at every state it reaches exactly when
TypeScript's machine keeps them at every state it reaches (`held_iff`). Writing null apart from every other value (`{}`), and an object with no field as `{{}}` since no TLA+ record has no field, is what
makes that hold (`Val.enc_inj`); TLA+ compares a set with a set and a record with a record, never one with the other, as TLC does.

`ChiselTla/Sound.lean` states what `checkMachineTla` can rely on, in the form it gets it. Soundness needs no typing: wherever
the translated TLA+ is defined, TypeScript computes the value it writes (`Rule.sound`, `Expr.sound`), so a state TLC reaches
is one TypeScript reaches (`reach_backward_sound`) and a violation TLC finds is one TypeScript has (`broken_sound`).
Completeness is the statement the translation validation checks pair by pair (`Machine.Complete`); given it, "held" in TLA+
is "held" for TypeScript (`held_sound`), and `Machine.complete_of_wf` shows the schemas' promise gives it without running
the validation.

Effects (`Run.lean`): a transition may declare effects instead of a next state, each with the state it leaves and, when it can fail,
the state it leaves then. `outcomesOf` lists what a run of the command can come to (every effect succeeds, each effect fails, and
with `crashes` the process dies before an effect or after the last one), as `Outcomes(s, c)` of the translated module does. One
definition serves both sides, so the proof shows the two sides agree, and the cases worked out by hand from the TLA+ text in
`Run.lean` pin the definition itself. A died process drops the queue and a failed effect emits nothing.

Not covered yet: the typing of quantifiers, `bind`, `map` and arithmetic (they rest on soundness and the translation validation), and the
exact bookkeeping fields the translator writes into an effect record (`hasFailure`, `writes`, ...), which the model keeps abstract.
The rendering of expressions into the text tla-ts reads is covered by the translation validation in `src/tla-validate.ts`, not by a theorem.

## Does the model compute what chisel computes?

The theorems are about the semantics in `ChiselTla/Core.lean`, which were written by hand from `src/rule.ts` and `src/model.ts`.
`conformance/generate.ts` builds about 6,000 rules with the term API a user writes them with (comparisons of every pair of
operands and operator, connectives, `all` and `any`, linear terms, lengths, absent fields, records with their keys in another order),
evaluates them against several states and commands with the real `holds`, and writes the answers; `lake exe conformance` evaluates
the same rules with `Rule.ts` and reports every vector on which the model and chisel differ. Changing the model (an absent side,
the order of strings, the equality of records, a quantifier of an empty array) makes it report differences.

The TLA+ side is checked the same way. For every rule the translator accepts (`Compiler.rule`, exported only for this script), the
script writes the formula the translator prints, puts the state and the command in as the translator writes values, and has tla-ts
evaluate it (`TRUE` is a held invariant, `FALSE` a violated one, anything else is TLC refusing the formula). `lake exe conformance`
then compares that with the model of TLA+ (`TForm.eval` of `Rule.translate`): where the model defines the formula, tla-ts must give
the same answer; where the model leaves it undefined, tla-ts may refuse, or answer what chisel computes. This is what showed that TLC
refuses `<<5>> = <<"b">>` while `<<5>> = <<"b", "c">>` is FALSE, which `TVal.compat` now models, and that an equality of two
arrays is therefore left out of what `Rule.ok` types.

```sh
npx tsx lean/conformance/generate.ts lean/conformance/vectors.json   # from the repository root
cd lean && mise exec -- lake build conformance && mise exec -- lake exe conformance conformance/vectors.json
```

The conformance vectors are rules (`holds` and the formula printed for it). Arithmetic and `choose` expressions are not among them: the
model of `arith` rests on soundness (`Expr.sound`) and on the translation validation, which compares the translated `Step` with
`evaluateCommand` for every reachable state.

```sh
cd lean
mise install     # Lean 4.36.0, pinned in mise.toml for Apple Silicon macOS (elsewhere use elan: lean-toolchain pins the same version)
mise exec -- lake build
```
