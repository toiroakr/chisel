# ChiselTla

A Lean 4 development proving that `src/tla.ts` translates a chisel machine to TLA+ faithfully.

The model is in `ChiselTla/Core.lean` (the source semantics of `src/rule.ts` and `src/model.ts`, the TLA+ semantics, and the
translation of `Compiler`). `ChiselTla/Agree.lean` proves that, for a rule or expression the translator accepts over a state and
a command that keep what the schemas promise, the translated TLA+ is defined and means what TypeScript computes.

Covered so far: booleans, integers, enum tags, null, arrays (the empty set in TLA+, so that it differs from every other value) and records nested to any depth, read through paths (`state.a.b`); `==` and `!=` of two values of one kind (records by their fields in any order, arrays element by element), and the four orders of integers; integer linear terms (`2 * a + b + 3`); array lengths (`Len`); `and`, `or`, `not`; `bind` and `map` (soundness only, like the quantifiers); `all` and `any` over arrays (soundness only: the schema here does not give the kind of the elements, so the typing leaves them to the translation validation); `choose`.
`ChiselTla/Run.lean` adds the commands a step emits, the queue they wait in and the budget on the length of a run, as `follow` in
`src/machine.ts` and the `Next` of the translated module have them: the head of the queue is run and what it emits goes to the end.
TLC reports a state or an emitted command the schemas do not take as `TypeOK` broken, so it is part of what TLC found held. Given
the validation (`Machine.CComplete`), what TLC reports as held keeps every invariant at every state of every run TypeScript makes
(`cheld_sound`), and what it reports as broken is a violation of that machine (`cbroken_sound`).

The machine-level result is in `ChiselTla/Machine.lean`: for a machine of that fragment (a finite list of states and commands,
a step that writes each field of the next state as an expression) the states TLC reaches are exactly the writings of the
states TypeScript reaches (`reach_iff`), and TLC finds every invariant kept at every state it reaches exactly when
TypeScript's machine keeps them at every state it reaches (`held_iff`). Writing null apart from every other value is what
makes that hold (`Val.enc_inj`).

`ChiselTla/Sound.lean` states what `checkMachineTla` can rely on, in the form it gets it. Soundness needs no typing: wherever
the translated TLA+ is defined, TypeScript computes the value it writes (`Rule.sound`, `Expr.sound`), so a state TLC reaches
is one TypeScript reaches (`reach_backward_sound`) and a violation TLC finds is one TypeScript has (`broken_sound`).
Completeness is the statement the translation validation checks pair by pair (`Machine.Complete`); given it, "held" in TLA+
is "held" for TypeScript (`held_sound`), and `Machine.complete_of_wf` shows the schemas' promise gives it without running
the validation.

Not covered yet: effects (the outcomes of a step that may fail or die), the exploration (`Next`), and printing the
syntax trees as the text tla-ts reads (translation validation in `src/tla-validate.ts` covers that).

```sh
cd lean
mise install     # Lean 4.36.0, pinned in mise.toml (or use elan: lean-toolchain pins the same version)
mise exec -- lake build
```
