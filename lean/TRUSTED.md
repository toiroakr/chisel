# What the Lean development rests on

A theorem of `ChiselTla` says: *given* some hypotheses and a model, a property of the model holds. This file lists, in one place, what a reader has to
trust for that to say something about `chisel` and about the answers of `tla-ts`. Each entry says what checks it and how far that check reaches.
The details of every theorem are in [README.md](README.md).

## Proved, with the Lean kernel

The theorems of `ChiselTla/*.lean` are checked by the Lean kernel (`lake build`). The Lean job (`.github/workflows/lean.yml`) fails on a `sorry` in
`ChiselTla` and on a dependence on `sorryAx` of five theorems (`cheld_sound`, `cbroken_invariant_sound`, `cbroken_transition_sound`,
`cbroken_requires_sound`, `Expr.sound`). That is all it checks: it does not list the axioms of the other theorems and does not reject a new `axiom`
declaration. That the main theorems use only `propext`, `Classical.choice` and `Quot.sound` is what `#print axioms` shows when it is run, not what CI holds.
Trusted here: the Lean 4 kernel and the toolchain pinned in `lean-toolchain`.

## Written by hand, checked by sampling: the model of chisel

`ChiselTla/Core.lean` states the semantics of `src/rule.ts` and `src/model.ts` (what `holds` and the model expressions compute) as Lean definitions.
Nothing proves that these are what the TypeScript computes: the TypeScript runtime interpreter is trusted, and the model is checked against it by
`conformance/generate.ts` and `lake exe conformance`, which evaluate the same rules with the real `holds` and with the model and count every vector on
which they differ (and print the details of the first ten) (version 2 of the vector format, see below). The vectors are sampled, so a rule or a state they do not contain is not covered.
Expressions are among them: `choose`, `bind`, `map` and the arithmetic of whole numbers, run with the real `interpret` (a run that throws is a vector the model must also leave without a value), and on the TLA+ side the translated expression is compared with the value chisel computed where TLC can write that value. `fold`, `call`, text and temporal expressions are not in them. Arithmetic past TLC's 32 bits is in them, but its answer is compared only with the model and `interpret`, not with tla-ts; a map whose body the translator refuses is in them too, compared only with the model and `interpret`. A run whose answer holds `-0` (chisel tells it from 0, the model's integers have no sign of zero) is left out.

## Written by hand, checked by sampling: the model of TLA+

The model of TLA+ (`TForm.eval` of `Rule.translate`, and the other `T*` definitions) is the semantics of the subset of TLA+ the translator writes.
`lake exe conformance` compares it with `tla-ts` on the formula the translator prints for every rule it accepts: where the model defines the formula,
`tla-ts` must answer alike, and where the model leaves it undefined `tla-ts` may refuse or answer what chisel computes. `tla-ts` (its parser and
evaluator for TLA+) is trusted as the checker of TLC's semantics; it is not itself verified here.

## Checked at run time, not by a theorem: the rendering and the hypotheses

- **The rendering** of expressions into the text `tla-ts` reads (`src/tla.ts`, `Compiler`) is covered by the translation validation of
  `src/tla-validate.ts`, which compares the translated `Step` with `evaluateCommand` for the reachable states and commands. A bug in the printer shows
  there, not in a theorem. `Machine.Complete`, `Machine.CComplete` and `Machine.IComplete` are the hypotheses this validation checks; a report whose
  `validation.status` is `sampled` checked a spread, which does not establish them, and `checkInterleavingsTla` attaches no validation record.
- **The text of a fragment of rules and expressions** is also checked against a Lean render (`ChiselTla/Syntax.lean`: comparisons of integers and `==`/`!=`, `and`, `or`, `not`,
  `all`, `any`, `choose`, `bind`, `map`, linear terms, `Len`, access paths, and integer, boolean, string and `Null` literals, sequences `<<…>>` and records `[f |-> v]`, `{{}}` and the `CASE` form of a record with a field that is no identifier;
  orders of text through `Rank` (`(CHOOSE i \in 1..Len(Rank): Rank[i] = x)`) and of booleans, comparisons with a decimal written in units of the finest scale, and the relations `hasKey` (`(k \in DOMAIN r)`) and `includes` (`\E` over the indices)): `lake exe validate` compares
  the text the real `Compiler` wrote for each pair `conformance/generate.ts` builds with the text `Compile.lean` and `Render.lean` write from the same tree, character by character, and
  `parseWith_render` proves that the text of a tree with one reading is read back as that tree. Not covered: that the tree `compRule`/`compExpr` write means what
  `TForm.eval`/`TExpr.eval` say (unproved), the pairs are the ones the generator builds (a sample, not every rule), and what the new forms mean (`TX.eval` gives `.rank` and `\in DOMAIN` a meaning, but nothing relates it to `TForm.eval`, the same gap as for every tree `compRule` writes),
  the relations `startsWith`, `endsWith` and `contains` (the translator refuses them), and decimal comparisons whose scale the translator cannot tell (it refuses those too).
- **The module `toTla` writes** is checked the same way for the machines `conformance/generate.ts` builds (the order machine of `examples/` with preconditions, an invariant and a transition,
  a machine with effects with and without `crashes`, one with effects and a precondition, and one with a quantifier in an invariant): `ChiselTla/Module.lean` is the module as a `Shape`
  (what the machine decides about the text outside the holes) and the trees in its holes (the elements of the state and command sets, `Step`, and the rule of each invariant, transition and precondition,
  which `Syntax.lean` holds), `CompileModule.lean` writes it as `toTla` does (the same order of compilation, so the same counter for the generated names), and `lake exe validate` compares the text
  with the translator's character by character and reads it back (`readModule`; `readModule_render` proves that a module whose trees have one reading is read back as the same trees).
  The text outside the holes (`Next`, `Outcomes`, `Plans`, `TypeOK`, `Budget`, `Init`, the header) is the same for every machine of its shape and is checked only as text: the module
  text has no meaning in the theorems (the budget theorems below are about `Budget.lean`, not about this line). That it is what `Machine.lean`, `Run.lean` and `Interleave.lean` model rests, as for the outcomes below, on the tests and on the translation validation.
  `readModule_render` needs the trees to fit the shape (`Fit`: as many trees as holes in each line), to have one reading (`TX.wf`) and a fuel at least the size of each tree. A shape is given to the reader,
  not read from the text. The `Rank` line of the module is the strings of every tree of the module in code point order (`rankOf`, written only when a rule orders text), and the generator builds machines with an order of text, a relation and a decimal invariant.
  The module of `interleavingsToTla` is covered as `toTla`'s is (`IShape`, `compInterleave`, `kind: "interleave"`): its fixed lines (among them `Init`, `All`, `Seen`, `Changed`, `Patched`, `Wrote`, `Pend`, `Settle`, `Begin`, `Run`, `Next`, `Budget`, `QueueOK`, the text of `StateOK` and `PlanOK` around their sets, `WritesKnown`) are checked as text, and `CommandOK`, the schema of the command written as a formula by `Compiler.schema`, is the one line whose text is no tree (`compSchema` writes it as a string, its invariants through `compRule`; a command schema with an array or an optional field is outside it). Not covered: the induction module of `proveMachine` (`StateOK`, `CommandOK`, the `THEOREM` lines: its `Step(s, c).state` and its schema formulae of a state with arrays and optional fields are text `Syntax.lean` has no form for), and a transition paired by the keys of a record (`Compiler.paired` writes `\A key \in (DOMAIN …)`; the translator only accepts finite states, which a record is not here, so the generator builds none). Which forms the translator writes, observed by running `toTla` on a machine for each: `choose`, `bind` and `map` are written (`bind` and `map` only when the schema they name is the very schema of the field they read, else it refuses with `cannot preserve bind schema validation` / `map element and output schema validation`), and a `construct` of a static value; `round`, `divide` and `quotient` are refused (`cannot preserve round: it translates add, subtract and multiply of whole numbers only`), `fold` is refused (`does not support fold`), `call` cannot be built in a machine (`call expects a declared function dependency`: a machine has no dependencies), and a temporal value never reaches the compiler (`toTla` refuses a state or command schema that `domainOf` cannot enumerate, and any other node kind is refused as `does not support <kind>`). So there is nothing to validate for them: a refusal is the documented outcome.
  A transition paired by the key of an array is covered: `TrKind.arr` in `Module.lean` is its line (`trPattern`: the uniqueness of the key in each state and the two quantifiers over the pairs are the text outside the holes; the collections, the elements at `x`, `y`, `i`, `j`, their keys and the rule are the trees in the 13 holes, the rule compiled with `before` and `after` standing for `(previous).items[i]` and `(state).items[j]` through `compPaired`), and `readModule_render` covers it unchanged since the line is a `Pattern` with `Pattern.ok` holes (`trPattern_ok`). The generator builds a machine with three paired transitions (an enum, an integer, a key that is no identifier, a path of two fields).
- **The outcomes of effects** are one definition (`outcomesOf`) for both sides; that it is what the `Outcomes` of `src/tla.ts` computes rests on
  `test/tla.test.ts` and on the validation of the step's effect records.
  Lean models a transition that chooses its effects by the command's tag (`Machine.shapes`, `effectsFor`: a direct state for one command, a list of effects for another), and `Machine.outcomes`, `touts_sound`, `touts_complete`, `PlanOk`, the step conditions, the answers of the interleavings (`Machine.ians`, `tians_sound`) and `prove_eff_sound` (premise `EffectsOk`: every command of the schema declares effects, each typed and fitting) read the effects of the command at hand.
  `ChiselTla/OutcomesText.lean` ties the recursion of `outcomesOf` to the text of `Outcomes(s, c)`: `byIndex` is its three clauses (a singleton and two comprehensions) over the index `i` of an effect (`IF r.effects[i].hasFailure THEN … ELSE (IF i = 1 THEN s ELSE r.effects[i - 1].state)`, `i \in 1..Len(r.effects)`, the deaths over `0..Len(r.effects)`), and `outcomesOf_byIndex` proves it lists the same outcomes in the same order.
  Still not a theorem: that the string `outcomesLines` writes is `byIndex` (a transliteration by hand: no tree of `Syntax.lean` has the set comprehensions and unions the operator is written with), checked by `test/tla.test.ts`, which evaluates the module's `Outcomes` in tla-ts and compares it with the outcomes of a few hand-written cases (those of `Run.lean`); and that `outcomesOf` is what `runMachineOutcomes` of `src/machine.ts` computes (one definition for both sides in Lean). A command of a machine with effects that declares none (`effectsFor c = none`) is covered by `touts_sound` but not by `prove_eff_sound`, whose `EffectsOk` asks every command for effects.
- **Schema validation** (`Schema.parse`, NFC normalisation, invariants of a field) is the TypeScript the model assumes: the theorems take a state and a
  command that keep what the schemas promise. `proveMachine` is proved for state and command schemas that are objects of integer, boolean, enum and string fields and of nested objects of them (`FieldKind.obj`, to any depth), each possibly with invariants (premises `FlatSchema.Good`) or left out (`FieldKind.optional`, carried by `Machine.carry`); a rule reads a nested field through its path (`pathKind`, every field on the way required). The model's `Expr` builds no object, so a nested object is written to the state only by copying one the state or command holds; the proof of a write of a new nested record, arrays, sums, `int64` and literal fields, invariants on a whole object (the state, the command or a nested one) and `each` transitions are not covered.
- **The budget** is held by `Budget` of the module; `budget_exhaustive` and `budget_exceeded` relate it to the unbounded run.

## The boundary of the correspondence

These are outside what any theorem or the conformance run covers; the README states each as a limit:

- Numbers: TLC reads integers of 32 bits, TypeScript up to 2^53 − 1, the largest safe integer (`Rule.fits`, `Term.fits`); division, rounding and `quotient` of decimals, and rationals and temporal values in any form, are refused by the
  translator. `decimal()` without a scale is refused too, and a decimal result with more places than the field that stores it is kept only where its trailing digits are zero: otherwise TLC meets an evaluation error and the check is `undetermined`, while `checkMachine` reports `broken`.
- Null is the model value `Null` (`CONSTANT Null` in every module, `CONSTANT Null = Null` in its configuration): that TLC finds it equal to itself and different from a value of any
  other kind rests on TLC's reading of a model value, which the conformance vectors observe (null against booleans, integers, tags, sequences and records) but no theorem proves.
  `proveMachine` has no model value, writes null as the empty set and refuses to compare it with a sequence or a record.
- An ordering of text goes through the table `Rank` that the translator writes (the strings of the module sorted with `compareText`); the model takes the table as given, sorted by `String.lt`, and the TypeScript that sorts it is trusted and checked by the translation validation (`src/tla-validate.ts`) and a test with U+FFFF and U+10000 in `test/tla.test.ts`; the conformance vectors build their own table, so they do not exercise `compareText`.
- Text is compared as NFC by TypeScript and as written by TLC, so a string not in NFC and `-0` are refused; field order is restricted by `Machine.Ordered`.
- A machine whose transition answers with different shapes by command and an effect that writes a field the state does not have are outside the correspondence.
- Paired (`each`) transitions: `cheld_paired_sound`, `cbroken_paired_sound`, `iheld_paired_sound`, `ibroken_paired_sound` and `prove_paired_sound` take `PairedRegular` as a hypothesis (the first four of every pair of states of the machine, `PairedRegularAll`; `prove_paired_sound` of every pair of records the schema accepts, reachable or not, which is stronger) (the keys are present and scalar, TLC can compare them and the elements, and TLC defines the rule on every pair). No run-time validation establishes it, so it is part of what a reader trusts for a given machine. Transitions paired by the keys of a record are not covered, and `prove_paired_sound` is vacuous for `FlatSchema`, whose states hold no array.
- Serialisation: the vectors are JSON written by `conformance/generate.ts` and read by `ChiselTla/Json.lean`; a mistake in either shows as a vector that
  cannot be read or one on which the model differs, not as a theorem.

## The vector format

`conformance/vectors.json` is `{ "version": 2, "vectors": [...] }`. `lake exe conformance` refuses a file without a version or with another one (exit 2).
Change `VECTOR_VERSION` in `conformance/generate.ts` and `vectorVersion` in `Conformance.lean` together when the format changes.
