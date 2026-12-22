# ChiselTla

> Migration note: references to tla-ts below describe the historical model and observations. The live evaluator is Manyan, and the default proof dispatcher uses Manyan and Lean. The generated Lean proof translation remains a separate trust boundary. See [proof backends](../docs/proof-backends.md).

A Lean 4 development proving that `src/tla.ts` translates a chisel machine to TLA+ faithfully. What it rests on (what is proved, what is checked by sampling or at run time, and what is trusted) is in [TRUSTED.md](TRUSTED.md).

The model is in `ChiselTla/Core.lean` (the source semantics of `src/rule.ts` and `src/model.ts`, the TLA+ semantics, and the
translation of `Compiler`). `ChiselTla/Agree.lean` proves that, for a rule or expression the translator accepts over a state and
a command that keep what the schemas promise, the translated TLA+ is defined and means what TypeScript computes.

Covered so far: booleans, integers, enum tags, null (the model value `Null`, which TLC finds equal only to itself and different from a value of any other kind), arrays (sequences) and records nested to any depth, read through paths (`state.a.b`); `==` and `!=` of two values of one kind (records by their fields in any order, arrays element by element), the four orders of integers, of strings and enum tags (through the table `Rank` of the strings the module writes, in code point order) and of booleans (`<` and `>` never hold, `<=` and `>=` hold when the two are equal); integer linear terms (`2 * a + b + 3`); add, subtract and multiply of whole numbers (`Arith`, with the range of an integer TLC holds); a field that may be left out (one record per presence); array lengths (`Len`); `and`, `or`, `not`; `bind` and `map`, and `all` and `any` over arrays (typed and shown to agree by `Rule.agreeIn` and `Expr.agreeIn` for an array a field holds whose element kind the caller names; a machine's schemas name no array, so a machine has no quantifier or `map` yet: a scope cut); `choose`; objects written with expressions as the values of their fields (`Expr.recCons`, any depth, a name written twice having no value on either side).
`ChiselTla/Run.lean` adds the commands a step emits, the queue they wait in and the budget on the length of a run, as `follow` in
`src/machine.ts` and the `Next` of the translated module have them: the head of the queue is run and what it emits goes to the end.
A state or an emitted command the schemas do not take is reported by TLC as `TypeOK` broken, so when TLC reports a run as held, `TypeOK` is part of what it found held. Given
the validation (`Machine.CComplete`), what TLC reports as held keeps every invariant at every state of every run TypeScript makes
and every transition and every command's precondition at every step (`cheld_sound`), and what it reports as broken by an invariant,
a transition or a precondition is a violation of that machine (`cbroken_invariant_sound`, `cbroken_transition_sound`,
`cbroken_requires_sound`). A transition is not held to a step that leaves the state as it was; the precondition of a command must
agree with whether it changed the state, and a command that stopped (an effect failed or the process died) may have written nothing
yet, so only the other direction holds of it.

[`ChiselTla/Reach.lean`](ChiselTla/Reach.lean) covers a goal checked as a negated invariant.
`creached_sound` lifts a violating configuration to a witness with the same encoded state, queue, depth and stop flag, assuming `CAccepts` and `TypeOK` on the translated runs.
`cunreached_sound` uses `CComplete` and the truth of the negated goal on every translated configuration to rule out a witness within the same command budget.
These statements cover command boundaries, including the initial state and queued commands. They make no claim about intermediate writes or the shortest path.

The machine-level result is in `ChiselTla/Machine.lean`: for a machine of that fragment (a finite list of states and commands,
a step that writes each field of the next state as an expression) the states TLC reaches are exactly the writings of the
states TypeScript reaches (`reach_iff`), and TLC finds every invariant kept at every state it reaches exactly when
TypeScript's machine keeps them at every state it reaches (`held_iff`). Writing null apart from every other value (the model value `Null`, `TVal.null`, with `TVal.same` answering `false` against any other kind where `=` would otherwise be an error), and an object that declares no field as `{{}}` since no TLA+ record has no field (an object whose fields are all optional, holding none of them, is written `<<>>`, the empty function, which TLC reads as equal to the empty sequence and compares with a record: `conformance/generate.ts` writes it as the empty sequence through `valAst` with the schema, while the Lean encoding of an object with no field, `TVal.emptyObject`, is still `{{}}`; `TRUSTED.md` has the observed output), is what
makes that hold (`Val.enc_inj`); TLA+ compares a set with a set and a record with a record, never one with the other, as TLC does.

`ChiselTla/Sound.lean` states what `checkMachineTla` can rely on, in the form it gets it. Soundness needs no typing: wherever
the translated TLA+ is defined, TypeScript computes the value it writes (`Rule.sound`, `Expr.sound`), so a state TLC reaches
is one TypeScript reaches (`reach_backward_sound`) and a violation TLC finds is one TypeScript has (`broken_sound`).
Completeness is the statement the translation validation checks pair by pair (`Machine.Complete`); given it, "held" in TLA+
is "held" for TypeScript (`held_sound`), and `Machine.complete_of_wf` shows the schemas' promise and the range premise (`Term.fits`) give it without running
the validation.

Effects (`Run.lean`): a transition may declare effects instead of a next state, each with the state it leaves and, when it can fail,
the state it leaves then. `outcomesOf` lists what a run of the command can come to (every effect succeeds, each effect fails, and
with `crashes` the process dies before an effect or after the last one), as `Outcomes(s, c)` of the translated module does. One
definition serves both sides, so the proof shows the two sides agree, and the cases worked out by hand from the TLA+ text in
`Run.lean` pin the definition itself. A died process drops the queue and a failed effect emits nothing.

## Predicates read from generated text

Version 5 of `pairs.json` includes goal and terminal trees and a table of TypeScript answers for each. The Lean reader retains the negation in `GoalN`. After comparing the module with the independently rendered text, `validate` evaluates the parsed predicates on every listed state. It checks that a goal invariant evaluates to the opposite of the declared goal and that `Terminal` agrees directly. An absent row or undefined answer fails the check. The counter fixture exercises two goals and one terminal predicate on 28 states, including empty arrays.

[`PredicateMeaning.lean`](ChiselTla/PredicateMeaning.lean) proves two properties beyond this finite comparison.

- `indexed_predicate_sound` relates a defined short-circuit evaluation over indices to `List.any` or `List.all` when each inspected element has the same answer.
- `CounterPredicate.parsed_sound` proves this correspondence for the counter's negated existential `~(∃ tag ∈ tags, tag = 1)` and universal terminal condition `∀ tag ∈ tags, tag ≤ n`. It covers any list length, integer `n` and starting name counter. It assumes sufficient parser fuel and a defined Boolean result. The proof uses the Lean compiler, printer, parser and evaluator. The TypeScript generator and tla-ts are checked separately.

## The shared representation

Issue #136 asked for "a serializable, versioned IR and explicit semantics for a minimal subset". Decision: the trees that already exist are that IR, and no second one is added. Why: the three consumers already read one tree each, and the checks tie each pair together, so a fourth representation would be a fourth thing to keep equal to the others, and nothing it could say is missing from them.

**The trees.**

- TypeScript: the `Rule` data of `src/rule.ts` and the expression nodes of `src/model.ts`. They are plain data built by `rule`/`model` (an expression is data that `interpret` runs, never a callback), and `holds` and `interpret` are their semantics.
- Lean: `Rule`, `Term`, `Expr` and `Val` in `ChiselTla/Core.lean`. `Rule.ts`/`Expr.ts` evaluate them as TypeScript does, `Rule.translate`/`Expr.translate` write the TLA+ tree (`TForm`, `TExpr`) and `TForm.eval`/`TExpr.eval` give it TLC's meaning.
- TLA+ text: `TX` in `ChiselTla/Syntax.lean` (`Render.lean` writes it, `Parse.lean` reads it back).

**The serialized forms, and their versions.** There are two JSON formats, both written by `conformance/generate.ts` and both read by `ChiselTla/Json.lean`, and each carries its own `version`:

| File | Content | Version | Written by | Read by |
| --- | --- | --- | --- | --- |
| `conformance/vectors.json` | a rule or expression tree (`{"t": "cmp", "op": "==", "l": {"t": "pos", "root": "state", "path": ["flag"]}, ...}`) with a state, a command, the answer `holds`/`interpret` gave and the answer tla-ts gave; vectors of kind `outcomes` and `run` for `runMachineOutcomes`, `round` for `roundedAt`, and `schedule` and `mixed` for `exploreInterleavings` | `7` (`VECTOR_VERSION` in `generate.ts`, `vectorVersion` in `Conformance.lean`) | `generate.ts` | `lake exe conformance` |
| `conformance/pairs.json` | the same trees with the TLA+ text the real `Compiler` wrote for them, for rules, expressions, whole modules, interleavings modules, induction modules and paired lines | `6` (`PAIR_VERSION`, `pairVersion` in `Validate.lean`) | `generate.ts` | `lake exe validate` |

A reader refuses a file with another version or none (`lake exe conformance` prints `... is version N of the vector format; this program reads version 7`, `lake exe validate` prints `... is version N of the pair format; this program reads version 6`; both exit 2). The number is raised when the shape of a tree or of a vector changes (version 3 added the `outcomes` vectors, version 4 the `run` vectors, version 5 the `round` vectors, version 6 the `schedule` vectors, version 7 the `mixed` vectors), and the two constants of each format are changed in one commit. The tags of a tree (`t`: `lit`, `pos`, `length`, `linear`; `cmp`, `not`, `and`, `or`, `all`, `any`; `term`, `choose`, `bind`, `map`, `arith`, `rec`) are read by `rule`, `expr` and `term` in `Json.lean`, so a tag the reader does not know is a vector that cannot be read, never one it skips. Vector format 7 records positive counts for both scheduler suites. Use `lake exe conformance vectors.json --standalone` for a reduced file without `scheduleCounts`. Pair format 6 requires `faults` and the ordered list `external` in interleaving inputs. CI generates the files before running both readers.

**The explicit semantics, and the theorems that tie the trees together.**

| Link | Theorem | What it says |
| --- | --- | --- |
| TypeScript tree to its meaning | `Rule.ts`, `Expr.ts` in `Core.lean` | the semantics of `holds` and `interpret`, written by hand and checked against the real functions (65,422 vectors across the full suite, 0 differ) |
| TypeScript to TLA+, one expression | `Expr.sound` (`Sound.lean`), `Rule.sound` | wherever the translated TLA+ is defined, TypeScript computes the value it writes |
| and the other way | `Expr.agreeIn`, `Rule.agreeIn` (`Agree.lean`) | for a tree the translator accepts (`tyIn`, `okIn`) over a state and a command that keep the schemas' promise (`Env.Typed`) and within TLC's integers (`fits`), the TLA+ is defined and has that value |
| a whole machine | `reach_iff`, `held_iff` (`Machine.lean`), `held_sound`, `broken_sound` (`Sound.lean`), `cheld_sound` (`Run.lean`) | the states TLC reaches are the writings of the states TypeScript reaches; held and broken verdicts of TLC are true of the TypeScript machine |
| a goal at a command boundary | `creached_sound`, `cunreached_sound` (`Reach.lean`) | a witness lifts to the runtime model, and an exhaustive negative result rules out a witness under the premises above |
| the text | `parseWith_render` (`RoundTrip.lean`), `readModule_render` | the text of a tree with one reading is read back as that tree; `lake exe validate` compares the translator's text with the text written from the same tree |

These theorems depend on `propext`, `Classical.choice` and `Quot.sound` only (`#print axioms`, run for this section; `.github/workflows/lean.yml` fails on any other axiom for the theorems it lists). What they take as premises, and what is checked only by sampling, is in [TRUSTED.md](TRUSTED.md).

**The minimal subset of the issue, and where each part is covered.** Counts are from `conformance/vectors.json` (the tree tags of the rule and expression vectors).

| Part | Tree | Theorem | Vectors |
| --- | --- | --- | --- |
| booleans | `Val.bool`, `Term.lit` | `Rule.agreeIn` (comparison of two values of one kind, `==`/`!=`, and the orders of booleans) | the `flag` field in every state of the 52,728 rule vectors |
| bounded integers | `Val.int`, `tlcInt` (TLC's 32 bits), `safeInt` (JavaScript's 53) | `Rule.fits`, `Term.fits`, `Expr.fits` are premises of `agreeIn`; outside them nothing is claimed | 209 expression vectors past TLC's integers, compared with the model and `interpret` only |
| record field access | `Pos` (root and path), `Val.get` | `Term.agree`, inside `Rule.agreeIn` and `Expr.agreeIn` | 62,254 `pos` nodes, with records nested and their keys in another order |
| comparisons | `Rule.cmp` with `Op` | `Rule.agreeIn` | `==` 9,806, `!=` 9,464, `<` 9,463, `<=` 9,464, `>` 9,508, `>=` 9,428 |
| logical connectives | `Rule.and`, `or`, `not` | `Rule.agreeIn` | `and` 2,432, `or` 1,662 |
| conditional expressions | `Expr.choose` | `Expr.agreeIn` | 311 |
| addition and subtraction | `Expr.arith` with `Arith.add`/`sub`, and `Term.linear` | `Expr.agreeIn`, `Term.agree` | `arith:add` 625, `arith:sub` 536 (`mul` 589 more) |

Beyond the subset: multiplication, rounding a quotient into a decimal (`Round.lean`: `round_agree` proves the formula TLC evaluates answers what the model of `roundedAt` (`roundOfFraction`) answers, in every mode; the `round` vectors tie that model to the real `roundedAt`), `bind`, `map`, `all`/`any`, arrays, optional fields, null, strings and enums, decimals (`Decimal.lean`), objects written with expressions (`Expr.recCons`), effects, queues and interleavings. What the issue's own acceptance criteria 3 and 5 ask for is in the same files: a changed operator is caught at run time by the translation validation (`test/tla-validation.test.ts`: "finds a translation that swaps <= for <, naming the state and command where they differ" and "reports a mismatch as such, not as undetermined"), a changed character of the text is a pair that differs (`lake exe validate`; TRUSTED.md records the character changes that were tried), and every refused construct is listed in TRUSTED.md.

What each claim holds for, so that none is read wider than it is:

- **The typed fragment.** `Rule.agreeIn` and `Expr.agreeIn` (the translation is defined and means what TypeScript computes) hold for what `Rule.okIn` and `Expr.tyIn` accept: comparisons, `and`, `or`, `not`, the quantifiers `all` and `any`, `choose`, `bind` (read as the kind of its value), `map` and the arithmetic of integers (`add`, `sub`, `mul`, with both operands and the answer within TLC's 32 bits, `Expr.fits`). A quantifier and a `map` range over an array a field holds, whose element kind the caller names (`Elems`, which `Env.ElemTyped` makes a promise about the state), and their body is read with the element as a field of that kind (`Schema.bound`; a name shadows an outer one of the same name). `Rule.agree` and `Expr.agree` are the same for a machine, whose own rules and expressions are typed with no named array elements (`noElems`; a field of the schema can be an array, `FieldKind.arr`, and its invariants may quantify), so a rule of a machine has no quantifier and an expression of a machine has no `map` (`bind` and arithmetic are typed there). That is a scope cut, not a limit of the technique: `FieldKind` has no array. What stays outside: the element of an element (an array of arrays, or a record or an array inside an element, whose path the schema does not give a shape), which needs a schema that is a tree of kinds, and the forms the compiler also writes (a static `construct`, strings), covered by the soundness results (`Rule.sound`, `Expr.sound`: where the translation is defined, it is what TypeScript computes) and the translation validation. The result for a machine (`reach_iff`, `held_iff`) is about a machine of the fragment `Machine` describes.
- **Range.** This is about integer linear terms (`a + b - 2`; a linear term with a decimal part is translated in comparisons and, with the sum, difference and product of decimals, in updates, in units of the finest scale: `Decimal.lean` proves, for any two decimals given as a count and a scale, that comparing their counts at the finest scale is the exact comparison and that the sum, difference and product of the counts are the exact ones (`add_agree`, `sub_agree`, `mul_agree`, with `store_agree` for storing a result at the coarser scale of its field), but it does not model the compiler's reading of a term, so that reading, the digits of a value and the scale of a field are covered by the translation validation and `test/tla-decimal.test.ts`, not by a theorem; a unit count past 32 bits is as refused as any other integer). TLC reads integers of 32 bits and refuses any operation whose result, or any literal, is past them, so a term whose constant, a coefficient, a product or a partial sum (added left to right, in the order the translator writes them) leaves 32 bits is refused by TLC (the report is `undetermined`) and is no value of the model of TLA+ (`tlinear`). TypeScript (`readLinear` in `src/rule.ts`) computes the same sum exactly and throws only on a total past the safe integers, so between 2^31 and 2^53 TypeScript has a value where TLC has none. `Term.fits` says that no linear term of what is evaluated is out of range at a state and a command; the agreement theorems, `Machine.Wf.update_fits` and `Machine.complete_of_wf` carry it as a premise, and no correspondence is claimed where it fails.
- **Text.** TypeScript compares text as NFC and TLC compares what is written; the model compares code points. At a scalar (a rule's constant or a value outside any array or record) a rule compares text as NFC and a field holds it in NFC, so the translator writes the NFC form of a text it is given in another form (`Compiler.value`). Inside an array or a record `deepEqual` compares a rule's constant as written, which TLC could not, so there a text not in NFC is refused (this includes a `rawString()` value that keeps non-NFC text). Observed: a state `["é"]` against the rule constant `["e\u0301"]` is `broken` in TypeScript.
- **Negative zero.** TLA+ has one zero. A rule compares `-0` with `0` as equal, so the translator writes a `-0` that is an operand of a comparison as `0`; `deepEqual` tells them apart inside an array or a record and when `checkMachine` compares a state with the one before (a step from 0 to -0 is a change there and none in TLC), so a `-0` anywhere else is refused (`Compiler.value`); `Val.int` has no negative zero. Observed: a state `[-0]` against the rule constant `[0]` is `broken` in TypeScript and `held` in TLC. Translation validation returns `undetermined` when a computed negative zero reaches the renderer. The integer model cannot distinguish signs of zero, including in intermediate values.
- **Order of text.** TLA+ orders integers only, so the module lists the strings it writes, sorted by code point as `compareText` orders them, in `Rank`, and `a < b` compares the places of the two strings in the table, each a `CHOOSE i \in 1..Len(Rank): Rank[i] = x`. `Env.table` is that table, and the proof that it is sorted is a field of `Env` (`table_sorted`), so no theorem holds for a table out of order. `Rule.fits` asks that every string an ordering compares is in the table: a string outside it makes `CHOOSE` fail in TLC (the report is `undetermined`) and is no value of the model of TLA+ (`tagRank` is `none`). Lean orders strings by `String.lt`, the lexicographic order of code points, which is what `compareText` computes on NFC text; the translator takes a table made of the strings it wrote, and no theorem says the TypeScript that builds the table sorts it as `compareText` does (the conformance vectors and the translation validation check that on the machines they run, and a test with U+FFFF and U+10000 fails when the table is sorted by UTF-16 units). `prove-machine` orders integers only and still refuses the others.
- **Field order.** The model takes a state as one of the listed states as a list, so a field written in another order than the schema lists them is not taken, though TypeScript parses the answer in schema order and TLA+ compares records by field name. `Machine.Ordered` (held by `Machine.Wf`) is the restriction: the update, and each effect of `Run.lean`, writes the fields in the order the states list them. The same holds of a command a transition emits: it is taken as one of the listed commands by its field list. A machine that writes them in another order is translated and validated, and the theorems say nothing of it. `Rule.fits` is conservative in the same way: it asks every term of a rule to fit, the right side of an `and` or `or` a short circuit would not evaluate included.
- **The plan is accepted whole.** TypeScript reads a transition that declares effects against the schemas before it performs the first (every state an effect leaves, every state it leaves on failure, every command emitted), and refuses all of it if one is outside the domain; `TypeOK` of the outcome TLC chose cannot say so (when `crashes` is false, a state the first of two effects leaves is no outcome when the second declares its own failure state; with `crashes`, that state is also a death outcome). `Machine.PlanOk` is that acceptance, `CReach` takes a step only where it holds, and the backward results (`cbroken_*`) take `Machine.CAccepts` as a premise: where TLC defines the outcomes of a command that `Next` takes, TypeScript accepts the plan. The module of an effectful machine now checks it itself, as the invariant `Plans` (the plan of every command `Next` takes, in the domain; `TMachine.PlansOk`), and `caccepts_of_plans` derives `CAccepts` from `CComplete` and `Plans` held at every configuration TLC reaches, so a `held` report needs no sampled comparison for this premise. A `Plans` violation is reported as `broken`, as a `TypeOK` one is. The translation validation's second direction (a pair TypeScript refuses must not be accepted by the translation, `accepts what TypeScript refuses`) is still made.
- **The outcomes are tied to the TLA+ text by a tree (`OutcomesTree.lean`, `OutcomesMeaning.lean`), a validation, and a test.** `outcomesOf` is one definition for both sides, so `touts_sound` shows two copies of it agree; `outcomesOf_byIndex` (`ChiselTla/OutcomesText.lean`) proves that its recursion lists the outcomes the three clauses of the `Outcomes` text describe (a singleton success set and two comprehensions indexed by the effect, the failures and, with `crashes`, the deaths), in the same order.
  - The string is that text: `Outcomes(s, c)` is a syntax tree (`ODef` in `ChiselTla/OutcomesTree.lean`, with set comprehensions, `\cup` and bare and parenthesised `IF`), `outcomesLines` is its rendering, `eval_outcomesTree_outcomesOf` (`ChiselTla/OutcomesMeaning.lean`) proves its meaning is `outcomesOf`, and `lake exe validate` reads the `Outcomes` lines of every effectful module the real translator wrote back into that tree (`parseODef`).
  - What stays trusted here: that the rendering is what TLC reads as that meaning, and the reading `parseODef 4 t.lines = some t` is proved for the two trees the translator writes, not for every tree.
  - The link to `runMachineOutcomes` of `src/machine.ts` is a separate matter: `tsOutcomes_eq` and `tsOutcomes_perm` in `ChiselTla/RuntimeOutcomes.lean` prove a model of it lists the same outcomes, in order only without `crashes` and as a multiset with them, and the real function is checked against that model only by a bounded sample of machines, the vectors of kind `outcomes` (one command in isolation) and `run` (`ChiselTla/RuntimeRun.lean`: whole runs with the schemas' refusals, emitted commands that declare effects themselves, `maxCommands` and `maxOutcomes`; the step with effects is proved the one of `RuntimeOutcomes.lean`, `tsEffects_eq_tsRun`, and the loop over steps and tapes is checked by the vectors only); `TRUSTED.md` lists what they leave out.
  - That tla-ts evaluates the operator as `outcomesOf` is checked by the cases worked out by hand in `Run.lean` and by `test/tla.test.ts` (`lists the outcomes of the effects as the model of the proof defines them`), which evaluates `Outcomes` of a generated module in tla-ts and compares it with those cases (the failure state each effect declares or the state before it, the death points, the success state), and on the translation validation of the step's effect records (`hasFailure`, `failure`).
- **The completeness premise.** `Machine.Complete` and `Machine.CComplete` are what the translation validation checks of every reachable pair. A report with `validation.status: "validated"` checked all of them; one with `"sampled"` (past `validationLimit`) checked a spread, which does not establish the premise, so the results that rest on it (`held_sound`, `cheld_sound`) are about a validated report only.

**Interleaving histories.** [Interleave.lean](ChiselTla/Interleave.lean) models a fixed, arbitrary finite list of command copies sharing one state.
`IRun` and `TIRun` record each step in reverse order so that the latest step is at the head. Each frame names the copy by index, the branch
(direct command, empty plan, plan start, refusal or effect write) and the configuration before the step. Even identical commands have different
indices. The final configuration is part of the judgment. `irun_forward` and `irun_backward` match every frame with `TraceRel` and the final
configuration with `CfgRel`, including the previous write, version and related copies. The relation ignores unused scratch fields.
`IReach` and `TIReach` hide the history. The existing `ireach_forward` and `ireach_backward` follow by forgetting it.

**Schedules and progress.** [Schedule.lean](ChiselTla/Schedule.lean) reads a history in execution order as a list of copy indices and branches.
The results assume `Machine.Regular`, valid initial states, agreement on command answers for each reachable idle queue head with budget left
(`IReadyComplete`) and `TOk` on all reachable target configurations. The older `IComplete` premise implies `IReadyComplete`.
The finite check below gives one way to establish `IReadyComplete`.

- `irun_budget_exhaustive` replays a source run from any command limit at the checked limit if the target's `Budget` holds throughout.
  `ischedule_iff` proves both sides admit the same finite schedules, and `imaximal_iff` identifies the same schedules with no possible next action.
- `ischedule_length` bounds actual decisions by `copies × maxCommands × (1 + longest declared plan)`. A command consumes one slot and
  can add at most that many effect steps. Each effect step consumes one, even for a refusal or a write that leaves the value unchanged.
  `ischedule_finite` rules out an infinite sequence of real decisions under these assumptions.
- An infinite timeline may have idle ticks. `ifair_iff` preserves weak fairness defined over observable schedules. A copy that can extend
  every prefix from some tick onward must eventually be chosen. `ifair_maximal` proves that such a legal timeline eventually has only
  idle ticks at a common maximal schedule. There is no bound on waiting time. A maximal schedule can be a deadlock.
  With multiple initial states, extension means possible from **some** compatible start. Use one start to reason about that start specifically.
  These statements concern the two Lean models. They do not certify an OS scheduler or the fairness of a TLC search.

**Completion from a chosen start.** [Completion.lean](ChiselTla/Completion.lean) adds sufficient conditions to rule out a copy
getting stuck. `Machine.checkBegins` evaluates each listed state and command pair on the target, including unreachable pairs.
It requires a defined answer and a defined version comparison for a direct update. With `allowRefusal = false` it also
rejects any plan with an `ifUnchanged` guard. A failed check alone says nothing about reachability.
Given in-domain starts and inputs, `iready_of_check` derives `IReadyComplete` for any budget, including commands emitted along the way.

`CompletionChecks` combines these conditions with `Machine.Regular` and `TOk` throughout target reachability at the checked budget.

- `ifair_from_start` restricts both models to the same listed start, inheriting the global checks. A different start cannot supply an enabled action.
- `imaximal_settled` and `ifair_completion` show that every maximal schedule and the eventual maximal prefix of every weakly fair
  timeline leave all copies finished or explicitly refused. With `allowRefusal = false` all copies finish.
- `ifair_exists_from_start` gives at least one common fair timeline for each listed start. `ifair_completion_from_start` covers all of them.
  Neither result bounds the number of idle ticks.

**Checking the target safety premise.** [InterleaveClosure.lean](ChiselTla/InterleaveClosure.lean) proves
`Closure.ranked_target_ok` by induction on target histories. `CompletionChecks.ofRanked` replaces the premise about all
reachable configurations with finite checks on the model and a bound for each input at each listed start.

- `work s c` reserves slots for the commands emitted by `c` and their descendants. The cost of `c` is one plus its reserve.
  A direct update pays for children at the new state. A plan pays at command start, including emissions delayed until its last write.
- `Closure.Ranked` checks every defined answer for state and command membership, declared write keys and the reserve inequality.
  It checks every defined patch for every pair of listed observed and current states. Each patch and direct update must leave
  every command's reserve unchanged or smaller. This keeps the budget valid for other copies and their queues.
- The checks can reject unreachable combinations. Completion also requires `checkBegins`, `Regular` and valid starts and inputs.
  `Closure.Closed` and `CompletionChecks.ofClosed` specialize these checks to state-independent reserves.

[Conformance.lean](Conformance.lean) proves all these premises for the guarded and unguarded fixtures for **any finite number**
of copies of `plan`. Each copy needs four slots because `plan` emits `empty` and `reset`, and `empty` emits another `reset`.
The examples reject an insufficient reserve, a patch that increases another command's reserve, a malformed plan selector
and a state domain missing the result of a concurrent merge. A replay checks that a started plan survives a change of selector.

**Deterministic replay.** [InterleaveReplay.lean](ChiselTla/InterleaveReplay.lean) computes the final configuration from a start,
input list and sequence of copy indices and actions. `IRun.replays` and `IRun.deterministic` show that legal source runs with those
inputs agree, even across different sufficient budgets. Under `CompletionChecks`, `tireplay_from_start` relates each target run
to that computed configuration. Replay alone does not check budgets or schemas. [Conformance vectors](TRUSTED.md#the-vector-format)
compare replay with the native TypeScript explorer on a two-copy fixture. The proofs quantify over the Lean models.

**Checked replay.** [CheckedReplay.lean](ChiselTla/CheckedReplay.lean) adds `checkedReplay`. It checks the chosen start,
input commands, command count at each begin, emitted commands, plans, declared writes and patched results.
`checkedReplay_iff` identifies success with an `IRun` from that start with the same schedule and final configuration,
plus start and input membership. A legal prefix may still have unfinished copies.

**Safety without termination.** [Safety.lean](ChiselTla/Safety.lean) proves `Safety.sound`. The finite obligations
check a proposed inductive set, including all starts, both invariant evaluators, each direct or partial write, whole effect
and failure results, and the supplied environment relation. `Safety.covers` embeds every source prefix into `Safety.Reach`.
For a running copy it remembers the original state and version, the plan, and the previous effect's declared result.
An unchanged version implies the current state still equals the original read. An unguarded effect may write over any
state in the set. `Safety.Answers` checks emissions, planned states and declared write keys. `irun_backward_checked`
uses those checks and inductive closure to reconstruct a source run for every translated prefix. Each copy has
started at most one command per step, so the prefix length suffices as a budget. `Safety.Guarantee` gives both
directions and equality of the schedule predicates, for the full set of starts and for each individual start.
`Safety.replay_from_start`, `Safety.maximal_iff` and `Safety.fair_iff` require no termination assumption.
[Conformance.lean](Conformance.lean) checks the guard, missing states, an unsafe environment step, an unknown
emitted command and a cycle with two possible starts.

**Fault traces at command boundaries.** [FaultTrace.lean](ChiselTla/FaultTrace.lean) compares the
choice tapes of `tsOutcomes` with `byIndex` evaluated on translated expressions. `FaultTrace.Rows` checks
every region state and listed command, including ordered outcomes, queue closure and suppressed emissions.
`FaultTrace.sound` lifts these checks to any finite list of queues. Each decision gives the zero-based queue
and outcome indices. For a plan of length `n > 0`, outcome 0 succeeds, `2i + 1` crashes after `i` effects
(`0 ≤ i ≤ n`), and `2i + 2` fails effect `i` (`0 ≤ i < n`). A direct command or empty plan only admits
outcome 0. [Conformance.lean](Conformance.lean) exercises queue ordering, a sibling surviving failure,
a second queue surviving a crash, invalid choices and a cyclic machine.

**Faults between shared writes.** [EffectTrace.lean](ChiselTla/EffectTrace.lean) keeps a copy's original
read and version through its plan. A decision selects a zero-based copy and an alternative. Alternative 0
starts the command or attempts the next patch. Alternative 1 crashes before an effect, 2 fails it and 3
commits the final patch and crashes before emission. A stale guarded effect admits only refusal (0) and death (1).
`EffectTrace.Rows` compares fresh and stale decisions over a closed region. `EffectTrace.sound` proves
agreement for any finite sequence of decisions, including invalid ones. `EffectTrace.schedules` transfers
maximality and weak fairness for each fixed start and queue list, even with cyclic emissions.

**Environment writes.** `EffectTrace.mixed_sound` extends replay to a list of `Event` values.
`localStep` carries the usual copy and decision. `external i` selects an indexed environment edge,
requires its source to equal the current shared state and commits its target atomically. Every such
write advances the version. Copies retain their queues and original reads. `EffectTrace.mixed_schedules`
proves equality of legal prefixes and weakly fair timelines for each fixed start and initial queues.
An external event cannot satisfy the fairness obligation of an enabled copy.

**Finite clocks.** `EffectTrace.clock_sound` proves that resetting the clock after each external
event preserves replay. Within a prefix the absolute versions and compact versions differ by a
common offset, saturating at zero. The current version stays above any positive offset. This
preserves exactly the comparisons used by `ifUnchanged`. `EffectTrace.compact_schedules` derives
equality of legal schedules and weak fairness equivalence. The native and TLA+ explorers use
the reset to close cycles of external writes without an event limit.

**Generated certificates.** [Certificate.lean](ChiselTla/Certificate.lean) reduces regularity to checks over the keys present
in each state. `Certificate.RankedValid` also checks nonempty domains, starts, budgets, defined answers and closure.
`Certificate.rankedSound` yields `Certificate.Guarantee` for all finite input lists. The [TypeScript entry point](../src/lean-interleave.ts)
instantiates this theorem and checks each compiled answer by reduction. See [TRUSTED.md](TRUSTED.md) for the scope.

**Reachability hypotheses.** The original safety results use `Machine.Regular` (the states list some of the fields of the schema,
`Machine.keys`, each once and in its order, at least one field each, and where two states hold a field a `deepEqual` pair is one TLA+ can compare)
and `Machine.IComplete` (wherever TypeScript answers a command at a reachable configuration, the module answers its encoding).
A state may leave out a field that may be left out (an optional field of the state schema): the module's `Keys` is the set of the fields the schema declares, `Changed(p, e, k)` takes a field that one of the two states holds and the other does not as changed (and two states that both hold it by `#`), `Patched` is the record over the fields of `Keys` that the write leaves in (an effect that changes a field it leaves out removes it, one that changes a field the state does not hold adds it, and a field it does not change is kept as the state now holds it, so a field another copy wrote or removed in between is kept), `Wrote` ranges over `Keys`, and `WritesKnown` asks a declared `writes` to name a field of `Keys` whether or not the state holds it now (as `fieldNames` of `checkInterleavings`). `patched ks` and `wrote ks` of `Interleave.lean` are the same over `Machine.keys`, listing the fields in the order of `keys` (`patched_now`, `deepEq_wrote`: a write over the state it came from leaves it, and a write is a change exactly when the states are not `deepEqual`), so `ireach_forward`, `ireach_backward` and the four theorems above keep their statements with the weaker `Machine.Regular`; `WritesKnown` and `TOk.plan` now name `Machine.keys` where they named the fields of the state.
The runtime translator accepts optional command fields. A state with no fields is still outside `Machine.Regular`.
`checkInterleavingsTla` checks a projected graph for the supplied starts and copies. The graph comparison does not construct a Lean proof
of `IComplete` or `IReadyComplete`. See [TRUSTED.md](TRUSTED.md).
Given the two, what TLC reports as held keeps every invariant at every state of every interleaving and every transition at every
write that changed the state (`iheld_sound`). A copy keeps a queue of commands, the commands a command emits go to its end when the command is done, and a copy runs at most `maxCommands` commands, as `checkInterleavings` does (`IReach` takes `maxc` and that every emitted command is a command of the machine). A violation it reports by an invariant
or a transition is one of that machine (`ibroken_invariant_sound`, `ibroken_transition_sound`); these two take, besides the two hypotheses, `TOk` of every
configuration TLC reaches (`StateOK`, `PlanOK`, `WritesKnown`, `QueueOK` and `Budget` held) and a false result of the translated invariant or transition. A report of `broken` by
`StateOK` or `PlanOK` (a write left a value that is not a state, an effect declares a state the schema does not allow) is not covered by either theorem.
An emitted value that is not a record leaves the answer of the command undefined in the model (`temittedOf`, as in `Run.lean`). An effect whose `writes` names a field the state schema does not
declare is outside the correspondence (a declared field the state does not hold now is inside it): `checkInterleavings` fails at the command's entry with a `SpecificationError` that it reports as `broken` (no configuration follows, `WritesKnown m.keys` is a premise of `IRun.start`),
the module's `WritesKnown` invariant is violated and `checkInterleavingsTla` reports `undetermined`. A declared `writes` counts as a write of each field it names
even when the value it writes is the one the field holds, so such an effect advances the version and a copy that read the earlier version and declares
`ifUnchanged` is refused although the shared state did not change (`wrote`, `Changed(p, e, k)` in the module).

Transitions paired by a key (`ChiselTla/Paired.lean`): for `each: { path, by }` over an array, `Compiler.paired` writes the elements of
the two states as `before[i]` and `after[j]`, requires the keys of each array to be distinct, and holds the rule to every pair
with one key; `refusedBy` of `src/world.ts` looks the partner up by the key. `tPaired_eq` proves that TLC evaluates the former to
what the latter computes (`tUnique_eq`, `tPairs_eq`), when every element has a key, the keys are scalars (a boolean, an integer, a
tag or null; two object keys are not covered), TLC can compare them, the elements of the two arrays are of one kind and TLC can compare their encodings (`hce`: matching keys do not make two records comparable when the same payload field holds a boolean in one and an integer in the other), and TLC evaluates the rule on every pair as TypeScript does.
`ChiselTla/PairedStep.lean` lifts it to two states (`paired_clause_iff`: `Trans_i` holds of a paired transition exactly when `refusedBy`
accepts the step, given `PairedRegular`), and `ChiselTla/PairedMachine.lean` gives `cheld_paired_sound` and `cbroken_paired_sound`
for a list of paired transitions kept beside the machine (the machine has no field for them), and `ChiselTla/PairedInterleave.lean` gives `iheld_paired_sound` and
`ibroken_paired_sound` for the interleavings: the pair `(prev, s)` a write leaves is a pair of states of the machine (`IReach.good`), so `PairedRegularAll` covers it as it covers a run of one command.
A transition paired over a record (`each: { path }`, no `by`; the entries are the elements and their keys pair them) is `ChiselTla/PairedRecord.lean`: `pairedRecOk` is what `refusedBy` does (look the key up in the other record), `tPairedRec` is `\A key \in (DOMAIN before \cap DOMAIN after): before[key] = after[key] \/ (rule)`, and `tPairedRec_eq` proves TLC evaluates the latter to the former when the keys of the first record are distinct and the entries of one key are of one kind TLC can compare; there is no uniqueness to hold, since a record has one entry per key. `PairedRecRule`, `paired_rec_clause_iff` and `paired_rec_broken` lift it to two states as `PairedStep.lean` does for arrays, and `recFields` reads the empty record alike as `Val.enc` writes it (`emptyObject`) and as the translator writes it (`<<>>`, the empty function; `{{}}` is a set with no `DOMAIN`). The translator refuses `each` with `by` over a record (`refusedBy` pairs by that field, which no key stands for). There is no machine-level (`checkMachineTla`, interleavings) theorem for records: TLC cannot enumerate the keys of a record, so `toTla` refuses the state (`src/tla.ts`: `TLA+ translation requires finite, exhaustively enumerated state and command schemas`), and only `proveMachine` writes the line.

Inductive proof (`ChiselTla/Prove.lean`): `proveMachine` has tla-ts show, over every record the schemas of the state and the command allow
(`StateOK`, `CommandOK` of `Compiler.schema`), that the initial states keep the invariants, that `Step` from a state that keeps them writes one that does,
and that every command it emits is a `CommandOK` one. `FlatSchema.sok` is what `Schema.parse` accepts (an object of integers, booleans, enums, strings and nested objects, each field possibly with invariants), `FlatSchema.tok`
what `Compiler.schema` writes, and they agree on a written value (`FlatSchema.sok_iff`). `Schema.parse` checks the invariants of a field and `Compiler.schema` adds them to its
predicate: a field with invariants is `FieldKind.refined`, whose rules read the value as the local `self`, and both predicates then refuse `-1` for `{n: int().min(0)}`
(the examples after `FieldKind.ok_iff`). The agreement needs each rule of a field to be typed (`Rule.ok`) and within the range the typed fragment reads (`Rule.fits`) wherever the field
holds a value of its type (`RecSchema.Good`, which asks `FlatSchema.Good` of the fields and the same of the rules on the record, a premise of every theorem here): a typed linear term may leave the range of TLC's integers while TypeScript still computes it.
Arrays of a leaf are covered: `FieldKind.arr elem lo hi` (`ok`: the length bounds and each element of the element kind; `tok`: the same read from `Seq`, whose `Seq(carrier)` membership the element's own predicate implies), with invariants as a `refined` around it. Such an invariant, and one on a record that holds an array field, may read `$length()` and quantify over the elements (`selfElems` names them for `Rule.okIn`, `selfEnv_elemTyped` proves the environment has them, `Rule.agreeIn` then gives the agreement; examples `nonnegItems`). The rules of the machine itself (`Machine.invariants`, `update`) keep `Rule.ok`, so there an array is read only through `$length()`. Not covered: arrays of objects, arrays or optionals, and writing an element or growing an array. Invariants written on a sum are not covered (those on the object that is the state or the command itself are: `RecSchema`).
`Obligations` states the theorems of the module over `tok` (`init`, `step`, `emit`), `prove_sound` shows the first two hold of every state of `PReach` (any command the
command schema allows) and `prove_emit_sound` that a command emitted at such a state is one the command schema allows, so a run that queues it stays inside
`PReach`. Both are for a machine without effects, take the typing of the invariants, the update and the emission (`Rule.ok`, `Expr.ty`), and carry the range
premise (`Rule.fits`, `Expr.fits`) at every state and command the schemas allow. `StepObligations` states the other two theorems `proveMachine` has tla-ts discharge
(each transition `s = Step.state \/ Transition_i(s, Step.state)`, and for each command a precondition names, that it allows the change and forces it, `Req = ~(s = Step.state)`),
and `prove_step_sound` shows that, with `Obligations`, every step from a state of `PReach` satisfies `Machine.StepOk` (the transitions and the preconditions TypeScript holds a
step to). Effects (`ChiselTla/ProveEffects.lean`): with effects `proveMachine` quantifies every obligation over `\A r \in Outcomes(s, c)`. `EffObligations` states them over
`TMachine.touts` (`Outcomes` is a set in TLA+ and a list here, which may repeat an outcome; the obligations and theorems read only whether an outcome is a member) (the state an outcome leaves keeps the schema and the invariants, the commands it emits are commands of the schema, the transitions hold of the change, and the
precondition allows the change and, unless an effect failed or the process died, forces it); `touts_complete` shows that where TypeScript computes the outcomes so does TLA+ when
the effects and the emission are typed (`EffDecl.typed`, `Expr.ty`) and within the range of TLC's integers (`EffDecl.fits`, `Expr.fits`, premises of every theorem here), `PReachE` is the states reached through the outcomes of any command of the schema, `prove_eff_sound` shows the invariants and the schema hold
there, and `prove_eff_outcome` that the commands an outcome emits are commands of the schema and that TypeScript holds the step to `Machine.StepOk` with the `stopped` of the outcome.
Paired (`each`) transitions for machines without effects (`ChiselTla/PairedProve.lean`; it speaks of plain `PReach` steps, not of the outcomes `PReachE` follows): `PairedStepObligations` is the obligation `proveMachine` has tla-ts discharge for each of them, and `prove_paired_sound` shows that with it every step from a state of `PReach` is accepted by `refusedBy`. `proveMachine` takes arrays of leaves only, which have no key, so `PairedRegular` (which says the state holds an array of records at the path) cannot hold of such a state and the theorem is vacuous for the schemas `FlatSchema` covers today; it is stated now so that it applies once the schema kinds below are added, and `PairedRegular` over the states the schema allows stays its hypothesis. `prove_paired_rec_sound` is the same statement for a transition paired over a record (`PairedRecRule`, `PairedRecObligations`, `PairedRecRegular`). `proveMachine` itself now takes `c.record(...)` fields (`Compiler.schema`: `DOMAIN v \subseteq STRING /\ \A k \in DOMAIN v: …`), but `FieldKind` has no record kind, so the theorem is still about `PairedRecRegular` as a hypothesis over the states, not about states `FlatSchema` generates.
Optional fields: `FieldKind.optional b` is a field that may be left out (`FieldKind.required` is false), `FlatSchema.sok` and `tok` take a record that holds every required field, no key the schema does not declare, and each field that is there at its kind (`StateOK`: `required \subseteq DOMAIN s /\ DOMAIN s \subseteq keys /\ (k \in DOMAIN s => ...)`), and `Machine.carry` names the fields a transition carries as the state before holds them (`evalUpd`: the fields it writes, then those of `carry` the state holds, left out where it leaves them out; `evalUpd_agree`, `tevalUpd_sound`). A rule reading an optional field is not typed (`gammaOf` has no kind for it), as TypeScript refuses such a comparison where it is written, so the theorems hold of none. Nested objects: `FieldKind.obj fields` is a field that is itself a record of the schema (`FlatSchema.sok`/`tok` are mutually defined with `FieldKind.ok`/`tok`, `FieldKind.ok_iff` and `FlatSchema.sok_iff` are proved together), `gammaOf` types a path of any depth through required objects (`pathKind`; a path through an object that may be left out is not typed), and `gammaOf_typed` reads a field of the value at that path (`FlatSchema.typed_path`). An invariant on a whole nested object (`c.object({...}).refine(v => v.reserved.$lte(v.onHand))`) is `FieldKind.refined (.obj fields) rules`: the rule reads the object as the local `self` and a field of it through a path (`self.reserved`), which `selfSchema` types as `pathKind` types a path of the state (`selfEnv_typed`), so `FieldKind.Good` holds for it and `FieldKind.ok_iff`, hence every theorem of `proveMachine`, covers it with no change of their statements (`ordered` in `Prove.lean` is a worked case). An invariant on the whole state or the whole command (`c.object({...}).refine(...)` at the top) is `RecSchema` (`fields` and `rules`, read as the local `self` over the record, `RecSchema.sok`/`tok`/`Good`, `RecSchema.sok_iff`; `RecSchema.empty` has no rules): every theorem that took a `FlatSchema` (`prove_sound`, `prove_step_sound`, `prove_emit_sound`, `prove_paired_sound`, `prove_eff_sound`, `prove_eff_outcome`, `Obligations`, `EffObligations`, `gammaOf`, `PReach`, `PReachE`, and so on) takes a `RecSchema` now, and a rule-free schema is `⟨fields, []⟩` (`RecSchema.sok_of_fields`, `RecSchema.good_of_fields`). `test/prove-whole-invariant.test.ts` proves a machine whose state and command each have one, shows a step that relies on the command's invariant is proved with it and not without it, and does not claim a proof of a write that breaks the state's. `int64` and literal fields: `FieldKind.int64` is a whole number of 64 bits (`int64Ok`, the range `Compiler.schema` writes) and `FieldKind.lit v` is the one value `v`, a boolean, a safe integer or a string (`Val.scalar`; `FieldKind.Good` asks it, and `Val.enc_inj_scalar` is what makes both predicates agree on it: a scalar is the only value written as it is written). An `int64` field is typed as an integer (`FieldKind.ty`), so a rule reads it like any other, but a value past 2^53 − 1 is outside `Rule.fits`, so `hfitInv`/`hfitUpd` cannot be given for a rule that reads such a field. TLC refuses an initial value past 32 bits (observed: `proveMachine` answers `undetermined` with `TLA+ translation cannot represent the integer 9007199254740993: TLC reads integers from -2147483648 to 2147483647`), so an `int64` field is proved only for initial values within it, and a write that may leave the safe range is not proved. Sums: `FieldKind.sum cases` is a field that is a `c.variants(d, …)`; each case is the record schema of its fields with the discriminant as a literal field of the case's tag (`(d, .lit (.tag t)) :: fields`), `ok` is that some case accepts the record (`∃ p, ∃ _ : p ∈ cases, FlatSchema.sok p.2 r`) and `tok` is the same through `TVal.ofRec`, which is what `Compiler.schema` writes as `(value.d = "t" /\ DOMAIN value = {…} /\ fields) \/ …`, so the case a value names decides which fields it may hold. `FieldKind.ok_iff` covers it with no change of any theorem statement (`Good` asks each case to start with its discriminant as a literal of its own tag, and its fields to be `Good`; examples `payment` in `Prove.lean`, and `test/prove-sum.test.ts`, which proves a machine that carries a sum and one that writes a literal case of it, and does not claim a proof of a write that leaves the cases or breaks a case's bound). A sum is typed as an object (`FieldKind.ty`), and `FieldKind.fields?` is `none` for it, so a rule that reads a field of a sum (`s.payment.limit`, `s.payment.kind`) is not typed and the theorems hold of none, though the translator writes it: the model has no narrowing by the discriminant. Not covered yet: reading a field of a sum in a rule (writing a nested record afresh is covered: `Expr.emptyRec` and `Expr.recCons`, #190). Objects whose fields are all optional (`FieldKind.obj` of fields that are all `FieldKind.optional`) are not attempted either: how `Compiler.schema` writes an object with no required field is `{} \subseteq DOMAIN v /\ …`, but an absent such object is the empty record, which TLC reads as `{}` and refuses to compare with a record that has a field (see the interleavings paragraph above and `lean/TRUSTED.md`), so an equality of two values of it that the translated module writes (`unchangedFormula`, `s = r.state`) can be undefined where the model says `deepEqual`.

Budget (`ChiselTla/Budget.lean`): `Next` runs a queued command only while `depth < MaxCommands`, and `Budget` (`pending = <<>> \/ depth < MaxCommands`) is
checked, so an exploration cut off by the budget is reported `undetermined`, never `held`. `follow` throws a `MachineLimitError` when `maxCommands` steps have run and a command is still queued; `UReach`
is the run with no such limit. `budget_exhaustive` (premise `Machine.CComplete`; without it `Budget` could hold on the TLA+ graph because a TypeScript step is missing
from it): when `Budget` holds at every configuration TLC reaches, every configuration of the unbounded run is one `CReach` has, so the theorems about `CReach` cover
every run. `budget_exceeded` (premises `Machine.CAccepts` and `TypeOK` of every configuration TLC reaches): a reported violation is a configuration the unbounded run
reaches with a command still queued, so `undetermined` is not a false alarm.

Effect-record bookkeeping (`ChiselTla/Records.lean`): `Compiler.value` adds `failure`, `hasFailure`, `ifUnchanged`, `writes` and `hasWrites` to every effect record
(`0`, `FALSE`, `FALSE`, `<<>>` where the model declares none). `effTVal` is the TLA+ record `Compiler.value` writes (a `TVal.record` of the declared fields, then the
defaults and the flags, in the order `src/tla.ts` pushes them), and `readFailure` (`IF hasFailure THEN failure ELSE <before>`), `readIfUnchanged` and `readWrites` read a field
back by name as the module does. `readFailure_eff`, `readIfUnchanged_eff` and `readWrites_eff` show that what is read is the declaration `Run.lean` and `Interleave.lean`
use, and `failOutcomesRec_eq` that the failure outcomes read from the records are the ones `outcomesOf` lists.

Not covered yet: quantifiers and `map` in a machine's own rules (an array field of a schema is named now, but `prove_sound` and the theorems after it keep `Rule.ok`, which names no elements; a scope cut), the element of an element (needs a schema that is a tree of kinds; a scope cut), and the
constructs the model leaves out: a static `construct` (the translator parses its value with the schema and writes the result as a literal; the model has no node for it, so it has no
agreement theorem; `fold` over an array of integers or booleans is covered, with an integer or boolean accumulator) and `call`, temporal values, `quotient` on its own and a `construct` of a dynamic value (the translator refuses them).
The rendering of rules and expressions into the text tla-ts reads is covered by the translation validation in `src/tla-validate.ts`, and, for the
fragment below, by the check of the text itself (`lake exe validate`, next section).

## Is the text the translator writes the text of the tree it means?

`ChiselTla/Syntax.lean` is the tree of the text (`TX`: comparisons, `/\`, `\/`, `~`, `\A`, `\E`, `IF`, `LET`, `[i \in 1..Len(s) |-> b]`, `+`, `-`, `*`, `Len`, field and
index access, and integer, boolean, string and `Null` literals, sequences `<<a, b>>`, records `[f |-> v]` and `{{}}`, and a record with a field that is no identifier, written `[field3 \in {"a b"} |-> CASE field3 = "a b" -> v]` with `fieldN` from the same counter as the other generated names, taken before the values of its fields), every binary form in its own parentheses, with the meaning TLC gives it (`TX.eval`; an order is defined between
integers only). `Render.lean` writes it as characters, `Parse.lean` reads characters back, refusing a text that leans on a precedence or on a missing space, and
`Compile.lean` (`compRule`, `compExpr`) writes the tree `Compiler.rule` and `Compiler.value` write for a rule and an expression, with the same counter for
`elementN`, `indexN` and `localN`, and n-ary `and`/`or` as one flat form. `RoundTrip.lean` proves the round trip: **for a tree with one reading (`TX.wf`) and any fuel at
least its size, `TX.parseWith fuel (TX.render t) = some t`** (`parseWith_render`; axioms `propext`, `Classical.choice`, `Quot.sound`). `TX.wf` is a decidable condition:
a name of the state or the command is an identifier that is no word of the text (`TRUE`, `FALSE`, `Null`, `Len`, `IF`, `LET`, `CHOOSE`) and no generated name, a form with a list of
items has at least two (binary forms exactly two), a field is written `.f` for an identifier and `["f"]` for any other, an index is not written as a string.

`conformance/generate.ts` runs the real `Compiler` on the rules and expressions it builds (a new `Compiler` for each, so the counter starts at 0) and writes each rule or expression as
JSON (`kind: "rule"` or `"expr"`) with the text the translator wrote to `conformance/pairs.json`; `lake exe validate conformance/pairs.json 3000` writes the text from the same JSON with `compRule`/`compExpr`
and `TX.render`, compares it character by character with the translator's, evaluates `TX.wf`, and reads the translator's text back with `TX.parse`. It prints how many pairs it
checked, how many differ and how many are outside the fragment, and exits 1 on any difference, any pair whose tree has no one reading, or fewer checked pairs than the
number given (so a generator that stopped writing pairs the fragment holds cannot pass). The generator reads each comparison as the translator does and writes the form it picks: a comparison with a decimal in it written in units of the finest scale (`RuleN.dec`, with the
operands as constants, positions with their scale, or linear forms), an order of text, of an enum, through `Rank` (`RuleN.rank`, the tree `TX.rank` renders `(CHOOSE i \in 1..Len(Rank): Rank[i] = x)`), an order of booleans as `=` and `/\ FALSE` (`RuleN.order`),
`hasKey` as `(k \in DOMAIN r)` (the separator `Sep.mem`) and `includes` as a `\E` over the indices with a bare equality as its body (`TX.incl`, with a fresh `elementN`). The decimal rules are read against a machine that holds decimals of several scales,
since a machine that holds one makes the translator refuse a field whose scale it cannot tell. A rule the translator refuses, or whose form this does not write (`startsWith`, `endsWith`, `contains`), is not in `pairs.json`, and `Compile.lean` answers `none` (counted as outside the fragment) for a tree it cannot write.
`conformance/generate.ts` also writes, with `kind: "module"`, the module `toTla` writes for each of a few machines (`pairVersion` 6). `ChiselTla/Module.lean` is that module as a `Shape` (name,
effects, crashes, the field commands are told apart by, the case of each precondition, how many of each set element, invariant and transition) and the trees in its holes, each line a `Pattern` of
text and holes; `CompileModule.lean` (`compModule`) writes it as `toTla` does, compiling `Step`, the invariants, the transitions, goals, terminal predicate, preconditions and then the states, the commands and the initial states with one counter; `Compile.lean`
writes the expressions a step holds (`record`, `list`, with the fields `Compiler.value` adds to an effect and to the answer of a step) and takes from the caller whether an order compares two integer fields (`ints`, which a wrong claim shows as a
difference of text). `RoundTripModule.lean` proves `readModule_render`: for trees with one reading (`TX.wf`) that fit the shape (`Fit`: as many trees as holes in each line), with `fuel` at least the size of each tree, `readModule fuel sh (renderModule sh fills) = some fills`. `lake exe validate conformance/pairs.json 3000 10` requires ten modules
checked; the text outside the holes is checked as text only (a changed character in `Budget` makes every module differ). A module whose trees hold an order of text also has the line `Rank == <<…>>` (`Shape.rank`, `rankOf`: every string of the trees once, in code point order), and the generator builds machines with an order of an enum, with relations (one with both, a string only the relation writes), with decimals, and with transitions paired by the key of an array (`TrKind.arr`: a line of 13 holes, `trPattern`; `compPaired` writes the trees, the rule compiled with `before` and `after` standing for the elements at `i` and `j`). `conformance/generate.ts` also writes, with `kind: "interleave"`, the module `interleavingsToTla` writes for a few machines (a shop with effects and each of `ifUnchanged` and `writes`, a machine with an order of text, a transition paired by the key of an array). `ChiselTla/ModuleInterleave.lean` is its `IShape` (name, number of copies, fault flag, optional external write count, budget, `Rank`, the text of `CommandOK`, how many of each set element, invariant and transition) with its lines as `Pattern`s, `CompileInterleave.lean` (`compInterleave`) writes it as `interleavingsToTla` does (`Step`, the initial states, the invariants, the states, the transitions, `CommandOK` through `compSchema`, the external state pairs, then the commands of the copies), and `RoundTripModule.lean` proves `readInterleave_render` as it does `readModule_render`. `lake exe validate conformance/pairs.json 3000 10 5 11` requires at least five such modules.

The generator emits each interleaving fixture in four modes, including a two-effect checkout with declared failure states. A positive interleaving minimum requires all combinations of faults and external writes. Lean checks the exact text of `Crash`, `Fail`, `WriteCrash`, `External` and `Next` when present. It also reads the ordered `Changes` tuple back as a syntax tree, including reverse and equal-value writes.

The induction module of `proveMachine` is covered the same way (`kind: "induction"`): `ChiselTla/ModuleInduction.lean` is its `NShape` (whether the machine has effects and crashes, the field the commands are told apart by, the cases with a precondition, the text of `StateOK`, of `CommandOK` and of `unchangedFormula`, how many initial states, invariants and transitions) with its lines as `Pattern`s (the `THEOREM` lines are fixed text around the holes of a transition and a precondition), `CompileInduction.lean` (`compInduction`) writes it as `proveMachine` does (`Step`, the schema of the state and of the command through `compSchema`, which here also writes `Seq(…)` of an array of a leaf and a field that may be left out, the invariants, the transitions reading the state a step leaves as `r.state` or, without effects, as `Step(s, c).state` (`TX.call`), the preconditions, the initial states), and `RoundTripModule.lean` proves `readInduction_render`. The fourth minimum of `validate` requires eleven such modules checked. Transitions paired by the keys of a record are not in the modules, and the generator builds no transition paired by the key of an array for the induction module (`proveMachine` now writes the schema formula of an array of objects, but the generator does not build one), nor can a rule that orders text (`proveMachine` refuses it, the module having no `Rank`).
The general correspondence between `compRule` or `compExpr` and the source semantics remains open. The quantified predicates above have a separate proof. The generated pairs cover only the machines and expressions the generator builds.

```sh
npx tsx lean/conformance/generate.ts lean/conformance/vectors.json lean/conformance/pairs.json   # from the repository root
cd lean && mise exec -- lake build validate && mise exec -- lake exe validate conformance/pairs.json 3000 10 5 11
```

## Does the model compute what chisel computes?

The theorems are about the semantics in `ChiselTla/Core.lean`, which were written by hand from `src/rule.ts` and `src/model.ts`.
`conformance/generate.ts` builds about 6,000 rules with the term API a user writes them with (comparisons of every pair of
operands and operator, connectives, `all` and `any`, linear terms, lengths, absent fields, records with their keys in another order),
evaluates them against several states and commands with the real `holds`, and writes the answers; `lake exe conformance` evaluates
the same rules with `Rule.ts` and reports every vector on which the model and chisel differ. It also builds about 2,000 vectors of model expressions (`choose`, `bind`, `map`, `fold`, the add, subtract and multiply of whole numbers, and objects whose fields are expressions, nested, chosen between, with a name that is no identifier; a run holding an absent value is left out, since `interpret` answers `undefined` there and the model nothing, including products past the safe integers) and runs them with the real `interpret`: `Expr.ts` must give the value chisel computed, or none where `interpret` throws, and `TExpr.eval` of the translation must agree with tla-ts evaluating the translated text against that value (not compared where the answer is past TLC's 32 bits or the translator refuses the expression; `call`, text and temporal expressions are not among them, and a run answering `-0` is left out). Writing these vectors showed that the translator wrote `x * -2`, a precedence conflict in TLA+, which it now writes `x * (-2)`. Changing the model (an absent side,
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

The conformance vectors are rules (`holds` and the formula printed for it) and expressions (`choose`, `bind`, `map`, objects of expressions and the arithmetic of
whole numbers, run with `interpret` and compared with the model and, where the translator writes them, with tla-ts). `call`, text, temporal
expressions and arrays of expressions are not among them, and are outside the Lean expression model altogether (`Expr` has no form for them); the translation validation
compares the translated `Step` with `evaluateCommand` for every reachable state, and the soundness of the arithmetic (`Expr.sound`) is about
the forms the model has.

```sh
cd lean
mise install     # Lean 4.36.0, pinned in mise.toml for Apple Silicon macOS (elsewhere use elan: lean-toolchain pins the same version)
mise exec -- lake build
```
