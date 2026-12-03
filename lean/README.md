# ChiselTla

A Lean 4 development proving that `src/tla.ts` translates a chisel machine to TLA+ faithfully. What it rests on (what is proved, what is checked by sampling or at run time, and what is trusted) is in [TRUSTED.md](TRUSTED.md).

The model is in `ChiselTla/Core.lean` (the source semantics of `src/rule.ts` and `src/model.ts`, the TLA+ semantics, and the
translation of `Compiler`). `ChiselTla/Agree.lean` proves that, for a rule or expression the translator accepts over a state and
a command that keep what the schemas promise, the translated TLA+ is defined and means what TypeScript computes.

Covered so far: booleans, integers, enum tags, null (the model value `Null`, which TLC finds equal only to itself and different from a value of any other kind), arrays (sequences) and records nested to any depth, read through paths (`state.a.b`); `==` and `!=` of two values of one kind (records by their fields in any order, arrays element by element), the four orders of integers, of strings and enum tags (through the table `Rank` of the strings the module writes, in code point order) and of booleans (`<` and `>` never hold, `<=` and `>=` hold when the two are equal); integer linear terms (`2 * a + b + 3`); add, subtract and multiply of whole numbers (`Arith`, with the range of an integer TLC holds); a field that may be left out (one record per presence); array lengths (`Len`); `and`, `or`, `not`; `bind` and `map`, and `all` and `any` over arrays (typed and shown to agree by `Rule.agreeIn` and `Expr.agreeIn` for an array a field holds whose element kind the caller names; a machine's schemas name no array, so a machine has no quantifier or `map` yet: a scope cut); `choose`.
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
TypeScript's machine keeps them at every state it reaches (`held_iff`). Writing null apart from every other value (the model value `Null`, `TVal.null`, with `TVal.same` answering `false` against any other kind where `=` would otherwise be an error), and an object with no field as `{{}}` since no TLA+ record has no field, is what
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

What each claim holds for, so that none is read wider than it is:

- **The typed fragment.** `Rule.agreeIn` and `Expr.agreeIn` (the translation is defined and means what TypeScript computes) hold for what `Rule.okIn` and `Expr.tyIn` accept: comparisons, `and`, `or`, `not`, the quantifiers `all` and `any`, `choose`, `bind` (read as the kind of its value), `map` and the arithmetic of integers (`add`, `sub`, `mul`, with both operands and the answer within TLC's 32 bits, `Expr.fits`). A quantifier and a `map` range over an array a field holds, whose element kind the caller names (`Elems`, which `Env.ElemTyped` makes a promise about the state), and their body is read with the element as a field of that kind (`Schema.bound`; a name shadows an outer one of the same name). `Rule.agree` and `Expr.agree` are the same for a machine, whose schemas (`FieldKind`) name no array, so a rule of a machine has no quantifier and an expression of a machine has no `map` (`bind` and arithmetic are typed there). That is a scope cut, not a limit of the technique: `FieldKind` has no array. What stays outside: the element of an element (an array of arrays, or a record or an array inside an element, whose path the schema does not give a shape), which needs a schema that is a tree of kinds, and the forms the compiler also writes (a static `construct`, strings), covered by the soundness results (`Rule.sound`, `Expr.sound`: where the translation is defined, it is what TypeScript computes) and the translation validation. The result for a machine (`reach_iff`, `held_iff`) is about a machine of the fragment `Machine` describes.
- **Range.** This is about integer linear terms (`a + b - 2`; a linear term with a decimal part is translated in comparisons and, with the sum, difference and product of decimals, in updates, in units of the finest scale: `Decimal.lean` proves, for any two decimals given as a count and a scale, that comparing their counts at the finest scale is the exact comparison and that the sum, difference and product of the counts are the exact ones (`add_agree`, `sub_agree`, `mul_agree`, with `store_agree` for storing a result at the coarser scale of its field), but it does not model the compiler's reading of a term, so that reading, the digits of a value and the scale of a field are covered by the translation validation and `test/tla-decimal.test.ts`, not by a theorem; a unit count past 32 bits is as refused as any other integer). TLC reads integers of 32 bits and refuses any operation whose result, or any literal, is past them, so a term whose constant, a coefficient, a product or a partial sum (added left to right, in the order the translator writes them) leaves 32 bits is refused by TLC (the report is `undetermined`) and is no value of the model of TLA+ (`tlinear`). TypeScript (`readLinear` in `src/rule.ts`) computes the same sum exactly and throws only on a total past the safe integers, so between 2^31 and 2^53 TypeScript has a value where TLC has none. `Term.fits` says that no linear term of what is evaluated is out of range at a state and a command; the agreement theorems, `Machine.Wf.update_fits` and `Machine.complete_of_wf` carry it as a premise, and no correspondence is claimed where it fails.
- **Text.** TypeScript compares text as NFC and TLC compares what is written; the model compares code points. The two agree for text in NFC: `string()` parses to NFC, and the translator refuses a string it is given that is not in NFC (`Compiler.value`), which covers a `rawString()` value that keeps non-NFC text and a literal of a rule written in another form.
- **Negative zero.** TLA+ has one zero, and `deepEqual` tells `-0` from `0` inside an array or a record, so the translator refuses a `-0` it is given as a value or a literal (`Compiler.value`); `Val.int` has no negative zero. A `-0` that arithmetic computes at run time (`multiply(-1, 0)`) is not a value the translator is given: TLA+ writes it as `0`, and the effect shows only where a state holds it inside an array or a record, which the translation validation compares for the states and commands it lists.
- **One answer shape.** `Machine.effects` is one list of effect declarations for every command: a machine whose transition chooses, by the command, between a direct state and a list of effects, or between lists of different length, is outside what `Run.lean` covers, though `chisel` translates it and the translation validation compares it pair by pair.
- **Order of text.** TLA+ orders integers only, so the module lists the strings it writes, sorted by code point as `compareText` orders them, in `Rank`, and `a < b` compares the places of the two strings in the table, each a `CHOOSE i \in 1..Len(Rank): Rank[i] = x`. `Env.table` is that table, and the proof that it is sorted is a field of `Env` (`table_sorted`), so no theorem holds for a table out of order. `Rule.fits` asks that every string an ordering compares is in the table: a string outside it makes `CHOOSE` fail in TLC (the report is `undetermined`) and is no value of the model of TLA+ (`tagRank` is `none`). Lean orders strings by `String.lt`, the lexicographic order of code points, which is what `compareText` computes on NFC text; the translator takes a table made of the strings it wrote, and no theorem says the TypeScript that builds the table sorts it as `compareText` does (the conformance vectors and the translation validation check that on the machines they run, and a test with U+FFFF and U+10000 fails when the table is sorted by UTF-16 units). `prove-machine` orders integers only and still refuses the others.
- **Field order.** The model takes a state as one of the listed states as a list, so a field written in another order than the schema lists them is not taken, though TypeScript parses the answer in schema order and TLA+ compares records by field name. `Machine.Ordered` (held by `Machine.Wf`) is the restriction: the update, and each effect of `Run.lean`, writes the fields in the order the states list them. The same holds of a command a transition emits: it is taken as one of the listed commands by its field list. A machine that writes them in another order is translated and validated, and the theorems say nothing of it. `Rule.fits` is conservative in the same way: it asks every term of a rule to fit, the right side of an `and` or `or` a short circuit would not evaluate included.
- **The plan is accepted whole.** TypeScript reads a transition that declares effects against the schemas before it performs the first (every state an effect leaves, every state it leaves on failure, every command emitted), and refuses all of it if one is outside the domain; `TypeOK` of the outcome TLC chose cannot say so (when `crashes` is false, a state the first of two effects leaves is no outcome when the second declares its own failure state; with `crashes`, that state is also a death outcome). `Machine.PlanOk` is that acceptance, `CReach` takes a step only where it holds, and the backward results (`cbroken_*`) take `Machine.CAccepts` as a premise: where TLC defines the outcomes of a command that `Next` takes, TypeScript accepts the plan. The module of an effectful machine now checks it itself, as the invariant `Plans` (the plan of every command `Next` takes, in the domain; `TMachine.PlansOk`), and `caccepts_of_plans` derives `CAccepts` from `CComplete` and `Plans` held at every configuration TLC reaches, so a `held` report needs no sampled comparison for this premise. A `Plans` violation is reported as `broken`, as a `TypeOK` one is. The translation validation's second direction (a pair TypeScript refuses must not be accepted by the translation, `accepts what TypeScript refuses`) is still made.
- **The outcomes are tied to the TLA+ text by a test, and in part by `OutcomesText.lean`.** `outcomesOf` is one definition for both sides, so `touts_sound` shows two copies of it agree; `outcomesOf_byIndex` (`ChiselTla/OutcomesText.lean`) proves that its recursion lists the outcomes the three clauses of the `Outcomes` text describe (a singleton success set and two comprehensions indexed by the effect, the failures and, with `crashes`, the deaths), in the same order, but not that the string is that text; that it is what the `Outcomes` of `src/tla.ts` computes rests on the cases worked out by hand in `Run.lean` and on `test/tla.test.ts` (`lists the outcomes of the effects as the model of the proof defines them`), which evaluates `Outcomes` of a generated module in tla-ts and compares it with those cases (the failure state each effect declares or the state before it, the death points, the success state), and on the translation validation of the step's effect records (`hasFailure`, `failure`).
- **The completeness premise.** `Machine.Complete` and `Machine.CComplete` are what the translation validation checks of every reachable pair. A report with `validation.status: "validated"` checked all of them; one with `"sampled"` (past `validationLimit`) checked a spread, which does not establish the premise, so the results that rest on it (`held_sound`, `cheld_sound`) are about a validated report only.

Interleavings (`ChiselTla/Interleave.lean`): `interleavingsToTla` runs each copy of a command as `Begin(p)` and `Run(p)` over
one shared state, with a version counter that an effect declaring `ifUnchanged` is refused on. `IReach` is the writing
`checkInterleavings` makes (a copy is `idle`, `running`, `finished` or `refused`), `TIReach` the configurations TLC reaches, and
the two simulate each other (`ireach_forward`, `ireach_backward`; the TLA+ side keeps one record per copy where the module keeps
one function per variable, which is a packaging difference only). Two hypotheses carry what the translation validation of `checkMachineTla` checks:
`Machine.Regular` (the states list the same fields, and where two states hold a field a `deepEqual` pair is one TLA+ can compare)
and `Machine.IComplete` (wherever TypeScript answers a command at a reachable configuration, the module answers its encoding).
`checkInterleavingsTla` renders the module and runs tla-ts on it; it attaches no `validation` record, so `Machine.IComplete` is not established by an
interleaving report and has to be established separately (for instance by `checkMachineTla` on the same machine).
Given the two, what TLC reports as held keeps every invariant at every state of every interleaving and every transition at every
write that changed the state (`iheld_sound`). A copy keeps a queue of commands, the commands a command emits go to its end when the command is done, and a copy runs at most `maxCommands` commands, as `checkInterleavings` does (`IReach` takes `maxc` and that every emitted command is a command of the machine). A violation it reports by an invariant
or a transition is one of that machine (`ibroken_invariant_sound`, `ibroken_transition_sound`); these two take, besides the two hypotheses, `TOk` of every
configuration TLC reaches (`StateOK`, `PlanOK`, `WritesKnown`, `QueueOK` and `Budget` held) and a false result of the translated invariant or transition. A report of `broken` by
`StateOK` or `PlanOK` (a write left a value that is not a state, an effect declares a state the schema does not allow) is not covered by either theorem.
An emitted value that is not a record leaves the answer of the command undefined in the model (`temittedOf`, as in `Run.lean`). An effect whose `writes` names a field the state does not
have is outside the correspondence: `checkInterleavings` throws at the command's entry (no configuration follows, `WritesKnown s` is a premise of `IReach.start`),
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
The transitions paired by the keys of a record are not covered.

Inductive proof (`ChiselTla/Prove.lean`): `proveMachine` has tla-ts show, over every record the schemas of the state and the command allow
(`StateOK`, `CommandOK` of `Compiler.schema`), that the initial states keep the invariants, that `Step` from a state that keeps them writes one that does,
and that every command it emits is a `CommandOK` one. `FlatSchema.sok` is what `Schema.parse` accepts (an object of integers, booleans, enums, strings and nested objects, each field possibly with invariants), `FlatSchema.tok`
what `Compiler.schema` writes, and they agree on a written value (`FlatSchema.sok_iff`). `Schema.parse` checks the invariants of a field and `Compiler.schema` adds them to its
predicate: a field with invariants is `FieldKind.refined`, whose rules read the value as the local `self`, and both predicates then refuse `-1` for `{n: int().min(0)}`
(the examples after `FieldKind.ok_iff`). The agreement needs each rule of a field to be typed (`Rule.ok`) and within the range the typed fragment reads (`Rule.fits`) wherever the field
holds a value of its type (`FlatSchema.Good`, a premise of every theorem here): a typed linear term may leave the range of TLC's integers while TypeScript still computes it.
Invariants written on the object that is the state or the command itself, on a sum, an array or the other kinds, are not covered.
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
Paired (`each`) transitions for machines without effects (`ChiselTla/PairedProve.lean`; it speaks of plain `PReach` steps, not of the outcomes `PReachE` follows): `PairedStepObligations` is the obligation `proveMachine` has tla-ts discharge for each of them, and `prove_paired_sound` shows that with it every step from a state of `PReach` is accepted by `refusedBy`. A `FlatSchema` state holds no array, so `PairedRegular` (which says the state holds an array at the path) cannot hold of one and the theorem is vacuous for the schemas `FlatSchema` covers today; it is stated now so that it applies once the schema kinds below are added, and `PairedRegular` over the states the schema allows stays its hypothesis.
Optional fields: `FieldKind.optional b` is a field that may be left out (`FieldKind.required` is false), `FlatSchema.sok` and `tok` take a record that holds every required field, no key the schema does not declare, and each field that is there at its kind (`StateOK`: `required \subseteq DOMAIN s /\ DOMAIN s \subseteq keys /\ (k \in DOMAIN s => ...)`), and `Machine.carry` names the fields a transition carries as the state before holds them (`evalUpd`: the fields it writes, then those of `carry` the state holds, left out where it leaves them out; `evalUpd_agree`, `tevalUpd_sound`). A rule reading an optional field is not typed (`gammaOf` has no kind for it), as TypeScript refuses such a comparison where it is written, so the theorems hold of none. Nested objects: `FieldKind.obj fields` is a field that is itself a record of the schema (`FlatSchema.sok`/`tok` are mutually defined with `FieldKind.ok`/`tok`, `FieldKind.ok_iff` and `FlatSchema.sok_iff` are proved together), `gammaOf` types a path of any depth through required objects (`pathKind`; a path through an object that may be left out is not typed), and `gammaOf_typed` reads a field of the value at that path (`FlatSchema.typed_path`). Not covered yet: arrays, sums, `int64` and literal fields, invariants on the state or the command as a whole (a nested object included), and writing a new nested record (the model's `Expr` has no object construction).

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

Not covered yet: quantifiers and `map` in a machine (`FieldKind` names no array; a scope cut), the element of an element (needs a schema that is a tree of kinds; a scope cut), and the
constructs the model leaves out: a static `construct` and string literals (the translator writes them; the model has no strings or constructed values, so they have no
agreement theorem) and `fold`, `call`, temporal values, `quotient`, `divide`, `round` and a `construct` of a dynamic value (the translator refuses them).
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
`conformance/generate.ts` also writes, with `kind: "module"`, the module `toTla` writes for each of a few machines (`pairVersion` 3). `ChiselTla/Module.lean` is that module as a `Shape` (name,
effects, crashes, the field commands are told apart by, the case of each precondition, how many of each set element, invariant and transition) and the trees in its holes, each line a `Pattern` of
text and holes; `CompileModule.lean` (`compModule`) writes it as `toTla` does, compiling `Step`, the invariants, the transitions, the preconditions and then the states, the commands and the initial states with one counter; `Compile.lean`
writes the expressions a step holds (`record`, `list`, with the fields `Compiler.value` adds to an effect and to the answer of a step) and takes from the caller whether an order compares two integer fields (`ints`, which a wrong claim shows as a
difference of text). `RoundTripModule.lean` proves `readModule_render`: for trees with one reading (`TX.wf`) that fit the shape (`Fit`: as many trees as holes in each line), with `fuel` at least the size of each tree, `readModule fuel sh (renderModule sh fills) = some fills`. `lake exe validate conformance/pairs.json 3000 10` requires ten modules
checked; the text outside the holes is checked as text only (a changed character in `Budget` makes every module differ). A module whose trees hold an order of text also has the line `Rank == <<…>>` (`Shape.rank`, `rankOf`: every string of the trees once, in code point order), and the generator builds machines with an order of an enum, with relations (one with both, a string only the relation writes), with decimals, and with transitions paired by the key of an array (`TrKind.arr`: a line of 13 holes, `trPattern`; `compPaired` writes the trees, the rule compiled with `before` and `after` standing for the elements at `i` and `j`). `conformance/generate.ts` also writes, with `kind: "interleave"`, the module `interleavingsToTla` writes for a few machines (a shop with effects and each of `ifUnchanged` and `writes`, a machine with an order of text, a transition paired by the key of an array). `ChiselTla/ModuleInterleave.lean` is its `IShape` (name, number of copies, budget, `Rank`, the text of `CommandOK`, how many of each set element, invariant and transition) with its lines as `Pattern`s, `CompileInterleave.lean` (`compInterleave`) writes it as `interleavingsToTla` does (`Step`, the initial states, the invariants, the states, the transitions, `CommandOK` through `compSchema`, then the commands of the copies), and `RoundTripModule.lean` proves `readInterleave_render` as it does `readModule_render`. `lake exe validate conformance/pairs.json 3000 10 5` requires five such modules checked. The induction module of `proveMachine`, and transitions paired by the keys of a record, are not in it.
What this does not prove: that `compRule` and `compExpr` mean what `TForm.eval` and `TExpr.eval` say (their text is the one `Compiler` writes, checked on the pairs,
but the equality of the meanings is not a theorem yet), and that the text a pair holds is the text of a rule the generator did not build.

```sh
npx tsx lean/conformance/generate.ts lean/conformance/vectors.json lean/conformance/pairs.json   # from the repository root
cd lean && mise exec -- lake build validate && mise exec -- lake exe validate conformance/pairs.json 3000 10 5
```

## Does the model compute what chisel computes?

The theorems are about the semantics in `ChiselTla/Core.lean`, which were written by hand from `src/rule.ts` and `src/model.ts`.
`conformance/generate.ts` builds about 6,000 rules with the term API a user writes them with (comparisons of every pair of
operands and operator, connectives, `all` and `any`, linear terms, lengths, absent fields, records with their keys in another order),
evaluates them against several states and commands with the real `holds`, and writes the answers; `lake exe conformance` evaluates
the same rules with `Rule.ts` and reports every vector on which the model and chisel differ. It also builds about 1,800 vectors of model expressions (`choose`, `bind`, `map` and the add, subtract and multiply of whole numbers, including products past the safe integers) and runs them with the real `interpret`: `Expr.ts` must give the value chisel computed, or none where `interpret` throws, and `TExpr.eval` of the translation must agree with tla-ts evaluating the translated text against that value (not compared where the answer is past TLC's 32 bits or the translator refuses the expression; `fold`, `call`, text and temporal expressions are not among them, and a run answering `-0` is left out). Writing these vectors showed that the translator wrote `x * -2`, a precedence conflict in TLA+, which it now writes `x * (-2)`. Changing the model (an absent side,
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

The conformance vectors are rules (`holds` and the formula printed for it) and expressions (`choose`, `bind`, `map` and the arithmetic of
whole numbers, run with `interpret` and compared with the model and, where the translator writes them, with tla-ts). `fold`, `call`, text and temporal
expressions are not among them, and are outside the Lean expression model altogether (`Expr` has no form for them); the translation validation
compares the translated `Step` with `evaluateCommand` for every reachable state, and the soundness of the arithmetic (`Expr.sound`) is about
the forms the model has.

```sh
cd lean
mise install     # Lean 4.36.0, pinned in mise.toml for Apple Silicon macOS (elsewhere use elan: lean-toolchain pins the same version)
mise exec -- lake build
```
