# @toiroakr/chisel

## 0.4.0

### Minor Changes

- b76f773: `@toiroakr/chisel/full` no longer exports the machine verification tools: `specifyMachine`, `isMachineSpecification`, `checkMachine`, `reach`, `simulateMachine`, `checkInterleavings`, `replayMachine`, `toTla`, `checkMachineTla`, `checkInterleavingsTla` and `proveMachine`, with their types (`MachineSpecification`, `MachineReport`, `MachineTrace`, `Reach`, `SimulationReport`, `InterleavingReport`, `InterleavingStep`, `InterleavingTrace`, `MachineSubject`, `MachineReplayReport`, `ReplayFault`, `ReplayStep`, `TlaModule`, `InductiveProof`). Import them from `@toiroakr/chisel/verification`, which now also exports `replayMachine` and its types. The full entry bundle shrinks from 739,834 to about 625,000 characters.

### Patch Changes

- 48f8cad: `specifyMachine(machine, { terminal: state => … })` names the states a machine may rest in, and `checkMachine` then reports as `broken`, with the shortest commands to it, a reachable state that is not terminal and in which no command changes the state. Without `terminal` nothing changes. `checkMachineTla`, `simulateMachine`, `model-check --engine tla` and `--simulate` refuse a machine that declares it.
- 6615acc: `checkMachineTla` and `checkInterleavingsTla` now translate a `fold` over an array field of the state or command as a `LET RECURSIVE` operator. The accumulator must be an integer or a boolean with no invariant of its own (a bounded accumulator stays undetermined), and `checkMachineTla` compares the translation with TypeScript by translation validation (`checkInterleavingsTla` does not, as for every other expression). `proveMachine` still reports a fold as undetermined, since TLAPS has no recursive operators.
- 01c3d13: The TLA+ translation writes `-0` as `0` where it is an operand of a comparison, and a text not in NFC in its NFC form where it is not inside an array, a record, a `map` body or a `hasKey`/`includes` constant, where it used to refuse them. `-0` as a state, inside an array or a record or as such a constant, and non-NFC text in those places, are still refused, since TypeScript tells them apart there.
- 1881c6a: The TLA+ translation writes `round` and `divide` into a decimal field of a scale, in every rounding mode, and `divide` of two whole numbers where the quotient is exact. A rounding is a floor division and a remainder of the sign-normalised numerator and denominator, which TLC computes as `roundedAt` does; a zero divisor, an inexact whole-number division and an intermediate past 32 bits stay `undetermined`. `quotient` on its own is still refused, with a message that says to write it as the operand of `round` or as `divide`.

## 0.3.10

### Patch Changes

- 076a704: `specifyMachine` takes `reaches: [reach(name, state => …)]`, states the machine must be able to reach, and `checkMachine` reports each as `reached` (with the shortest commands to it), `unreached` (only after an exhaustive search) or `undetermined` (for example a `maxStates` or `maxDepth` cut-off, or a violation that ended the search first). `chisel model-check` prints each goal, exits 1 unless every goal is reached, and selects goals by name with `--only` / `--except`. `checkMachineTla`, `--engine tla` and `--simulate` refuse a machine with goals.
- a9bc1c9: `replayMachine(machine, subject, { traces })` replays recorded runs (what `fromItf` reads from an ITF document: a Quint `--mbt` counterexample, a log) against the subject instead of the machine's own runs. The command of a step is named by `mbt::actionTaken` and `mbt::nondetPicks`. A trace the machine does not take, or after which the code reads another state, is `failed` (`failure.trace` is the trace, `failure.reason` names the step); a state or command the machine does not have is `undetermined`.
- 857db0c: `proveMachine` (and `chisel prove-machine`) now reads a state or command field that is an array of objects, instead of answering `undetermined` with `Inductive proof cannot quantify an array of object`. The elements are quantified over the set of their records (`Seq([n: Int, tag: {"a", "b"}])`; a sum is a union of such sets, a nested object or array is written the same way). An element object with a field that may be left out, or a field name that is not an identifier, still answers `undetermined`, now with a reason that says so.

## 0.3.9

### Patch Changes

- ec42846: `checkMachineTla`, `toTla` and `checkInterleavingsTla` now take a state whose fields are all optional, and `checkMachineTla` and `toTla` a command whose fields are all optional (`checkInterleavingsTla` still refuses an optional command field). The state with no field is written as the empty function `<<>>` instead of the set `{{}}`, which TLC could not compare with a record, so such a machine is checked and no longer answers `undetermined`. A comparison of such an object (or of a record) with an array still answers `undetermined`, since `<<>>` is also the empty array; a read of a field the state does not hold still answers `undetermined` with the explanation of an absent field.
- 5149f31: `checkMachine` takes `maxDepth` (and `chisel model-check --max-depth`): a violation within that many commands is `broken` with the shortest trace, a violation among the successors of the states at that depth is still `broken`, a search with new states left past it is `undetermined` ("No violation within N commands"), and a state space no deeper than the bound is `held`.
- f74b8fe: `toItf(trace, { vars?, source?, description? })` writes a `checkMachine` counterexample (or an interleaving one) as an Informal Systems Trace Format document (`#meta.format` is `ITF`, one more state than the trace has steps, integers as `{"#bigint": "…"}`), `fromItf` reads one back, and `chisel model-check --out-itf <file>` writes each counterexample of the chisel engine. A value ITF has no tag for (a decimal, a non-integer number, null, a temporal value) throws instead of being written as something close. Both are exported from `@toiroakr/chisel/verification`.
- b451903: Add `simulateMachine(specification, { runs, steps, seed })` and `chisel model-check <file> --simulate [--seed N] [--runs N] [--steps N]`: a seeded random simulation for machines too large to enumerate. It answers `broken` with a trace or `undetermined`, never `held`, and prints `Use seed=<n> to reproduce`.
- 3339fe2: `chisel model-check` takes `--only <name>` (repeatable) and `--except <name>` (repeatable, not together with `--only`) to check just some of a machine's invariants and transitions, or all but some, with either engine. A name no selected machine declares exits 2 and lists the known names, and a machine that holds none of the `--only` names is left out of the report.

## 0.3.8

### Patch Changes

- f0b5947: `proveMachine` takes a state with `c.record(...)` fields and proves a transition that pairs the entries of a record by their key (`each: "items"`). A record with no entry is written as the empty function, and `each` with `by` over a record is refused, because the entries of a record are paired by their key.

## 0.3.7

### Patch Changes

- cc48e7a: `checkInterleavingsTla` and `interleavingsToTla` now accept a state with fields that may be left out, instead of reporting `undetermined`. A write is read against the state the copy last saw: a field the effect changes is removed where it leaves the field out and added where it leaves it in, a field it does not change keeps the value the shared state holds now (so a field another copy added or removed in between is kept), and a declared `writes` may name a field whether or not the state holds it now, as `checkInterleavings` does. An optional field of the command is still refused, and a state schema whose fields are all optional stays `undetermined`, since TLC cannot compare the empty record with a record that has a field.

## 0.3.6

### Patch Changes

- 19b6b08: `checkInterleavingsTla` now follows the commands a command emits: each copy keeps a queue of the commands it still has to run, as `checkInterleavings` does, instead of reporting `undetermined`. A copy that runs past `maxCommands` leaves the result `undetermined`, and an emitted value that is not a command of the machine is `broken`.
- 4f1d6d1: The TLA+ translation now takes `<`, `<=`, `>` and `>=` on strings, enums and booleans: text is ordered by its place in a `Rank` table of the strings the module writes, sorted by code point as `compareText` orders them (NFC text, not the UTF-16 order of a native `<`), and a boolean has no order (`<` and `>` never hold, `<=` and `>=` hold when the two are equal). Values of two kinds are still refused, and `prove-machine` still orders integers only.

## 0.3.5

### Patch Changes

- 824c057: `proveEquivalent` and `proveProperty` translate decimals and rationals into Lean as exact fractions (`Rat`), with `quotient`, `arithmetic("divide", …)`, sums and products of them, comparisons of a decimal with whole numbers and written decimals (a rational is compared with a rational), and the places of a decimal of a scale as a hypothesis the proof cuts at each written constant. The counterexample search also tries the constants the models write.
- a7b777e: The TLA+ module of a machine with effects now checks the whole plan of every command it takes, as TypeScript reads it: every state an effect leaves, every state it leaves on failure and every command it emits must be in the domain. Before, only the outcome TLC chose was checked, so a state the first of two effects leaves (when the second declares its own failure state) could be outside the domain without TLC noticing, while TypeScript refuses the plan. `checkMachineTla` reports it as broken.
- 6d24be8: The TLA+ translation writes decimals in updates: a decimal constant, a decimal field, and the sum, difference, product or choice of such are counted in units of the scale of the field that stores them, and a result with more places than its field is kept only where its trailing digits are zero. Lean proves the sum, the difference, the product and the storing of a result agree with the exact decimal arithmetic. Where the trailing digits are not zero, TLC meets an evaluation error and the check is `undetermined`, while `checkMachine` reports `broken`.

## 0.3.4

### Patch Changes

- efabe34: `proveEquivalent` and `proveProperty` now translate fields of every kind with a Lean type of its own (booleans, enums, strings, nested objects, optionals, sums, arrays, any depth of place), `length`, `all`/`any`, string relations, `concat` and `construct`, hold integers to the safe range, and report what a proof covers in `scope`.
- ef99f89: Write a negative literal operand of a product in parentheses in the TLA+ translation: `x * -2` is a precedence conflict that tla-ts and TLC refuse, so a model multiplying by a negative constant was reported `undetermined`.
- afb2cd6: The TLA+ translation writes null as a TLC model value (`CONSTANT Null`), so a sequence or a record can be compared with null as in TypeScript. The Lean model and its agreement theorems cover it. `prove-machine` has no model value and still refuses that comparison.
- 5335897: The TLA+ translation takes decimals in comparisons: a `decimal(scale)` state or command field is written as the integer count of units of its last digit, and a comparison is written in units of the finest scale on its two sides. Lean proves that this comparison agrees with the exact decimal comparison (`dec_cmp_agree`), and translation validation checks the encoding of each state.

## 0.3.3

### Patch Changes

- c5ccd78: `chisel equivalent <file> --left <export> --right <export>` compares two exported implementations case by case with `proveEquivalent` and exits 1 unless every case is proved by Lean (`--lean`, `--timeout`, `--lean-timeout`, `--candidates`, `--json`), and refuses two implementations of different behaviors; Lean stays an optional external tool. `proveEquivalent` also takes models that answer an object or an array such as `{ result, effects: [] }`, proving it part by part and refusing answers of different shapes.
- a95fab6: Add `proveProperty` to `@toiroakr/chisel/verification`: a relation between two models (algebraic laws, with an optional condition), an invariant of a `fold` by induction on the list and a bound on every element of a `map` are checked by an optional external Lean 4 without a proof written by the user. The answer is `proved`, `refuted` with an input chisel ran, or `undetermined` (for example when no Lean executable is available).
- 6628c90: `proveMachine` (and `chisel prove-machine`) now takes a state whose object has a field that may be left out, as `checkMachineTla` does: each state with the field and without it is a record of its own, and a transition may carry the field or leave it out.

## 0.3.2

### Patch Changes

- b8b3d1b: `proveEquivalent(left, right, schema, options)` in `@toiroakr/chisel/verification` writes the question "do these two model expressions answer alike for every input the schema takes" as a Lean 4 theorem (the schema's invariants become hypotheses) and asks a `lean` the caller has. It answers `proved` only when Lean accepts it and `#print axioms` shows no `sorryAx`, `refuted` only with an input chisel itself ran both models on, and `undetermined` otherwise, with the reason: no `lean` executable, a statement Lean did not prove, or a construct the translation does not cover. Lean is found through `options.lean` or `CHISEL_LEAN` and is never a dependency of the package.

## 0.3.1

### Patch Changes

- d76d0c8: The TLA+ translation takes a machine whose state or command has a field that may be left out, as long as every object holding it has a field that is always there: each state or command with the field and without it is a record of its own, and a transition that leaves the field out or carries the whole state is checked against all of them. Where the field is read while it is absent, or an object has only fields that may be left out (so that its value without them is the empty object, which TLA+ writes as `{{}}` and cannot compare with a record), `checkMachineTla` says so and what to change, instead of refusing the machine up front.
- d76d0c8: The TLA+ translation takes `arithmetic` of `add`, `subtract` and `multiply` where both sides are whole numbers of the kind `number` holds (an integer field read from the state or the command, an integer constant, the length of an array, a linear term of integer fields, or arithmetic and a choice of such), written as `+`, `-` and `*`. An integer read through a `bind` local is taken under the schema it was bound under, and so is a numeric literal field. A number with a bigint, a decimal or a rational is still refused, as is every other operator, with a message that says what is translated. TLC reads 32 bits, inside the 53 bits a number holds exactly, so TLA+ answers only what TypeScript answers; an answer past 32 bits stays `undetermined`. The translation also refuses text not in NFC (TypeScript compares text as NFC, TLC as written) and negative zero (TLA+ has one zero, `deepEqual` two) wherever it writes a value.

## 0.3.0

### Minor Changes

- 1845696: Make the package root a small runtime written with functions (`c.string()`, `c.pipe(c.string(), c.minLength(1))`, `c.lte(a, b)`, `c.choose(rule, yes, no)`), so a bundle of `@toiroakr/chisel` holds only the functions it calls. A bundle that runs one decision with `performSync`, validating its input and answer and holding an `ensures` clause, is 12,764 bytes unminified (7,018 minified, 3,048 gzipped), against 54,737 (29,227, 10,031) written with the methods.
  
  Breaking: the package root is no longer the method-based runtime. It has `string`, `rawString`, `jsDate`, `boolean`, `number`, `int`, `literal`, `enum`, `optional`, `object`, `variants`, `array`, `record`, `pipe`, `check`, `min`, `max`, `minLength`, `maxLength`, `lt`, `lte`, `gt`, `gte`, `eq`, `ne`, `and`, `or`, `not`, `all`, `any`, `length`, `model`, `choose`, `bind`, `map`, `fold`, `arithmetic`, `concat`, `behavior`, `protocol`, `given`, `registerKind`, `implement`, `perform`, `performSync` and `todo`. `v.$gt(x)` becomes `c.gt(v, x)`, `c.string().min(1)` becomes `c.pipe(c.string(), c.minLength(1))` and `x.optional()` becomes `c.optional(x)`, `list.$all(f)` becomes `c.all(list, f)`. What the new root lacks (decimals, rationals, Temporal, dependencies and `call`, `round`/`divide`, `plus`/`minus`/`between`, `decode`/`encode`, machines) is in the method-based runtime of earlier versions, now `@toiroakr/chisel/runtime`. A declaration made with the root is read by `check`, `verify` and `generate` from `@toiroakr/chisel/full`.
  
  Breaking: the method-based runtime (`@toiroakr/chisel/runtime`) tree-shakes too: it no longer loads decimal.js, runs the declaration checks or builds a model's analysis form until asked. `decimal()`, `round`, `divide` and decoding a `decimal` field throw `Decimals need decimal.js, which the runtime entry leaves out: import from "@toiroakr/chisel/full" or "@toiroakr/chisel/decimal"` unless `/full`, `/verification`, the `chisel` CLI or the new `/decimal` entry (a side-effect import that only loads decimal.js) has been loaded; `implement`, `behavior` and `refine` do not throw for a guard comparing a decimal with a value off its grid, a read of a field that may be left out, a `match` that misses a case, a dependency used without being declared, an `ensures` clause or a `refine` rule breaking those laws, a construction missing from `constructs`, a callback in a model or an `ensures` clause named twice, and `placeholder()` of a schema with invariants returns the value of its kind, unless `/full`, `/verification`, the CLI or the new `/checks` entry (a side-effect import) has been loaded. To keep the errors where either runtime is used, import `@toiroakr/chisel/checks` once, for example in a test setup file.
  
  Migration table of the entry points: `@toiroakr/chisel` (function-based runtime, new), `@toiroakr/chisel/runtime` (the old root, with the methods, machines, decimals, Temporal, dependencies and `decode`/`encode`), `@toiroakr/chisel/full` (analyses: `check`, `generate`, `verify`, `test`; also takes declarations made with the root), `@toiroakr/chisel/verification` (machine invariants and `checkMachine`), `@toiroakr/chisel/decimal` (loads decimal.js), `@toiroakr/chisel/checks` (runs the declaration checks) and `@toiroakr/chisel/isolated`. Condition methods become functions (`v.$gt(x)` to `c.gt(v, x)`), schema modifiers become `pipe` (`c.string().min(1)` to `c.pipe(c.string(), c.minLength(1))`), and code that imported the old root moves to `/runtime`.
  
  Breaking: the root no longer recognises `Decimal`, Temporal and `Rational` values by their method names. `c.lt`, `c.gt`, `c.eq` and the like order numbers, bigints, strings, `Date`s and compare plain objects and arrays, and throw `Cannot order Decimal against Decimal: register their type with registerKind, …` for any other class instance. A type is registered with `c.registerKind({ name, is, order, same })` (the first registration whose `is` accepts either side is used; a second one under the same `name` replaces the first). `@toiroakr/chisel/decimal` registers `Decimal`, the new `@toiroakr/chisel/temporal` registers the Temporal types (it needs no `Temporal` global to load), and `@toiroakr/chisel/full` registers both and `Rational`. A value of another library that happens to have `comparedTo`, `equals` or a static `compare` is not mistaken for one of these.
- 0a0ee64: Run a machine in production with `driveMachine`, measure and prove the independent parts of a model apart, and report what to change in a model whose ways are past the limit.
  
  - `driveMachine(machine, state, command, { perform })` follows the transition the checks explored and hands each effect to `perform`; a throw or rejection fails the effect exactly as `runMachine`'s `fails` does.
  - The fields of a model's answer that read nothing another field computes are listed, counted, traced and proved part by part, so their ways add up instead of multiplying, and a way whose steps pin one value to two constants is no longer listed.
  - `==`/`!=` between two finite values or two unconstrained strings, a field of a sum's case, and a quantified condition written negated are settled instead of left `undecided`.
  - `toBeChangedFirst` (and `chisel check`'s `計測の前に:`) says how to split a decision whose ways are past `feasibility.ways`; `walks` and `stops` report folds whose rewrites no row tells apart and operations a run may stop at.
  - Relations (`$startsWith`, `$endsWith`, `$contains`, `$hasKey`, `$includes`), `decimal()` of any scale with `round`/`divide`, `step()` for walks, and suggested rows from a called behavior's recorded rows.
  - The TLA+ translation reads `null`, empty objects, any field name, an array's `$length()`, and a `matchValue` or `map` over a nested state or command field.
  
  Breaking: `walks` and `stops` can make a specification that was `satisfied` before `not_satisfied` or `undetermined`, so `chisel check --strict` may now fail on it.
- 1845696: Breaking (migration note): `==` and `!=` on objects, arrays and null now compare what they hold in TypeScript (`checkMachine`, `evaluateCommand`, `holds`), where two equal objects or arrays were never equal (`$eq` was false and `$ne` true). A machine with an invariant, guard or transition condition that compares two objects, two arrays or a value with null can therefore give a different result, so run `checkMachine` again on every machine that does, and read again a result that was `broken` or `held` only because two equal objects counted as different. `checkMachineTla` also reports a new status, `mismatch`, and refuses more of what TLA+ cannot take (listed below), so a machine it checked before may now be `undetermined` or `mismatch`.
  
  Check the TLA+ translation of a machine against the TypeScript it came from, and make the two agree where they did not.
  
  `checkMachineTla` (`chisel model-check --engine tla`) now compares the translated `Step` with `evaluateCommand` for every reachable state and every command (and the `StateDomain` and `CommandDomain` with the ones TypeScript enumerates), through a renderer of its own, before it checks the machine. A translation that disagrees is reported as `mismatch`, with the state, the command, what TypeScript gives and what the translation gives, instead of a verdict taken from it. The report carries `validation` (`{ status: "validated" | "sampled", pairs, of }`); `validationLimit` (`--validation-limit`, 20000 pairs by default) bounds the pairs, and a spread over more is sampled.
  
  `==` and `!=` on objects, arrays and null now compare what they hold in TypeScript (`checkMachine`, `evaluateCommand`, `holds`), as they did in TLA+: `invariant("eq", s => s.a.$eq(s.b))` over two equal objects was broken in the first and held in the second. A state or command that holds a field `kind: "effect"` is no longer taken for one of the machine's own effect records, which made `TypeOK` false and the translation raise a false alarm.
  
  What TLA+ cannot take is refused before the check, with what to change: an integer of 2^31 or more, a string with a control character TLA+ has no escape for, a sequence or a record compared with null, an ordering of an enum, a boolean or a string, and a field of a command that may be left out (as for the state).

### Patch Changes

- 1845696: Declare the order and the conditions of a behavior's calls, and read a union's fields without a cast.
  
  `c.behavior(name, { effects, protocol: c.protocol(rule => [rule.before("recheckExpiry", "deleteWorkspace"), rule.only("deleteWorkspace", read => c.lte(read.recheckedExpiry, read.now)), rule.atMostOnce("deleteWorkspace")]) })` says which declared call must come before another, which may be made only when the input says so, and which at most once. `performSync`, `perform` and the answered rows of `check` refuse effects that break it, `verify` proves it over every way through a model (a behavior with a protocol is `verified` only when every way is proved, and `refuted` with an input when a run breaks it), and `checkProtocol(behavior, (api, input) => …, { inputs, answers })` from `@toiroakr/chisel/full` runs code that makes its own calls through an `api` that records them, refusing a call the behavior does not declare, and reports `{ status, checked, exhaustive, failures }`.
  
  The terms an `ensures` clause is handed now expose the fields of every case of a sum, typed by the cases that declare them, so no cast is needed to read a field one case declares. `c.given(name, inputCases, rule)`, which `ensures` takes beside `clause.when` and `clause.always`, writes a clause of some input cases, with the input typed as those cases; `clause.when` no longer types the case terms as `never`. `c.protocol` and `c.given` are functions of their own, so a bundle that writes neither is as large as before them (12,764 bytes unminified, 7,018 minified, 3,048 gzipped for the decision in `test/fixtures/lean/a.ts`).
  
  `verify` now proves comparisons of two `jsDate` values together (`lte(a, b)` against `gte(b, a)`, `not(gt(a, b))`, `gt(a, b)` and the other equal forms), where it answered `undetermined`, and the inputs it samples for a `jsDate` now include the date's neighbours a millisecond and a day either side and the dates the rules write, so a model that compares them wrongly is `refuted` instead of left `undetermined`.
- 1845696: Add `jsDate()`, a schema carrying a JavaScript `Date` that works without `Temporal` on every supported Node.js, and `rawString()`, a string schema that is neither normalized to NFC nor refused for an unpaired surrogate.
  
  - `jsDate()` is ordered like the other time types: `min`/`max`/`gt`/`lt` and rules draw borders a millisecond apart, a guard comparing two of them is read on their difference in milliseconds, and `generate` writes `new Date("…")`. JSON carries exactly what `toISOString()` writes and `decode` refuses any other string, which `new Date` would read in the time zone of the machine. A Date written in a rule or a model is copied and described as `toISOString()` writes it.
  - `rawString()` returns the string it was given, so a recorded answer holding `"e\u0301"` is not read as `"\u00e9"`. A rule, guard, `ensures` clause, model condition or `concat` that reads one is refused where it is written, since rules and models compare text as NFC; pass it through instead. A text constant of a model is no longer normalized to NFC or refused for an unpaired surrogate.
  - A `string()` answer may be composed into a `rawString` input.
  - A `Date` handed across a dependency boundary is copied instead of refused as an unsupported host object, and a `Date` may be a model constant.
