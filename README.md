# Chisel

Chisel is an experimental TypeScript toolkit for defining executable state transitions and checking the same definitions against invariants. A machine runs in production through `@toiroakr/chisel/runtime`; its verification properties live separately in `@toiroakr/chisel/verification`, so they are not part of the runtime import graph. See [one reducer for runtime and exhaustive checking](#one-reducer-for-runtime-and-exhaustive-checking) for a complete example.

The machine workflow is:

```text
define state and commands
→ implement one transition expression
→ run it with runMachine
→ declare invariants in a separate specification
→ check reachable states or generate TLA+ proof obligations
```

Install with `npm install @toiroakr/chisel` (Node.js 22.22, 24.15, 26 or newer, or Bun).

**For coding agents.** The package ships an agent skill, [`skills/chisel/SKILL.md`](skills/chisel/SKILL.md) (`node_modules/@toiroakr/chisel/skills/chisel/SKILL.md`): which function declares an invariant, what `held`, `broken` and `undetermined` mean, how to replay a machine. Copy or link it into the agent's skills folder. There is no MCP server: the same three lookups as a skill are one file of about 60 lines with no code, while as MCP tools they need a server entry, a stdio protocol and a search over the README, and would add a dependency to the package for what a file read does. See [`docs/agent-entry.md`](https://github.com/toiroakr/chisel/blob/main/docs/agent-entry.md).

**Entry points.** The package root `@toiroakr/chisel` is a small runtime written with functions (`c.string()`, `c.lte(a, b)`, `c.model(...)`), kept small so a bundle holds only the functions it calls. Everything else is a sub-path:

| Import | What it is | When to use it |
| --- | --- | --- |
| `@toiroakr/chisel` | the function-based runtime: schemas, rules, `model`, `behavior`, `implement`, `perform`, `performSync` | production code that decides and validates |
| `@toiroakr/chisel/full` | the method-based library with `check`, `generate`, `verify`, `test`, decimals, Temporal, dependencies and codecs | specifications and tests; it also takes declarations made with the root |
| `@toiroakr/chisel/runtime` | the method-based runtime of 0.2.x: machines, decimals, Temporal, dependencies, `decode`/`encode` | production code that needs what the root lacks |
| `@toiroakr/chisel/verification` | machine verification: `specifyMachine`, `checkMachine`, `reach`, `simulateMachine`, `checkInterleavings`, `replayMachine`, `followRuns`, `checkRecovery`, `checkConcurrency`, the TLA+ translation (`toTla`, `checkMachineTla`, `checkInterleavingsTla`, `proveMachine`), ITF (`toItf`, `fromItf`) and the Lean proofs (`proveEquivalent`, `proveProperty`) | verification modules, outside the production graph; `/full` no longer re-exports them |
| `@toiroakr/chisel/plain` | `machine` and `specify` taking ordinary functions of the values (`===`, `&&`, `?:`) instead of terms | verification modules whose machine is run and never read; see [a machine written with ordinary functions](#a-machine-written-with-ordinary-functions) |
| `@toiroakr/chisel/source`, `@toiroakr/chisel/lift` | the Vite and Vitest plugin that gives functions their source, and `terms` and `mutants`, which read it; they need Vite 8 | proving, translating or mutating a machine written with `/plain` |
| `@toiroakr/chisel/decimal` | side-effect import that loads decimal.js and lets the root compare `Decimal` values | production code holding decimals |
| `@toiroakr/chisel/temporal` | side-effect import that lets the root compare Temporal values (`Instant`, `PlainDate`, `PlainTime`, `PlainDateTime`, `PlainYearMonth`, `ZonedDateTime`, `Duration`); it needs no `Temporal` global until a value exists | production code holding Temporal values |
| `@toiroakr/chisel/checks` | side-effect import that runs the declaration checks | a test setup file, so a bad declaration still throws where it is written |
| `@toiroakr/chisel/isolated` | `runIsolated`, which needs Node | hosts running the CLI's worker boundary |

**Migration to this version (breaking):** the root used to be the method-based runtime. Move code that used it to `@toiroakr/chisel/runtime` unchanged, or rewrite it with functions: `v.$gt(x)` becomes `c.gt(v, x)`, `c.string().min(1)` becomes `c.pipe(c.string(), c.minLength(1))`, `x.optional()` becomes `c.optional(x)` and `list.$all(f)` becomes `c.all(list, f)`. Imports of `check`, `generate`, `spec` and the other analyses stay at `@toiroakr/chisel/full`; machine verification stays at `@toiroakr/chisel/verification`. The names `specifyMachine`, `isMachineSpecification`, `checkMachine`, `reach`, `simulateMachine`, `checkInterleavings`, `replayMachine`, `toTla`, `checkMachineTla`, `checkInterleavingsTla` and `proveMachine`, with their types, left `@toiroakr/chisel/full`: import them from `@toiroakr/chisel/verification` (`import { checkMachine } from "@toiroakr/chisel/verification"`; `c.checkMachine(...)` on a `/full` namespace becomes a call on the `/verification` one). `machine`, `runMachine`, `driveMachine`, `world`, `explore` and `verify` stay at `/full`. decimal.js and the declaration checks are no longer loaded by the root or `/runtime` until `/decimal`, `/checks`, `/full`, `/verification` or the CLI is loaded.

**What the root compares.** Numbers, bigints, strings (as NFC, in code point order), `Date`s, and plain objects and arrays (by structure for `eq`/`ne`). It does not guess about any other class instance: `c.lt(decimal, other)` on a `Decimal` or a Temporal value throws `Cannot order Decimal against Decimal: register their type with registerKind, or import @toiroakr/chisel/decimal or @toiroakr/chisel/temporal` until the type is registered. `import "@toiroakr/chisel/decimal"` registers `Decimal`, `import "@toiroakr/chisel/temporal"` registers the Temporal types, and `/full` registers both and `Rational`. Another type is registered with `c.registerKind({ name, is, order, same })`: `is(value)` says whether a value is of the type (a precise test, not "has a `comparedTo` method"), `order(a, b)` answers a negative number, zero or a positive number, and `same(a, b)` answers whether they are equal. The first registration whose `is` accepts either side is used, and a second registration under one `name` replaces the first, so loading a module twice is harmless.

The earlier behavior-and-example workflow remains available from `/full` and is documented below.

## 1. Declare data and behavior

The behavior and specification examples below use `import * as c from "@toiroakr/chisel/full"`, the method-based library (`c.string().min(1)`, `input.next.$gt(input.current)`). The package root `@toiroakr/chisel` is a small runtime written with functions, so a bundle holds only the functions it calls:

```ts
import * as c from "@toiroakr/chisel";

const expiry = c.behavior("expiry", {
  input: c.variants("state", { recorded: c.object({ expiresAt: c.jsDate(), now: c.jsDate(), name: c.pipe(c.string(), c.minLength(1)) }) }),
  result: c.variants("verdict", { candidate: c.object({ name: c.string() }), keep: c.object({}) }),
  effects: c.variants("kind", {}),
  ensures: clause => [clause.when("candidate only when expired", ["candidate"], input => c.lte(input.expiresAt, input.now))],
});

const expiryImplementation = c.implement(expiry, { cases: { recorded: c.model("recorded", input => ({
  result: c.choose(c.lte(input.expiresAt, input.now), { verdict: "candidate" as const, name: input.name }, { verdict: "keep" as const }),
  effects: [],
})) } });

c.performSync(expiryImplementation, { state: "recorded", expiresAt: new Date(1), now: new Date(2), name: "a" });
```

The root has the schemas `string`, `rawString`, `jsDate`, `boolean`, `number`, `int`, `literal`, `enum`, `optional`, `object`, `variants`, `array`, `record` and `pipe` (with `check`, `min`, `max`, `minLength`, `maxLength`), the rules `lt`, `lte`, `gt`, `gte`, `eq`, `ne`, `and`, `or`, `not`, `all`, `any` and `length`, the model nodes `model`, `choose`, `bind`, `map`, `fold`, `arithmetic` (numbers and bigints) and `concat`, `behavior`, `protocol`, `given`, `implement`, `performSync`, `perform` and `todo`. A declaration made with it carries what `check`, `verify` and `generate` read, so `@toiroakr/chisel/full` takes it as it takes one written with the methods; the same declaration is run in production and proved in a test. A bundle that runs one decision, with the validation of its input and answer and an `ensures` clause, is about 12.7 KB unminified, 7.0 KB minified and 3.0 KB gzipped, and one that also writes a `protocol` and a `c.given` clause about 16.3 KB, 9.2 KB and 3.8 KB, since a bundle holds only what a declaration calls (`test/lean-size.test.ts` holds both). Decimals, rationals, Temporal values, dependencies and `call`, arithmetic on them, `decode`/`encode` and the state-machine runtime are not in it yet: they stay in the method-based runtime of earlier versions, `@toiroakr/chisel/runtime` (see [one reducer for runtime and exhaustive checking](#one-reducer-for-runtime-and-exhaustive-checking)), which does not load decimal.js (`import "@toiroakr/chisel/decimal"` loads it) or run the declaration checks (`import "@toiroakr/chisel/checks"` runs them, and a test suite imports it once so a bad declaration still throws where it is written: a guard comparing a decimal with a value off its grid, a read of a field that may be left out, a `match` that misses a case, an `ensures` clause or a `refine` rule breaking the same laws, a callback in a model, an `ensures` clause named twice). `placeholder()` of a schema with invariants stays at the value of its kind until `/checks` is imported.

`c.performSync(implementation, input, deps)` answers what `perform` answers, for a caller that cannot await: it parses and validates the same way and throws `SpecificationError` where a dependency or a decision answers a promise.

A behavior that makes no calls leaves `effects` out. `c.behavior("classify", { input, result: c.enum(["own", "unmanaged"]) })` is then a decision that only answers: `c.performSync(classification, input)` and `c.perform(...)` answer the result itself (`"own"`), not `{ result: "own", effects: [] }`, a model may answer `{ result }` with no `effects`, an example row writes `expect: "own"` (or `c.caseOf(...)`, or `c.todo(...)`), a conformance subject given to `c.test` and `c.evaluate` answers the result (a subject answering `{ result, effects: [] }` is read as a result that is that object), and an action's `run` still answers `{ result, effects: [] }`; a composition of such behaviors answers `{ result, effects }`, since it is a behavior of its own with no flag. A behavior that writes `effects`, even `c.variants("kind", {})`, answers `{ result, effects }` as before, and `c.performExecution` and `c.performExecutionSync` answer that pair for either.

A behavior whose input is one object writes it as that object, with no `c.variants` around it, and is implemented by a function of the input in place of cases: `c.behavior("classify", { input: c.object({ labelled: c.boolean() }), result: c.enum(["own", "unmanaged"]) })` is implemented by `c.implement(classify, { model: input => c.cond([[input.labelled.$eq(true), "own"]], "unmanaged") })`, which answers the result itself where the behavior declares no effects (and `{ result, effects }`, as a model does, where it does), and `model: c.todo("…")` leaves it to be decided. Its values are the plain object, `{ labelled: true }`, with no discriminant, in `c.performSync`, in an example row's `given`, in the rows `generate` writes and in JSON; the tools read it as a sum of one case named `input` (`@input.labelled`, `input variants: input`), and `disregards` names that case (`disregards: { input: order => [order.note] }`). A behavior that takes a sum of cases is implemented by `cases`, as before, and throws on a `model`; a single input does not type-check with `cases`.

The first version describes the domain vocabulary and the behavior boundary, not its implementation. `variants(discriminant, { case: object(...) })` declares a discriminated union: a value is exactly one of the named cases, told apart by the discriminant field (Souther calls this a sum type). An `object` holds exactly the fields it declares: a value carrying another key is refused, not trimmed, so a model answering with a stray field fails `check` instead of passing it.

```ts
import * as c from "@toiroakr/chisel/full";

const Order = c.variants("state", {
  unpaid: c.object({ orderId: c.string() }),
  paid: c.object({
    orderId: c.string(),
    paymentId: c.string(),
  }),
});

const CancelResult = c.variants("type", {
  accepted: c.object({ orderId: c.string() }),
  rejected: c.object({ reason: c.string() }),
});

const CancelEffect = c.variants("type", {
  refund: c.object({ paymentId: c.string() }),
  restock: c.object({ orderId: c.string() }),
});

export const cancelOrder = c.behavior("cancel-order", {
  input: Order,
  result: CancelResult,
  effects: CancelEffect,
});
```

### Pure decisions and decision tables

With `@toiroakr/chisel/full` or `@toiroakr/chisel/runtime`, declare and implement a pure decision in one call.

```ts
import * as c from "@toiroakr/chisel/full";

const classify = c.decision("classify", {
  input: c.object({ managed: c.boolean(), owner: c.enum(["workspace", "application"]) }),
  result: c.enum(["own", "unmanaged", "conflict"]),
  model: input => c.table(input, [
    [{ managed: false }, "unmanaged"],
    [{ owner: "workspace" }, "own"],
    [c.otherwise, "conflict"],
  ]),
});

c.decide(classify, { managed: true, owner: "workspace" }); // "own"
c.verify(classify).tables; // /full only
```

The first matching row wins. Conditions can only read required input fields. Leave fields out to accept any value for those fields. A final `otherwise` is required. A table lowers to ordinary choices. For a table giving the entire result of a dependency-free case, `verify` reports an input reaching each row, including the fallback. A missing witness means `unreachable` only after exhaustive enumeration. Otherwise the row is `undetermined`.

`decision` takes a plain object or an enum as its input schema. Pass enum values directly to `decide`, `perform` and `performSync`. The underlying behavior used for examples and analysis represents a scalar as `{ value }`. Use `implementation.behavior` to write examples. For a sum input, keep `behavior` and `implement`; a constant case can be written as `failed: c.always({ verdict: "keep" })`.

`decide` accepts only effectless implementations. It throws `InvalidInputError` (a `SpecificationError` subclass) with validation issues for rejected inputs. Its message can include the rejected primitive value. Result and contract errors remain separate.

## 2. Generate unanswered examples

```sh
chisel generate ./cancel-order.spec.ts
```

Chisel emits TypeScript rows for every uncovered input variant, then for every class and border point no row stands in yet (see [Analysis](#analysis)). The rows are written the way hand-written examples are (bare keys where the key is an identifier, trailing commas), so they paste as they are. For a behavior no `spec` wraps yet, the output also carries the `import` line, an implementation whose every case and control is `c.todo(...)`, and a `spec` block to paste after the behavior (a specification with no implementation gets the implementation scaffold too); for one that has a specification, only the rows are printed, ready to go into its `examples(...)` table.

```ts
export const cancelOrderExamples = c.examples(cancelOrder, {
  "cancel-order: unpaid": {
    given: {
      state: "unpaid",
      orderId: "<orderId>",
    },
    expect: c.todo(
      "Expected result for unpaid must be decided by a human",
    ),
  },
  "cancel-order: paid": {
    given: {
      state: "paid",
      orderId: "<orderId>",
      paymentId: "<paymentId>",
    },
    expect: c.todo(
      "Expected result for paid must be decided by a human",
    ),
  },
});
```

## 3. Fill expectations

A human replaces `todo()` with the expected result and effect trace. `todo(reason)` is the one marker for anything not decided yet: an answer here, and also a case of `implement` or an effect's control policy that is still open. `examples(behavior, { name: row })` is a table keyed by the row's name, which the report uses to point at a row; two rows with one name do not compile. Each row's `given` and `expect` are typed by the behavior, so a row that no longer fits the model fails to compile.

```ts
export const cancelOrderExamples = c.examples(cancelOrder, {
  "cancel a paid order": {
    given: {
      state: "paid",
      orderId: "o-1",
      paymentId: "p-1",
    },
    expect: {
      result: {
        type: "accepted",
        orderId: "o-1",
      },
      effects: [
        { type: "refund", paymentId: "p-1" },
        { type: "restock", orderId: "o-1" },
      ],
    },
  },
});
```

Where only the case of the answer is known, as an SOP's *then* says `status == Shipped` and nothing about the shipment it answers, the row writes the case with `c.caseOf(tag)` in place of the result, as Souther's bare case name `-> Shipped` does:

```ts
"ship a picked order": {
  given: { state: "picked", orderId: "o-1" },
  expect: {
    result: c.caseOf("shipped"),
    effects: [{ type: "notifyCustomer", orderId: "o-1" }],
  },
},
```

The answer is then compared by its case alone, and the effects still in full. The row specifies the `shipped` result case and verifies it when the model answers that case. An `ensures` clause, which reads the answer's value, is not held against such a row, since nothing wrote the value it would read; `c.test` compares production code's answer by the case too, and a fake row standing in for a behavior whose recorded row writes only the case agrees with it when it answers that case. A case the result does not have does not compile, and is refused as `Expected result is invalid`.

To build a row outside the table (a helper, or a row shared by several specifications), `example(behavior, { given, expect })` types it by the behavior, and it is put in a table under a name: `examples(cancelOrder, { "paid": paidRow })`. Rows are kept in the order written, except that names which are plain integers (`"1"`, `"100"`) come first, as JavaScript orders such keys.

Changing the data or behavior model makes stale examples fail to compile. Running `generate` again emits rows for newly introduced variants, classes and border points, each composed from an answered row with only the position in question moved.

## 4. Implement the model

Once expectations are known, `implement()` supplies one inspectable `model(name, input => expression)` per input case. The builder runs once at declaration; execution interprets its expression tree. Use `choose(condition, yes, no)` for branching and `construct(schema, value)` for intermediate constructions. The name is how reports refer to the model.

```ts
const implementation = c.implement(cancelOrder, {
  cases: {
    unpaid: c.model("cancel-unpaid", order => ({
        result: { type: "accepted", orderId: order.orderId },
        effects: [{ type: "restock", orderId: order.orderId }],
    })),
    paid: c.model("cancel-paid", order => ({
        result: { type: "accepted", orderId: order.orderId },
        effects: [
          { type: "refund", paymentId: order.paymentId },
          { type: "restock", orderId: order.orderId },
        ],
    })),
  },
  controls: {
    refund: {
      execution: "queue",
      idempotency: "required",
      compensation: "manual",
    },
    restock: {
      execution: "outbox",
      idempotency: "required",
      compensation: "automatic",
    },
  },
});

export const cancellation = c.spec("order cancellation", {
  examples: cancelOrderExamples,
  implementation,
});
```

`choose`, `cond` and `bind` are typed by what they are written for, where that is known: as a model's result (or the answer a `model:` function returns), as a field of an object or as a machine's update, a branch may be an object or a list holding places of the input, and a value written into an enum field is that value with no `as const`: `result: c.choose(input.total.$gt(input.limit), { shown: input.limit, truncated: true }, { shown: input.total, truncated: false })`. A branch of another type is refused as before. Where nothing expects a type, as when the choice is first kept in a `const`, the type comes from the branches, and a branch that is an object holding a place needs the type named: `c.choose<Shown>(…)`, or `const shown: c.Template<Shown> = c.choose(…)`.

## Guarantees and migration

`model()` replaces callback bodies when a specification must pass strict checking. Existing `action()` and `Callback.run` remain executable for progressive migration, but their bodies are not certified. See [the complete example](examples/verified.spec.ts), which passes `check --strict`.

- `verify(implementation)` checks intermediate constructions, results, effects, and postconditions. It exhausts finite domains, or proves supported constraints from input invariants and path conditions. Exact interval arithmetic also proves bounded numeric expressions without enumerating every input. It returns `verified`, `refuted` with a counterexample, or `undetermined`; sampled successes never count as proof. **A function.** A decision written as a function of values, `c.implement(b, { model: { kind: "callback", id: "rotation", run: facts => ({ result: decide(facts), effects: [] }) } })`, has no expression to prove over, so `verify` runs it on every input of its case when they can all be listed (the schema is finite, as for a model) and holds each answer to the result's schema, the clauses and the protocol as `perform` does: `verified` where every input was run, `refuted` with the input it broke a clause or threw on, `undetermined` where the inputs cannot all be listed (a string, a number without bounds, in any case of the input: the inputs of every case are listed together, as for a model), where it answers a promise, or where the behavior declares a dependency it must call. The function is really run, once per input and possibly thousands of times, so it must be free of side effects. **Mutants of a model.** `verify(implementation, { mutants: { "takes 4 off": { discount: 4 } } })` also tries changes written by hand, the way `checkMachine` does for a machine: name a place of the model with `mutationSite(name, template, context?)` (it returns `template` unchanged, and `model` keeps the name on its copy), and each mutant says what replaces the places it names (a replacement that is a function, and no term, is handed the `context` written beside the site). The model with the places replaced is verified over the same inputs, and the report's `mutants` lists each as `killed` (some input breaks the answer's schema, a clause or the protocol, and `counterexample` is that input), `survived` (every input keeps them, so the clauses are too weak to tell the change from the model) or `undetermined` (not every input could be tried). `status` stays that of the model itself. A name the model does not declare, a mutant naming none, and mutants on a composition are refused.
- `choose` decisions remain visible even when multiple branches feed one computation. `check` measures their complete paths and feasible class pairs. `generate(..., { ways: true })` searches missing paths and pairs without supplying expected answers. Impossible pairs require exhaustive evidence; exhausted searches remain undecided.
- `data("Price", object(...))` creates a nominal object type. `Price.create(...)` validates and freezes a value. In a model, use `construct(Price, {...})` and list `constructs: [Price]` in `implement`. The ordinary schema parser remains an explicit validation boundary. This is a TypeScript type guarantee, not protection from `any` or malicious host modules.
- `int64()` stores signed 64-bit `bigint` values; `rational()` stores reduced `Rational` values. `arithmetic` supports exact bigint, Rational, and Decimal operations; `quotient` returns an exact Rational, including for integer division. `int()` retains safe JavaScript integers and `number()` retains finite JavaScript numbers. Decimal arithmetic in the model and linear rules does not inherit decimal.js's process precision setting. JSON uses strings for int64, Rational, Decimal, and Temporal values.
- `string()` now normalizes to NFC, rejects unpaired surrogates, and measures and orders Unicode scalar values. Enum and literal declarations must already be NFC; parsed text is normalized. This changes results for supplementary characters and decomposed text.
- `jsDate()` carries a JavaScript `Date` and needs no `Temporal`, so it runs on every supported Node.js. `parse` refuses an invalid Date and keeps its own copy, and a Date written in a rule (`v.$gte(new Date(...))`) or a model is copied too, so changing yours later leaves the schema alone. It is ordered by the time it holds with `min`/`max`/`gt`/`lt`, a rule or a guard; borders step by a millisecond; a guard comparing two of them is read on their difference in milliseconds. JSON carries exactly the string `toISOString()` writes (`2026-09-07T12:00:00.000Z`), and `decode` refuses any other, since `new Date("2026-09-07")` and `new Date("2026-09-07T12:00:00")` read in the time zone of the machine. `generate` writes `new Date("…")`, and a rule describes a Date the same way, whatever the time zone.
- `rawString()` carries a string exactly as written: it neither normalizes to NFC nor refuses an unpaired surrogate, and a recorded answer is compared as written. Rules and models compare text as NFC, so reading one would answer as if it were normalized (`label != "é"` answers false for the decomposed `"e\u0301"`, which is two code points long); a rule, guard, ensures clause or model condition that reads a `rawString`, and `concat` of one, is therefore refused where it is written. Pass it through (`{ label: input.label }`), or compare a `string()` instead. A text constant of a model is kept as written, so a model may answer `"e\u0301"` as a `rawString`. A `string()` answer may be composed into a `rawString` input; the other way is refused, since `string()` would change it.

`check` reports `measures.constructions` and `measures.pairs` in schema version 2. Configure pair budgets with `pairs: { obligations, candidates }` or CLI `--pair-obligations` / `--pair-candidates`. Bounds apply to proofs and generation; an unresolved obligation fails strict checking. Pairs are asked only between fields whose decisions can meet: for a case written with `model`, the input fields each field of the answer turns on are one group (`measures.pairs.groups`), two fields in different groups (a fee and a tax code written to different fields) owe no pair, and fields summed, compared or chosen between are in one group and owe all of theirs. A case whose body cannot be read (an `action` with a plain `run`, a whole-input read, a `construct` or a choice at the top of the answer) is reported as `not read` and owes every pair as before.

```sh
chisel verify ./model.spec.ts
chisel verify ./model.spec.ts --json --candidates 4096 --ways 10000
chisel check ./model.spec.ts --strict --timeout 30000
npm run example:verified
```

`verify` exits 1 for either a counterexample or an unproved implementation. Text diagnostics use `file: error CHISEL001: description`, suitable for an editor task's problem matcher. `chisel doc CHISEL001` explains a code: what it means, a minimal example that triggers it and the usual fix; `chisel doc --search lean` lists the codes whose title, meaning or fix contains the text, and an unknown code exits 2 naming the known ones. The codes are `CHISEL001` (`verify`: a construction guarantee is refuted or undetermined) and `CHISEL002` (`equivalent`: two implementations are not proved equivalent). The table lives in `src/diagnostics.ts`, which only the CLI imports, and a test fails when a code is printed without an entry. TypeScript provides type errors and completion; [an example VS Code task](docs/editor-task.json) runs semantic verification. This repository's `build` runs the verifier on its complete expression example after TypeScript compilation.

The executable CLI runs all commands in a worker with a default 30-second deadline (including module loading), a 256 MiB old-generation heap limit, and a 1 MiB streamed-output limit. The deadline terminates synchronous loops too. `runIsolated(argv, timeoutMs)` from `@toiroakr/chisel/isolated` offers this boundary to hosts. It needs Node, which is why it has an entry of its own: `@toiroakr/chisel/full` imports no Node module, so a bundle of it runs where only Web APIs exist, such as a browser or an edge or serverless function runtime. Direct in-process `check` / `perform` calls cannot preempt arbitrary JavaScript callbacks; expression evaluation has its own step budget. The worker is a resource boundary, not an I/O sandbox for imported modules.

The proof system preserves matching quantified facts from input invariants and guards, including nested quantifiers and captured input fields. It also proves structural schema inclusion for collections and pipeline boundaries. Typed `map` and `fold` expressions prove their element and accumulator contracts. Recursive proofs, general higher-order functions, and unsupported substitutions remain unresolved. Full Souther language compatibility is not implied by a passing report; the guarantee applies to the selected model and the reported obligations.

### Function dependencies in models

Use `call` to invoke a declared function dependency in an expression:

```ts
const pricing = c.behavior("pricing", {
  input: c.variants("kind", {
    request: c.object({ quantity: c.int().min(1).max(100) }),
  }),
  result: c.int().min(1).max(101),
  effects: c.variants("kind", {}),
  dependencies: {
    price: c.dependency(c.int().min(1).max(100), c.int().min(0).max(100)),
  },
});
const implementation = c.implement(pricing, {
  cases: {
    request: c.model("price", (input, deps) => ({
      result: c.arithmetic("add", c.call(deps.price, input.quantity), 1),
      effects: [],
    })),
  },
});
c.verify(implementation);
```

`verify` takes the implementation and `check` the specification. Handed the other's value, or any other of Chisel's values, each throws a `SpecificationError` saying what it takes (`verify takes an implementation (what implement returns; of a specification, its implementation), not a specification`), and so do `generate`, `test`, `evaluate`, `perform` and `performSync`.

The verifier proves each argument satisfies the dependency's input contract and treats each call's result as an independent value allowed by its output contract. For `dependency(behavior)`, supported unconditional `ensures` also supply facts. Bind a result and branch on its variant tag to use a case-scoped `ensures` within the matching branch. Verification never executes the injected callback or uses a fake table as proof of its universal behavior.

At runtime, every call validates its input, output, and applicable `ensures`. Model inputs, value dependencies, and call inputs and outputs are copied and frozen, including Decimal values, to prevent a dependency from mutating values used by another expression. Unsupported host objects such as mutable custom class instances are rejected at this boundary; use plain data or the supported Decimal, Rational, and Temporal types. The proof is conditional on the declared dependency contracts; it does not certify host callback termination or implementation. Case-scoped dependency postconditions supply proof facts when `bind` or `matchValue` establishes the matching result tag. These bindings also expose result fields to expressions and guards. Local and repeated branch coverage remains unmeasured, as described below.

A function dependency may answer a promise, as one that reads a database or calls another service does: `perform` awaits it where the model calls it and holds the settled answer to the same contract, so `c.perform(implementation, input, { lookup: async id => (await db.find(id)) ?? null })` reads the answer as a value. Calls run one after another, in the order the model reads them, each after the one before has settled; a rejection fails the run with its own error. A model whose dependencies answer values is still evaluated synchronously, so fake tables, `check` and `generate` read it as before. An action's own code (`run`, `orElse`, a `match` handler or a free-form decision) reads a dependency's answer as a value, so a dependency that answers a promise there fails the run with a `SpecificationError` instead of being read as its answer; a dependency that answers a value reaches that code as before, called on the object supplied.

A model can pass the entire input with `c.call(deps.lookup, input)`; internal dependency bindings are excluded. `#deps` is reserved as a top-level input field when a behavior declares dependencies. Existing fake tables work with `call` in example checks.

### Local values and collections

`bind(schema, expression, value => body)` evaluates an expression once, validates its contract, and makes its fields available to the body. This also lets `choose` inspect a function result. Inside a model builder with a dependency that returns `answer`:

```ts
const answer = c.object({ accepted: c.boolean(), amount: c.int().min(1) });
const result = c.bind(answer, c.call(deps.lookup, input), value =>
  c.choose(value.accepted.$eq(true), value.amount, 0),
);
```

For a variant result, `matchValue(schema, expression, cases)` requires a body for every tag and exposes the fields of that case. It evaluates the expression once:

```ts
const answer = c.variants("kind", {
  missing: c.object({}),
  ok: c.object({ amount: c.int().min(1) }),
});
const result = c.matchValue(answer, c.call(deps.lookup, input), {
  missing: () => 0,
  ok: value => value.amount,
});
```

Where the expression is a field of the input declared with that schema, `matchValue` reads the field itself: its cases are measured like a guard on the field's discriminant (arms, ways and borders), and the fields of a case are proved under it, so a model written this way can pass `check --strict`.

### Absence is a case of a sum

A comparison reading a value that may be left out is refused where it is written: an optional field (`c.string().optional()`), a field of an object that may be left out, an entry of a record read by its key (`input.tags["owner"]`), a field only some cases of a sum declare, or the constant `undefined`. Such a comparison would hold whenever the value is left out, so `input.note.$eq("urgent")` would silently pass for an input without a note. `refine` throws (`refine reads $.割引額, which may be left out: write its absence as a case of a sum`), and so do `implement` for a guard or a model (`guard in note reads $.note, which may be left out: …`) and `behavior` for an `ensures` clause. Write the absence as a case of a sum instead, and read a case's fields where the case is settled: under an earlier guard or conjunct comparing the discriminant (`input.name.state.$eq("given").$and(input.name.value.$eq("x"))`), inside a `choose` on it, or in the case's body of a `matchValue`. A term of a sum reaches the fields of every case, and `implement` checks which reads are settled. An optional field may still be carried into an answer; only comparing it is refused.

```ts
const label = c.variants("state", { absent: c.object({}), given: c.object({ value: c.string().min(1) }) });
const result = c.matchValue(label, input.name, {
  absent: () => ({ verdict: "none" }),
  given: name => ({ verdict: "owner", name: name.value }),
});
```

`map(elementSchema, outputSchema, values, element => body)` proves the body for an arbitrary element. `fold(elementSchema, accumulatorSchema, values, initial, (accumulator, element) => body)` proves that the initial value and every update satisfy the accumulator schema. This is an inductive invariant, independent of the array length:

```ts
const bounded = c.int64().min(0n).max(100n);
const maximum = c.fold(bounded, bounded, input.values, 0n, (accumulator, value) =>
  c.choose(value.$gt(accumulator), value, accumulator),
);
const incremented = c.map(
  bounded, c.int64().min(1n).max(101n), input.values,
  value => c.arithmetic("add", value, 1n),
);
```

A `fold` always stops, by construction: it visits each element of a finite list once, and a model has no construct that calls itself, so there is no recursion to prove total (Souther 0.5.0 needs a size-change analysis and a `partial` opt-out for that reason; chisel has no counterpart because it has no such recursion). The evaluation is bounded as well: `interpret` stops after 100000 evaluation steps (its `steps` option) with an `EvaluationLimit`, so a sum over a list of 200000 ones throws `Model evaluation step budget exceeded` where the same sum over 1000 answers 1000.

These builders run at declaration time; the interpreter executes the resulting expressions. Nested collections and captured input fields are supported. Runtime checks validate each element and update, including the initial accumulator for an empty array. Iterations share the evaluation budget, and nested body proofs share the path budget. Dependency calls inside a body remain independent at each iteration.

Locals cannot escape their body. Declare each binding separately rather than reusing its expression in multiple locations. Top-level input names starting with `#local:` are reserved in models. Reading the whole input inside a body excludes local bindings.

Construction proofs and example coverage are separate. A branch on a dependency's answer (`matchValue` or `choose` over what `c.call` answers) is measured like a guard: the answer is read as a position of its own, written `lookup()` in reports, that may be any value the dependency declares it answers and is held to its `ensures` (a way they leave no value is owed no row). Rows reach such a way through the specification's `fakes`, and `generate` (given `fakes`, as `chisel generate` passes them) offers the input a fake row asks for each way or border point no row reaches yet, or names the answer a fake row must give. A branch on a value the model computes is measured too. A `bind` of a sum or difference of input numbers, a whole multiple of one, a constant or an object of such values is read where it is read (`bind(c.int(), c.arithmetic("add", input.a, input.b), total => c.choose(total.$gte(100), …))` is the guard `$.a + $.b >= 100`, with its border drawn on the input), and a condition that reads no value settles which way it goes. A quotient by a whole number compared with a rational is read multiplied out (`quotient($.a, 7) >= new c.Rational(3n)` is `$.a >= 21`); a rational compared with a plain number, which never holds as the model compares them, is refused by `implement`. This reading is for measurement only: the model runs as it is written, and what a run takes is recorded in the terms the analyses read. A sum of `number` fields is not read as an expression, since the model adds numbers in floating point and an exact expression could answer otherwise (`0.1 + 0.2 == 0.3`). A value Chisel cannot read as an expression (a product of two inputs, a bound `choose`, a concatenation, whose NFC form may be shorter than its parts, a temporal value, a fold's accumulator) is shown by what computes it (`multiply($.a, deps.rate)`), and a way through it, or a border point drawn on it, that no row reaches is settled by running the case's inputs through the decision: the fields the decision's choices turn on, every stand-in of the value dependencies, and every answer a function dependency's contract allows (its output, as the schema the answer is bound under also takes it, and its `ensures`). One that takes the way makes it a gap, and where a fake row gives that answer `generate` offers the input it asks; where those runs are every input, stand-in and answer there is and none takes it, no row is owed (three times a whole price is never 200). Before and after that, a comparison a sum, difference or product can never meet given the bounds of what it reads owes no row (two inputs of at least 2 never multiply to less than 4), and a product of two integer inputs equal to a whole number is tried at every divisor pair of it (a prime is never a product of factors of at least 2; 1000001 is 101 × 9901). Only where none of this settles it is it left `undecided`, as no cubes add up to a cube, which takes Fermat's last theorem to tell: deciding such a way in general is not possible. A branch inside `map` or `fold` is measured as the ways one element takes through the body (`each of $.lines[]: …`): an element of an array the input holds stands at that array's element position, so its borders and classes are drawn there and `generate` composes them, and a way through the body by a row holding one element that takes it. Branch-free collection expressions remain eligible for strict checking. Array-length relationships and arbitrary fold postconditions beyond the declared accumulator contract are not inferred.


## Commands

Chisel runs on Node.js 22.22, 24.15 and 26 or later, and on Bun. Only the temporal schemas (`instant`, `date`, `time`, `datetime`) need the Temporal API: Node.js 26 has it built in, and on earlier runtimes import a polyfill such as `temporal-polyfill/global` before using them. A specification without temporal values needs nothing more. The test suite loads `temporal-polyfill` where the runtime lacks Temporal, and CI runs it on Node.js 22, 24 and 26.

```sh
npm install
npm run check
npm run demo
```

`npm run check:render -- <diagram.mmd>...` draws Mermaid files (`chisel diagram --kind flow --out`, `--kind data`) in headless Chrome (`CHROME_PATH`, else the usual install) and fails when text sticks out of its box or an arrow does not reach a box at both ends, which Mermaid's parser cannot see. It is not part of `npm run check`; set `MERMAID_JS` to a Mermaid 11.x build to see the defect it was written for (the text of a `note right of` outside its note).

The built CLI can load TypeScript directly.

```sh
node dist/cli.js generate ./cancel-order.spec.ts
node dist/cli.js check ./cancel-order.spec.ts
node dist/cli.js check ./cancel-order.spec.ts --strict
```

`check` reports the current state without failing by default. `--strict` exits with status 1 while examples are unanswered, input/result/effect variants, classes or border points are uncovered, the implementation is absent or pending, control policies are incomplete, or the implementation disagrees with an example. It also fails for `undetermined`: missing measurements, unproved constructions, exhausted budgets, and opaque callback bodies must not certify a build. `adequate` is now exactly `verdict === "satisfied"`.

### Levels: `--level light|full`

`check --level full` is the default and does what it always did. `check --level light` is for an editor that wants an answer while you type: it runs the rows and reads cases, classes and the borders the rows meet, and leaves out the stages that search or prove, then names them. The stages are `disregards` (moving each disregarded field and rerunning the model), `pairs` (combinations of classes), `ways` (arms and ways through the guards, with their feasibility, and the search for a row at a border point no row met, which stays `undecided`), `walks` (fold rewrites), `constructions` (the proofs) and `stops`. They are listed in `skipped` of the report (and of `check --json`, where it is absent from a full report) and printed as `skipped stages (--level light): …`.

A light run never answers `satisfied`: where a full run would, it answers `undetermined`, so `check --level light --strict` always exits 1 and cannot certify a build; use `full` in CI. What the rows show stays true in light: a failing example, an unanswered row or an uncovered class is still `not_satisfied`.

Timed on the cart-checkout example (`examples/cart-checkout`), the largest (in process, mean of 10 runs): `full` about 90 ms, `light` about 2 ms. In a single cold run of `full` (168 ms), the pairs stage took about 136 ms and the rest is the rows and borders; the other skipped stages take a few milliseconds on the examples but are bounded only by search limits (such as 4096 combinations, 10000 ways, 255 disregard combinations), so they are skipped too. Writing `chisel check` with no level is unchanged.

Invalid command lines, including unknown subcommands, unknown flags, and missing required arguments, exit with status 2. Errors while executing a command exit with status 1.

## Progressive demo

The [hotel reservation demo](./examples/progressive-demo/README.md) runs the complete declaration → generation → human answer → refinement → implementation sequence.

```sh
npm run demo
```

## Analysis

The analyzer follows the example-adequacy model of [Souther](https://github.com/souther-lang/souther). It measures what the model itself states and nothing else:

- **Cases** of the input, result and effect variants. Evidence is graded: an input case is `specified` by a row, `executed` when the model ran on it and `verified` when the row held; a result or effect case is `specified`, `observed` or `verified`.
- **Classes** of each input position, derived from the types: an optional field (`c.string().optional()`) is absent or present, a `boolean` true or false, an `enum` one of its values (`c.enum(["draft", "submitted"])`, with what each means as `c.enum(["draft", "submitted"], { labels: { draft: "下書き", submitted: "申請中" } })`, a choice with nothing to carry, which a guard may compare with `$eq`/`$ne` and a `match` may select; ordering it with `$lt` and the like is listed as a comparison Chisel cannot read, since its values order by their text), a `variants` field one of its cases. A class an `eq`/`ne` invariant refuses is `excluded` and counted neither way, and so is one that invariants relating several booleans, enums or `variants` cases leave no combination for (`.refine(v => v.甲.$eq("x").$or(v.乙.$eq("y")))` with `.refine(v => v.甲.$ne("x").$or(v.乙.$eq("y")))` leave `乙` only `y`). The same holds for an input case an invariant on the input sum refuses (`variants(...).refine(v => v.state.$ne("archived"))`), and a rule on a field every case shares draws its border under each case. A position no rule draws a line through is `not derivable`, which is a fact about the model rather than a gap.
- **Borders** drawn by an invariant that compares a value or a `length` with a constant, with the four domain-testing points `ON`, `OFF`, `IN` and `OUT`. Outside an invariant nothing can be constructed, so `OFF` and `OUT` are excluded; `ON` and `IN` are owed a row. An invariant ordering two positions, such as `object({ 数量: c.int(), 上限: c.int() }).refine(v => v.数量.$lte(v.上限))`, draws its border on their difference (`@case.数量 − @case.上限`, `ON = 0` and `IN < 0` owed, `OFF = 1` and `OUT > 1` excluded), as Souther draws the border of a relation an input's type states, whether the case or an object one of its fields holds declares it (one comparing a field with itself draws none, and is reported as a model error when no value keeps it); an invariant on an answer draws none. `int`, lengths, instants and the calendar types have a neighbouring value (a `date` steps by a day, a `time` or `datetime` by a nanosecond); `number` and `string` do not, so their `OFF` point is not named. A point one bound owes is excluded when another bound refuses it, and bounds that leave nothing admitted (`$ >= 10` with `$ <= 5`) are reported as a model error rather than as gaps. A length is never negative, so a point that would lie below zero has no point there (`none: a length is never negative`) and no row is asked for at it, whether the border comes from an invariant or a guard. A `time` lies between `00:00` and `23:59:59.999999999` in the same way, so a point past either end is `none: a time of day lies within one day`.
- **The lines beside a border** over two or more fields, as Souther's E1938 asks: once every point a guard's border owes has a row, the rows that reached it may still fall on the same sides of a line one weight away, so that the guard could have been written as that line. For a guard `y <= 2 * x` whose rows all have `x = 0`, the report names `-@case.x + @case.y = 0` (`border.beside`, `not told`, printed as `隣の線 ! … と見分ける行がない`) and the specification is not adequate until a row the two lines answer differently at is written; each part's weight is moved by one up and then down, in the order of the fields' paths, and the first line the rows allow is named, with an input to write a row at (`beside.input`, `@case.x = 1, @case.y = 2` there): a step along the border from a row that the guards before it still let through, preferring one the other guards also keep and then the fewest steps, as Souther's hint does; `generate` offers a row there, named `隣の線 (…)`, or lists the border among those it could not compose when no such step is found. Souther reports it as a warning that still fails adequacy, and so does Chisel.

Besides `c.instant()` for an exact moment (`Temporal.Instant`), `c.date()`, `c.time()` and `c.datetime()` hold a calendar date, a time of day and a wall-clock date and time (`Temporal.PlainDate`, `PlainTime` and `PlainDateTime`); a condition orders values of one of these types, and ordering two types against each other does not compile.

A model moves one of these values by a whole number of one unit with `c.plus(value, amount, unit)` and `c.minus(value, amount, unit)`, and counts the whole units from one to another with `c.between(start, end, unit)`, as Temporal's `add`, `subtract` and `until` do:

```ts
c.model("plan the receipt", order => ({
  result: {
    outcome: "planned",
    expectedOn: c.plus(order.exFactoryOn, order.leadTimeDays, "days"),
    daysLate: c.between(order.exFactoryOn, order.completedOn, "days"),
  },
  effects: [],
}))
```

The unit is the type's: a date takes `years`, `months`, `weeks` and `days`, a time of day and an instant `hours`, `minutes`, `seconds` and `milliseconds`, and a date-time both, so `c.plus(time, 1, "days")` does not compile. The amount is a whole number, which may be negative. A month or year that lands past the target month's last day moves to that day (`2026-01-31` plus a month is `2026-02-28`) unless `{ overflow: "reject" }` asks for the value to be refused instead; a time of day wraps at midnight (`23:00` plus 90 minutes is `00:30`); `between` drops a part of a unit, toward zero, and is negative when the end comes first; it counts a unit of fixed length (`weeks` to `milliseconds`) between dates or date-times of two calendars in the ISO calendar, since such a unit counts alike in every calendar, and leaves months and years to Temporal, which refuses to count them across calendars. `verify` places a date, a date-time and an instant on one line of nanoseconds since 1970-01-01, so a move by a unit of fixed length (`weeks` to `milliseconds`) and a count between two such values are proved from the bounds of their parts, as integer arithmetic is: `c.plus(on, by, "days")` with `on` at most `2099-12-31` and `by` from 0 to 365 meets a `c.date().max(...)` a year later, and is refuted with a counterexample against one that ends on `2099-12-31`; a date with no bounds may be moved out of the range Temporal holds, so it is left undetermined. A month or year has no fixed length and is left undetermined too, and so is a count in `weeks` whose end may lie within a week of that range, since Temporal places the week past the end to round the count. A moved time of day meets a `c.time()` without bounds when its amount is a safe integer short of the 2^53 seconds Temporal refuses as a duration; an amount that may lie past the safe integers leaves any move undetermined.

Any schema takes `.describe("...")`, as in zod, and a behavior a `description`, saying what they mean to the people reading the specification; neither changes what is parsed or measured, and an optional field carries the description of what it holds. `variants("状態", { 下書き: c.object({...}).describe("まだ申請していない"), ... })` names each case.

In the function root (`import * as c from "@toiroakr/chisel"`) a schema has no methods, so the same words are written `c.describe(schema, "...")`, which a bundle pays for only where it is called. A state diagram words a guard by them: a field is named by its description and an enum value by its `labels` (`advance [migration 1 ships a script = true]`, `advance [not restricted]`), and a field nothing describes keeps its path.

A machine takes a `description` too (`c.machine("order", { description: "From the order to its receipt.", state, command, ... })`), and a description given to the state object (`c.object({...}).describe("...")`) and to each command case of a `variants` command is drawn as well. A state diagram prints the machine's name and description as its title (`labelloc=t`, so `--legend none` keeps it), the state's description as the first line of the legend's row for a box, and one `command: description` line for each described command that has an arrow, in a block of its own beside the figure (also kept by `--legend none`); `chisel docs` writes the machine's description under its heading. The flowchart of a model (`--kind flow`) takes the behavior's `description` as its title, in the front matter of the Mermaid block. A diagram of the data (`--kind data`) has no place for the description of an entity, so only a field's description is drawn there. Words and descriptions are drawn as written, so the figure is in the language they are written in.

Use `c.int()` for whole units such as yen and pieces, and `c.decimal(scale)` for values with fixed fractional digits. A `c.number()` has no value next to a bound, so `price < 1000` owes a row at 1000 but cannot name the one just below it. Where the digits after the point are fixed, as for an amount in cents or a weight in grams, `c.decimal(2)` (or `decimal(3)`) says so. Its values are [decimal.js](https://github.com/MikeMcl/decimal.js) `Decimal`s, so arithmetic on them is exact (`new Decimal("0.1").plus("0.2")` is `0.3`): a value with more digits is refused, a bound steps by one unit of the last digit, so the same guard owes a row at 999.99 too, and `generate` writes the rows as `new Decimal("999.99")`, importing decimal.js beside chisel. A bound written off that grid, such as `$gte(new Decimal("0.004"))` in cents, draws the border of `$gte(new Decimal("0.01"))`. An equality with such a value settles without a row (`$ne(new Decimal("0.005"))` in cents always holds, and `$eq` never does), so it is refused wherever it is written: `implement` refuses it in a guard (`guard in 半端な額 compares $.合計 with 0.005, which no decimal(2) holds: $.合計 != 0.005`), `refine` and its shorthands in an invariant (`refine compares $.合計 with 0.005, …`), and `behavior` in an `ensures` clause (`Ensures 半端にしない compares value.合計 with 0.005, …`). A decimal is compared only with a decimal: two of them draw a border on their difference in units of the finer scale.

The common bounds have zod's shorthands, each desugaring to the same rule `refine` would take: on numbers, decimals and the temporal types `min`, `max`, `gt` and `lt` compare the value (with a bound of the same type, such as `c.date().min(Temporal.PlainDate.from("2026-01-01"))`), and on strings, arrays and records `min`, `max` and `length` compare the length, so the borders keep a value and a length apart. `refine(v => ...)` states anything else, such as a relation between two fields (`.refine(v => v.start.$lte(v.end))`), and takes a name first, as every named construct does (`.refine("starts before it ends", v => v.start.$lte(v.end))`, as do the shorthands, `c.int().min("at least one", 1)`), which the issue for a value breaking it carries as `invariant` (`Invariant starts before it ends violated: $.start <= $.end`) and the borders it draws are labelled with; a value is refused with one issue for every invariant it breaks, and one schema may not name two invariants alike; its callback returns a rule built with term operators, not a boolean, so a condition the analysis cannot read does not type-check. A numeric or decimal term also adds and subtracts, `v.甲.$gte(v.乙.$minus(v.丙))` or `v.甲.$plus(2).$lte(v.乙)`, as Souther conditions do: the comparison reads the value of the expression, and one holding a field that may be left out is refused, as every comparison reading such a field is (see [absence is a case of a sum](#absence-is-a-case-of-a-sum)). A guard or an input invariant comparing an expression of integer or number fields draws its border on the expression, as Souther does: `甲 >= 乙 − 丙` has its `ON` point at `甲 − 乙 + 丙 = 0` and its `OFF` point at `-1`, and `generate` writes a point by moving a field the expression counts once, trying each in turn until the input takes the row (a point of `2 * 甲 >= 2 * 乙`, which counts none once, is named among those it could not compose), and the guards on one expression are read together, so a point of `甲 >= 乙 − 丙` behind `甲 <= 乙 − 丙` that no value reaches is owed no row, and so is one the fields' own bounds leave the expression no value at (with `甲` and `丙` at least 0 and `乙` at most 0, `甲 − 乙 + 丙` is never below 0, so `OFF` and `OUT` are owed none); a row `generate` moves across an invariant ordering two numbers, such as `correctQty < recordedQty` when `correctQty` is moved to 1, has the other number moved to the nearest value that keeps it (`recordedQty = 2`); an expression over decimals is still listed among the comparisons Chisel cannot read.

A helper that builds a `refine` rule from terms types its parameter with `c.SchemaTerms<typeof Facts>` (the terms of a whole schema) or `c.TermOf<T>` (one field), so it needs no `any`: `const effective = (facts: c.SchemaTerms<typeof Facts>) => c.and(facts.present.$eq(true), facts.count.$gt(0))`.

```ts
const Line = c.object({
  quantity: c.int().min(1),
  unitPrice: c.int().min(0),
});
const Lines = c.array(Line).min(1);
const SubtotalByProduct = c.record(c.int().min(0)).min(1);
```

A record's length is its number of keys, so `SubtotalByProduct` needs at least one product; `generate` writes it as `{ "<key>": 0 }`, one entry showing the shape of its value, the way an array placeholder holds one element.

- **Arms and rules** of an action's `guards`, and the borders and classes its guards draw. A guard compares with the same vocabulary as an invariant: a condition is written on terms, which read a field by its own name, as `run` reads the value (`line.quantity`), and whose operators carry a `$` prefix, so no field name can shadow one: they compare with `$lt`, `$lte`, `$gt`, `$gte`, `$eq` and `$ne`, measure with `$length()`, read a string as `String.prototype.trim`, `toLowerCase` and `toUpperCase` give it back with `$trim()`, `$lowercase()` and `$uppercase()` (in the order written, the value itself left as it is, so `reason.$trim().$length().$gt(0)` refuses a reason of only spaces and `code.$trim().$lowercase().$eq("abc")` matches ` ABC `; a bound no string reads as, such as `"ABC"` after `$lowercase()`, has no point at it, so such an equality never holds and owes no row), quantify over array elements with `$all` and `$any`, and combine with `$and`, `$or` and `$not`. A condition becomes a guard with `$else`, which answers when the condition does not hold; that answer is an ordinary result case, so a business rejection is data, not an exception:

```ts
const implementation = c.implement(checkout, {
  cases: {
    withItems: c.action("check stock, then confirm", {
      guards: cart => [
        cart.lines.$all(line => line.quantity.$lte(line.stock)).$else(() => ({
          result: { type: "rejected", reason: "out of stock" },
          effects: [],
        })),
      ],
      run: cart => confirm(cart),
    }),
  },
});
```

  Every guard has a `holds` and an `else` arm, and every case of a `match` is an arm (a `match` that leaves out a case of the `variants` or value of the `enum` it matches on, or names one it does not have, fails to compile, and one on a sum that may be left out, or is held by something that may be, is refused by `implement`, since no case would take its absence: write the absence as a case of the sum); each way through the guards is a rule. Where every value the guards and the `match` read is a boolean, an `enum` or a `variants` case and their combinations are few enough (`feasibility.combinations`), Chisel tries each combination the invariants on those values keep and lists only the ways some combination takes, since the ways `$and`/`$or` spell grow exponentially with the conditions while the combinations stay few; otherwise it lists at most `feasibility.ways` ways (10000 by default, `chisel check --feasibility-ways <n>`) and leaves a decision with more unmeasured instead. Before it counts, it prunes and splits: a way whose steps hold one value equal to two constants (`$.type == "a"` then `$.type == "b"`), or a `match` against a comparison it contradicts, is never listed; and the fields of a model's answer that read nothing another field computes (each reached through plain objects and lists, and the bodies of binds of a value that chooses nothing) are independent parts, whose ways are listed and counted apart (`result.sets.tierChanged: …`) and add up rather than multiply, a run handing each part's steps apart as it does an iteration's. A model answering nine independent verdicts of a dozen choices each has a few hundred ways, not millions. `verify` proves such a model part by part: the answer's frame with each part standing as any value of the schema at its place, each part against that schema, and each `ensures` clause over the ways of the parts it reads only (where the frame is not proved so, as when an invariant relates two parts, it proves every way together as before). A way's `==`/`!=` between two booleans, enums or sum tags is settled with them by trying their values, and between two strings no invariant narrows by which of them the way makes equal; a field of a sum's case is read with the schema the case gives it, since a way reads one only where it settled the case. A quantified condition and the same condition written negated (`any(xs, x => all(ys, y => y != x))` and `all(xs, x => any(ys, y => y == x))`) are known to be each other's negation. Such a decision is reported in `toBeChangedFirst` with what to change, read off the model's shape without listing its ways (`c.modelChanges(specification, options)`, which `chisel check` prints under `計測の前に:` before it measures in text mode; with `--json` the guidance is in the report's `toBeChangedFirst`): the ways of a model multiply across the parts a way goes through all of, so the report names parts, chosen greedily and each itself within the limit, that, declared as behaviors of their own and called as dependencies (whose answer is read as a value, their choices measured once in their own reports), leave the rest within the limit (a guide, not the smallest split there is); for guards, it names the stages that, joined with `compose`, are each within it (or says no such split exists). Nothing it says depends on the measurement, so the model can be changed as soon as it is printed. A check that runs long says on stderr which behavior and phase it is on, after three seconds and then once a minute (`progress` in `CheckOptions` and `GenerationOptions`).

`chisel check --to-the-end` (`toTheEnd: true` in `CheckOptions`) lifts that limit instead: the decision is measured as written, bounded only by `--timeout`, and the report names it in `measuredPastLimit` (`toBeChangedFirst` is then empty and `modelChanges` says nothing). A run cut by `--timeout` prints that the measurement is undetermined and exits 1, never satisfied; without the flag `--strict` still fails on the unmeasured decision.

Following Souther 0.5.0, a check also reports `walks`: every `fold` a model writes is run, for each answered row that took a second element, with the walk stopping after its first step and with every step handed the seed; a rewrite no row tells apart is `not told`, which makes the specification inadequate, and `generate` offers a row with the walked list grown to two elements. It reports `stops`: every operation, temporal move and construction a model writes is judged once as `may stop` (with an input that stops there, and for a division by an input field the invariant that keeps it from stopping), `never stops` (shown by an exhaustive run, a proved construction or the exact range of the operation) or `not resolved`, which leaves the verdict `undetermined`. Guard borders over one computation owe their weights from the lines beside them once, however many thresholds it is compared with. `generate` also offers suggested rows that owe nothing: the inputs a called behavior's recorded rows were written with, asked in its caller. A condition may also relate a place to a value: `v.email.$endsWith("@example.com")`, `$startsWith`, `$contains`, `v.rates.$hasKey("USD")` on a record and `v.tags.$includes("vip")` on an array; against a written value it divides the place into the classes the relations come out in, each owed a row, and a way whose relations contradict each other by their laws owes none. `c.decimal()` without a scale takes any finite decimal, `c.round(value, scale, mode)` and `c.divide(a, b, scale, mode)` round exactly at any scale, and a run with no room to write an answer fails as `OutOfRoom`, which `check` reports apart from the model's failures. A fold or map takes its step as a value too: `c.fold(element, output, xs, seed, c.choose(cond, c.step<[number, number], number>((total, x) => …), c.step<[number, number], number>(…)))` chooses the step once, before the walk. A way or an arm no row took is a gap only when some row could take it: where the conditions it passes contradict each other or the invariants of the values they read (`$.x >= 10` holds and `$.x >= 5` fails), no row is owed, and that includes an invariant relating several booleans, enums or `variants` cases by `==`/`!=` (with each other or with a value) and `$and`/`$or`/`$not`, whose combinations Chisel tries up to a limit (`c.check(specification, { feasibility: { combinations } })`, `chisel check --feasibility-combinations <n>`, 4096 by default; past it the way is undecided); where a condition Chisel cannot read (`all`/`any`) shares a value with another, it is undecided, which leaves the verdict `undetermined` rather than `not_satisfied`. Both are counted under their reason instead of listed. A guard border point is settled the same way, from the conditions a row has passed before it reaches the comparison. That holds for a comparison of two positions too, read on their difference: behind a guard `x <= y`, the `IN (> 0)` point of a later `x >= y` is one no row can reach, so no row is owed there, as Souther refutes a point the rules leave no value at. `generate` offers a row for each way no row takes but some row could: where the way ends in a `match`, it moves the matched field of a row that reaches it, and, with `chisel generate --ways` (`c.generate(examples, implementation, { ways: true })`), where every condition on the way compares a boolean, an `enum` or a `variants` case with a value (`==`/`!=`), it writes all of them at once, so a way that needs several values chosen together (`$.甲 == "x"` and `$.乙 == "y"`) gets a row too. Without it such a way is only named, since every way through `$and`/`$or` is its own row and their number grows quickly with the conditions. Wherever a row `generate` writes would break an invariant relating several booleans, enums or `variants` cases, the other values those invariants reach are chosen again so the row keeps them, and a way row is tried from every answered row of the case before its placeholder. A way with an ordering, a length, `all`/`any` or a field inside a `variants` field it cannot compose is named in its output instead. A guard comparing a position with a constant divides it into classes and owes all four border points; one comparing two positions with an order draws its border on their difference, while an equality between two positions draws none, since its `holds` and `else` arms already ask for a row on each side of the line. A guard point is met only by a row that reached the comparison.

Any free-form `run` closure, including `action({ run })` and match handlers, may contain hidden branches and constructions. Declared guards still have coverage measurements, but `measures.constructions` is `undetermined`, so the specification cannot be certified. The same holds for a comparison inside `rules` that Chisel cannot draw a line from.

## Checking a contract without running its implementation

A shipping rule can allow free shipping for a total of 49 even when the implementation charges the right fee. An implication requires free shipping at 50 and above and leaves lower totals open. An equivalence (`iff`) also excludes free shipping below 50.

```ts
import * as c from "@toiroakr/chisel/full";
import { shipping, rows } from "./examples/shipping.spec.js";

c.checkContract(rows);                              // Must each example follow from the contract?
c.analyzeContract(shipping, { deterministic: true }); // Does every input have exactly one result?
c.mutateContract(rows);                             // Which changed clauses escape these examples?
```

`checkContract` needs only the example set. A row is `entailed` when at least one result is allowed and every allowed result matches the expectation. A `caseOf` expectation requires just that case. An alternative answer shows an underconstrained row. Invalid rows, unanswered rows, contradictions, counterexamples and incomplete searches all prevent success. An empty table entails no examples here.

`analyzeContract` checks that each input admits a result. Ask for `deterministic` only when two valid results would be a bug. `mutateContract` requires an entailed table, removes clauses and changes comparisons and logical connectives. For compiled clauses from the root runtime, only whole-clause removal is tested. A gap is a change with an observable difference that the examples miss. See `difference.added` and `difference.removed` for witnesses. An empty run, an inconclusive change, an omitted change (past `maxMutants`, default 100) or a gap makes `complete` false.

```sh
chisel contract examples/shipping.spec.ts --deterministic --mutate
chisel diff examples/shipping.spec.ts test/fixtures/weaker-shipping.spec.ts
```

Both commands print JSON. The first checks all examples supplied and exits 1 on any failed or incomplete check. With no examples it checks the domain alone unless mutation testing was requested. The second (`diffContracts(before, after)`) exits 1 if the proposed contract permits any new answer, including when it also forbids some old answers, or if the comparison is inconclusive. Strengthening alone passes the comparison. Run `contract` too to detect contradictory requirements. Select one behavior with `--behavior` when comparing files with several.

These checks cover effectless behaviors without dependencies. The budget (`candidates`, CLI `--candidates`, default 4096) bounds each enumeration and the pairs checked in each search. Only exhaustive searches can establish a universal result. Comparison needs the same nonempty finite input and result domains on both sides. Neither the model nor production code is run.

## Postconditions and dependencies

A behavior can state what it ensures of its answer, and declare the outside world it needs:

```ts
const findMember = c.behavior("find-member", {
  input, result, effects,
  dependencies: { now: c.dependency(c.instant()), lookup: c.dependency(c.string(), c.boolean()) },
  ensures: clause => [
    clause.when("a found member is the one asked for", ["found"], (asked, answer) =>
      asked.id.$gt(0).$and(answer.id.$eq(asked.id)),
    ),
  ],
});
```

Every answer an example writes, the model produces or a conformance subject returns is held to the clauses, and a comparison of the input with a constant draws a border. Clause names must be distinct, and `check` says of every part of every rule how much of it the checker can read (`derivable`, `exact match`, `always holds`, `never holds` or `runtime only`) and which answer cases no clause states anything about. Example rows stand in for value dependencies with `with: { now: ... }` (`generate` writes one on every row it offers, the placeholder of the dependency's type under what the row it moved from writes, so a generated row runs as it is pasted), and a specification stands in for function dependencies with `fakes: [fake(findMember, "lookup", [["m-1", true]], { otherwise: false })]`. An action reads a value dependency in a guard condition through the second argument of its `guards` builder, `action("future only", { guards: (request, deps) => [deps.now.$lt(request.at).$else(...)], run: ... })`: the condition is evaluated against the stand-in a row writes with `with`, and the comparison is measured like any other (here, a border on `deps.now − @case.at`). Function dependencies stay out of conditions. A function dependency can be another behavior, `dependencies: { stock: dependency(checkStockExamples) }`: a fake table for it is then held to that behavior's `ensures` (a row that breaks one is an error) and to its recorded rows (a row answering differently from one is a warning).

`check` now enforces feasible pairs of classes as obligations (`measures.pairs`), and retains the older reached counts in `pairs` for display, over the same classes the report lists (including those guard thresholds draw, and leaving excluded classes out), and `check --json` writes the whole report as one document, described by the closed JSON Schema in [`schema/report.schema.json`](schema/report.schema.json) (published as `@toiroakr/chisel/report.schema.json`). The arms, rules, and comparisons measures retain their availability and weakening metadata; pairs record each obligation and constructions record each proof; every border point, arm, way, and pair carries a stable `obligationId`; `incompleteness` lists the rows that were not observed (not run for want of a stand-in, or not come back); and `sources` names the spec file each report's `source` refers to. `schemaVersion` is raised only when a field is removed or renamed.

### Reading a union, and clauses about some of its cases

The terms an `ensures` clause is handed expose the fields of every case of a sum, typed by the cases that declare them, so `read.expiresAt` needs no cast where only the `recorded` case has it. A term of a sum is a path, and a path no case of the input holds reads as absent, which makes a comparison hold: `c.lte(read.expiresAt, read.now)` is true for an input of another case. Name the case first, as the absence check expects: `c.and(c.eq(read.state, "recorded"), c.lte(read.expiresAt, read.now))`. To say a clause of some input cases and no others, write it with `c.given(name, cases, rule)`, which `ensures` takes beside the clauses it builds; its `read` is then typed as those cases, and the rule is held of inputs in them only:

```ts
ensures: () => [
  c.given("a passed expiry is a candidate", ["recorded"], (read, answer) =>
    c.or(c.eq(answer.verdict, "candidate"), c.not(c.lte(read.expiresAt, read.now)))),
],
```

`clause.when(name, resultCases, rule)` narrows by the answer's case. `c.protocol` and `c.given` are functions of their own rather than methods of the builders, so a bundle holds their checks only where a behavior writes one.

A condition over fields is written as the values it expects with `c.is`, in the place of a rule in `c.cond` and `c.choose`: `c.is({ owner: "application", appId: "other" })` holds when `owner` is `"application"` and `appId` is `"other"`, whatever the fields it leaves out hold. A value may be `c.not("absent")` (any other value) or `c.oneOf(["absent", "own"])` (any of them), and a nested object names the field inside it. `clause.never(name, c.is({ … }), answer)` says the answer (the case's name where the result is a sum, or none of the answers of a `c.oneOf([...])`) is never given when the condition holds of the input, and `clause.only(name, answer, c.is({ … }))` says the answer (or one of a `c.oneOf`) is given only when it holds. `c.is` of a list, `c.is([{ owner: "workspace", name: c.not("absent") }, { owner: "workspace", appId: c.not("absent") }])`, holds when any of its conditions does:

```ts
const classify = c.behavior("classify", {
  input: Facts,
  result: c.enum(["own", "conflict", "unmanaged"]),
  effects: c.variants("kind", {}),
  ensures: clause => [clause.never("an application never owns a resource tagged with another app id", c.is({ owner: "application", appId: "other" }), "own")],
});
// in the model of the case
c.cond([
  [c.is({ labelled: false }), "unmanaged"],
  [c.is({ owner: "application", appId: c.not("absent") }), "conflict"],
], "own")
```

`c.is` does not know the input it will read, so the types do not check its field names: write `c.is<Input>({ … })` with the input's type to have the names and values checked. Left unchecked, a misspelt name is refused where the model or the `clause.never` is declared, as a read of a field that may be left out, except for a top-level name written in `c.choose` or `c.cond`, which holds like any comparison with a field that is not there. Inside a nested object the facts are read in the order they are written, so name a sum's discriminant before the fields only some of its cases have (`{ pay: { kind: "card", last4: "4242" } }`). A `c.is` always reads the input of the case it is written in (not an element of a `c.map` or `c.fold`), and `c.is({})` or an empty nested object is refused since it holds of everything. A `c.is` stands alone: join conditions by naming more fields in one, by a list (any of), or by the order of `c.cond`'s branches, since `c.and` and `c.or` read rules, not a `c.is`.

## The calls a behavior makes

`effects` declares which calls a behavior makes; `ensures` says nothing of them. `protocol` says what order they come in and when they may be made, and `verify` and `checkProtocol` hold code to it. A workspace is deleted only after its expiry is read again, and only if that second read still says it has passed: someone may have renewed it in between. The input carries both reads, so the interruption is a pair of values the checks try:

```ts
const prune = c.behavior("prune one workspace", {
  input: c.variants("state", {
    listed: c.object({ expiresAt: c.jsDate(), recheckedExpiry: c.jsDate(), now: c.jsDate() }),
    unlisted: c.object({}),
  }),
  result: c.variants("verdict", { deleted: c.object({}), kept: c.object({}) }),
  effects: c.variants("type", { recheckExpiry: c.object({}), deleteWorkspace: c.object({}) }),
  protocol: c.protocol(rule => [
    rule.before("recheckExpiry", "deleteWorkspace"), // every deleteWorkspace comes after a recheckExpiry
    rule.only("deleteWorkspace", read => c.and(c.eq(read.state, "listed"), c.lte(read.recheckedExpiry, read.now))),
    rule.atMostOnce("deleteWorkspace"),
  ]),
});
```

Names in the rules are the declared effects (a name that is not one is refused where it is written), and an `only` rule reads the input.

- **A model** (`c.implement` with `c.model`): `performSync` and `perform` refuse effects that break a rule (`Protocol recheckExpiry before every deleteWorkspace does not hold of the effects deleteWorkspace`), an example row whose expected effects break one fails in `check`, and `verify` proves each way through the model, reading the list of effects the way answers: `before` and `atMostOnce` by the list, `only` from the way's conditions. A way where the proof fails is `refuted` with an input when a run on the domain it samples breaks the rule (a model that decides on the first read, `expiresAt <= now`, is refuted by an input where `recheckedExpiry` is after `now`), and `undetermined` otherwise. A behavior with a protocol is `verified` only when every way is proved, so an effects list the proof cannot read as a list of declared calls leaves it undetermined.
- **Code that makes its own calls** (a function that lists, asks, then deletes) is run by `checkProtocol` from `@toiroakr/chisel/full`. It hands the code an `api` with one function per declared effect, records each call, and answers the calls from the input:

```ts
const report = await checkProtocol(prune, async (api, input) => {
  if (input.state !== "listed") return;
  const again = await api.recheckExpiry();
  if (again <= input.now) await api.deleteWorkspace();
}, { answers: { recheckExpiry: input => input.recheckedExpiry } });
// { status: "passed", checked: 126, exhaustive: false, failures: [] }
```

A call the behavior does not declare (`api.dropDatabase()`) fails the input even where the code catches what it throws. A failure names the input, the calls made and the rule: `{ input: { state: "listed", expiresAt: …, recheckedExpiry: <after now>, now: … }, calls: ["recheckExpiry", "deleteWorkspace"], reason: "Protocol deleteWorkspace only when … does not hold" }`. `inputs` runs the inputs you write instead of the ones the schema gives (a date comes with the points a millisecond and a day either side, so before, equal and after are all tried), and `exhaustive` says whether the inputs run were every input the schema allows: a pass over a sample says nothing of the rest.

A protocol built with `protocol` from the package root works on both the root and `/full` behaviors. `checkProtocol` rejects a missing or empty protocol and an empty set of inputs. Pass `{ coverage: true }` to see the number of inputs that made the constrained call for each rule (`later` for a `before` rule). Zero means the rule never had to reject a call.

## One model, several behaviors

Behaviors that work on one record can share its model as their input: `input: Report` in each of them, so a state added to `Report` reaches every behavior at once. Each of them is then asked about every field of every state, including fields its answer never turns on. `disregards` says which, per input case like `cases`, with `$default` for every case not written; `r => [r]` disregards a whole case:

```ts
export const approve = c.behavior("approve", {
  input: Report,
  result, effects,
  disregards: { submitted: r => [r.lines, r.urgent], $default: r => [r] },
});

c.implement(approve, {
  cases: {
    submitted: c.action("approve within the limit", {
      guards: r => [r.amount.$lte(r.limit).$else(refuse("over the limit"))],
      run: approved,
    }),
    $default: c.action("refuse unless submitted", { run: refuse("not submitted") }),
  },
});
```

A disregarded field draws no classes of its type, no invariant borders and no borders an `ensures` clause draws on it, so `generate` offers no row that only moves it; where a guard or a `match` reads it, it keeps the classes the guard draws or its own classes, since the arms turn on them. Every input case is still owed its row, guards still draw their borders and arms from the whole input, and an invariant that leaves a disregarded field empty is still a model error. Rows keep the whole record, so `c.test` hands production code what it takes. `check` holds the claim: it moves the disregarded fields of an answered row, each element of an array and each entry of a record on its own, through every combination of their other classes and of the invariant border points they would have owed (`IN (> 0)` for an `int().min(0)` at 0), smallest first, runs the model on each and fails the row on the first answer that changes, naming the fields it moved (`approve disregards @submitted.urgent, but its answer changed when @submitted.urgent was true`). A row with more than 255 combinations the input can hold, or more than 4096 candidates before those it cannot hold are left out, is not tried (the limits are the caller's: `c.check(specification, { disregards: { combinations, candidates } })`, or `chisel check --disregard-combinations <n> --disregard-candidates <n>`); it is listed in `incompleteness` as `disregards not checked` and leaves the verdict `undetermined`. `cases.$default` decides every case `cases` leaves out; it is one decision, so its arms and ways are listed once and owed wherever one of its cases can reach them, a `c.todo` there leaves each of its cases pending, and a `$default` beside cases that decide every case is refused. An input case cannot be named `$default`. [`examples/expense-report/`](examples/expense-report/) writes three behaviors over one five-state model both ways.

## One reducer for runtime and exhaustive checking

For a finite command domain, `machine` uses one expression for both runtime state updates and exhaustive reachability checking. Commands emitted by a transition run through that same reducer in order. The returned state is yours to persist wherever you choose. Import the execution API from `@toiroakr/chisel/runtime`; put verification properties in a separate module importing `@toiroakr/chisel/verification`. This keeps invariant definitions, model checking, TLA+ translation, and the Manyan checker and Lean proofs out of the production import graph. `/runtime` is the method-based runtime (it also exports the behavior runtime described above, with the methods); the previous combined API is available from `/full`.

```ts
import * as c from "@toiroakr/chisel/runtime";

const State = c.int().min(0).max(2);
const Command = c.enum(["go", "finish"] as const);
export const workflow = c.machine("two steps", {
  state: State,
  command: Command,
  initial: [0],
  update: (state, command) => ({
    state: c.choose(state.$lt(2), state.$plus(1), state),
    commands: c.choose(command.$eq("go"), ["finish"], []),
  }),
});

c.runMachine(workflow, 0, "go"); // { state: 2, steps: [go: 0→1, finish: 1→2] }
```

An update keeps the fields it does not name when it spreads the state: `{ state: { ...state, phase: "paid" } }` is read as the update that lists every other field of the state schema (a machine whose state is a sum cannot spread it, since its fields depend on the case). An object the state holds spreads the same way, `{ ...state, inner: { ...state.inner, done: true } }` bringing the fields `inner` declares, and so does a command that is an object. Anything else has no fixed fields to bring, so `c.machine` refuses its spread where it is written rather than let it bring nothing: `Machine deploy spreads state.byName, but it is a record, whose keys are not fixed: …`, and likewise for a list, a sum, a value that may be left out, a field under one of those and a value that is no object. What a builder is handed spreads as well: the case `c.matchValue` settled (`some: doc => ({ ...doc, status: "active" })`, its discriminant included), the value `c.bind` binds, the element and accumulator of `c.map` and `c.fold`, and an element picked with `$at`; one that has no fixed fields is refused alike (`matchValue spreads some.lines, but it is a list, …`). A field the state schema marks optional is read like any other, so the TLA+ translation reports `undetermined` for a state that leaves it out. A condition written where a value is expected is read as the boolean it holds as, so a `boolean` field takes `{ big: state.a.$gte(2) }` without `c.choose(…, true, false)`, wherever in the update it stands, a `c.cond` branch included. The other way round, a `boolean` field given as it stands to `c.not`, `c.and`, `c.or`, `c.implies`, `c.iff` or `c.choose` is the condition that it is true: `c.or(state.paid, state.waived)` is `c.or(state.paid.$eq(true), state.waived.$eq(true))`. The methods of a condition read it the same way: `state.exists.$eq(true).$and(state.owned)`, `….$or(state.waived)`, and `state.steps.$all(step => step.done)` for what `$all` and `$any` hold of each element. `c.ite` and `c.cond` still take conditions only.

A whole list, record, object or sum is compared with `$eq` and `$ne`, with another place or with a value written out: `state.lines.$eq([])`, `state.payload.$eq(command.payload)`, `state.doc.$eq({ is: "none" })`. Two objects are equal when they hold the same fields, in any order. A value that holds a place (`{ ...state.now, count: 1 }`, `[state.now]`) is refused, since the place in it would not be read: compare its parts. A law may answer an expression, `c.matchValue(Doc, state.doc, { none: () => true, some: doc => doc.line.count.$lte(1) })`, whose cases are conditions or booleans as they stand, without `c.choose(…, true, false)`.

An update says that it refuses a command by writing the reason in place of a state: `c.choose(state.status.$eq("open"), { state: { ...state, status: "paid" } }, { refused: "only an open order is paid" })`. The state stays as it was and nothing is performed or emitted, so every check reads it as `{ state }`, but the step `runMachine` and `driveMachine` return carries `refused` with the reason, which a command accepted without changing anything does not. `replayMachine` then holds the code to it: `run` must throw where the machine refuses the command it replays, and may not where the machine takes it. Code that answers a refusal instead of throwing is compared through `answers`, which is handed `refused` (`answers: ({ refused }) => refused === undefined ? { ok: true } : { ok: false, reason: refused }`).

The reason is a text or an expression that answers one, read in the state and the command it refuses: `{ refused: c.concat("a payment that is ", state.status, " is not cancelled") }`. Code that asks before it writes takes `c.decideMachine(machine, state, command)`, which answers `{ accepted: true, state, steps }` or `{ accepted: false, reason }`:

```ts
const decided = c.decideMachine(payment, current, { op: "settle", target });
if (!decided.accepted) throw new Error(decided.reason);
await save(decided.state);
```

It performs nothing, so it throws for a command that performs effects, which `driveMachine` runs.

The state and the command of a machine are the ones its `state` and `command` schemas declare, never what `initial` or `update` happen to write. A field declared `c.enum(["new", "paid"])` is `"new" | "paid"` in the machine's type, in what `runMachine` answers and in the subject `replayMachine` takes, so a service typed by `c.Infer<typeof State>` fits; `{ ...state, status: "paid" }`, `c.choose(…, "paid", "new")`, a `c.cond` between them and an emitted `["finish"]` are read as those values with no `as const`, and a start or an update writing a value the schema does not declare does not compile. An `update`, or a function of `initialFrom.derive`, that names no parameter is the exception: TypeScript reads it before the schemas, so name the parameter even where it is unused (`_state => ({ state: … })`). The whole update may be a choice as well: `c.choose(command.type.$eq("pay"), { state: { ...state, paid: true } }, { effects: [c.effect("ship", { ...state, shipped: true })] })` takes a state in one branch and effects in the other, as `c.cond` and a `c.bind` around either do. A helper that writes one branch of an update returns `c.WrittenUpdate<State, Command>`, the type `update` answers: `const paid = (state: c.TermOf<State>): c.WrittenUpdate<State, Command> => ({ state: { ...state, paid: true } })`. The helper's answer may be wrapped in `c.bind` or `c.matchValue` as it stands. A condition may be written wherever a template holds a boolean, in an update, in what `c.bind` or `model` answers and in a function of `initialFrom.derive`: `{ ...state, late: state.day.$gt(state.due) }` writes whether it holds.

An update that builds its conditions in a loop can join them with `c.and`, `c.or`, `c.not`, `c.implies`, `c.iff` and `c.ite`, which take `true` and `false` as well as a rule and fold them away (`c.and(true, x)` is `x`, `c.or(true, x)` is `true`). Given only rules, `c.and`, `c.or`, `c.not`, `c.implies` and `c.iff` answer a rule, so `clause.always("…", (read, answer) => c.iff(left, right))` needs no cast; with a `true` or `false` on either side the answer may be a boolean, which `clause.always` refuses. `c.choose` with a constant condition answers the branch it picks. A value chosen with `c.choose` or `c.cond` is compared as a place is, with `$eq`, `$ne` and, where its type is ordered, `$lt`, `$lte`, `$gt` and `$gte`: `c.choose(state.lock.$ne("none"), state.lock, state.config).$ne("none")` is the choice between the comparisons of its branches, `(lock != "none" and lock != "none") or (not lock != "none" and config != "none")`, a rule like any other, and a place takes a chosen value on its other side (`state.limit.$gte(chosen)`), as a chosen value takes another. Each branch is a place or a value written there, a branch that is a value settling its comparison at once. A value the model computes (`c.arithmetic`, `c.concat`, a `c.bind`) is no place, so comparing one, or a choice one of whose branches is one, is refused where it is written, saying what to write: `What add answers is a value the model computes, not a place, so it is not compared as it stands: bind it and compare what is bound, c.bind(schema, value, bound => … bound.$eq(…) …)`; so is a choice whose branches would be compared more than 256 times. `c.Chosen<T>` names what such a choice answers. In the package root, where a comparison is `eq(a, b)` of places and values, write the choice between the comparisons, `choose(condition, eq(a, x), eq(b, x))`. A `c.choose` between conditions or booleans is itself a condition, `(c and p) or (not c and q)`, so it may stand where a condition is expected: as the condition of another `c.choose`, or an argument of `c.and`, `c.or`, `c.not`, `c.implies`, `c.iff` and `c.ite` (`c.choose(c.choose(x.$eq(true), y.$eq(true), y.$eq(false)), yes, no)` takes `yes` where `x` and `y` agree). `c.cond` and `c.select` take one as a condition too; the methods of a rule (`$and`, `$or`) do not, so write those with `c.and` and `c.or`. Whatever is no condition is refused where it is written, never held as one that silently fails: `$and`, `$or`, what `$all` and `$any` answer for an element, `refine`, an `ensures` clause and the condition of `c.choose` throw for a boolean, a `c.choose`, `undefined` or any other value (`$and takes a condition, such as $.paid.$eq(true), or a boolean field as it stands, not true: c.and, c.or and c.not also take a boolean and a choose between conditions`). In the package root a place given as a condition throws when the rule is first held (`$.ok is a place, not a condition: write eq(place, true)`). A branch that is neither a condition nor a boolean is refused where it is written, a place of the input among them (write `.$eq(true)`), and so is a choose nested so deep that its premise, which stands in both halves of the condition it becomes, would be written more than 256 times. The package root and `/full` read it alike. `c.ite` also chooses between two records of booleans field by field, `c.cond([[when, result], …], otherwise)` answers the result of the first condition that holds. `c.cond` builds a model expression, so to choose among booleans, rules and records of them nested to any depth, such as one record of flags per table, use `c.select([[when, flags], …], otherwise)`, which chooses every field the way a chain of `c.ite` would. A state with one entry per name is declared with `c.fields(["A", "B"], schema)`: the names are kept in the type (`Record<"A" | "B", T>`; a list typed as an array of names, which may hold only some of them, gives optional entries, and a name that a term reads as its operator, such as `$length`, is refused), so `state.tables.A.here` is a typed term, `c.Infer` gives the state of a trace without a hand-written interface, and a list in it is read by a position the state holds with `$at`. Where the entries have different schemas, `c.fields({ [name]: schema, … })` takes a shape whose names are decided at run time, read with `c.at(state, "table", "here")`, which gives a term that compares with a value or another field.

A set of a few known names is `c.set(["read", "write", "admin"])`. Its value is an object with a boolean for each name, so it needs nothing of its own in a check, a TLA+ or Lean translation or JSON, and a machine's start draws every set as often as another. What is asked of the whole set is asked of the schema, which knows the names:

```ts
const Roles = c.set(["read", "write", "admin"]);

Roles.of("read");                                   // { read: true, write: false, admin: false }
Roles.union(state.held, state.asked);               // also intersection and difference: a set, as an update writes one
Roles.where(name => state.role.$eq(name));          // the names a condition holds for
Roles.isSubset(state.held, Roles.of("read", "write")); // also isSame, isEmpty and has(set, "read"): a condition
Roles.every(state.held, name => Roles.has(state.asked, name)); // also some
```

A set is taken from a place of the state, from one of these, or from an object written with a condition for each name. A value the model computes, such as a `c.choose` between sets, is bound with `c.bind` first.

In a separate `workflow.spec.ts` file used by CI:

```ts
import { invariant, specifyMachine, checkMachine } from "@toiroakr/chisel/verification";
import { workflow } from "./workflow.js";

export const specification = specifyMachine(workflow, {
  invariants: [invariant<number>("at most two", state => state.$lte(2))],
});
checkMachine(specification); // { status: "held", states: 3, transitions: 6 }
```

A machine that production runs takes any id and any amount, which no search can list. Declare it over those, once, and let the checks choose the values: `simulateMachine(specification, { runs: 1000 })` (`chisel model-check --simulate --runs 1000`) runs the machine as it is declared and draws each id and amount from

- the constants the update and the laws write, and their neighbours, so a rule that turns at 1,000,000 is run at 999,999, 1,000,000 and 1,000,001;
- a wide range at random;
- the state the command is run in: a value it holds, the sum or difference of two, a whole object it holds, so a payment of exactly what is left is met;
- the place where the machine's answer changes, found by halving the range between two amounts it answers differently, so a limit worked out by a multiplication is met too.

Half the runs leave some commands out, so a list grows that a run of every command would keep short. Sampling proves nothing, so the answer is `broken` or `undetermined`, never `held`, and `report.tried` says what the runs looked at: how often each command was taken and how often it changed nothing, how many different values each field had with the least and the greatest, and the longest each list of the state became. The reason names the commands no run had the machine take. `checkMachine` also reads the constants of the update where it cannot list the commands. For a claim over every value use `proveMachine(specification, { backend: "lean" })`, which reads integers and records as declared and names what it cannot read.

[`examples/order-machine.ts`](examples/order-machine.ts) shows a typed order workflow with `submit`, internal `allocate`, and `receive` commands. [`examples/order-machine.spec.ts`](examples/order-machine.spec.ts) declares its invariant and transition property. `runMachine` returns each intermediate step, while `checkMachine` checks every command from every reachable state. A receipt before issuance or beyond the ordered quantity intentionally leaves the state unchanged; the invariant checks state safety rather than command acceptance.

A list is indexed by a value of the state with `$at`: `state.steps.$at(state.i).done.$eq(true)` reads the element at `i` (a field, `$length()` and the comparisons work on it, in an update, an invariant or a goal), where a constant index, `state.steps[0]`, only names the first one. A machine that walks a list by a position in its state no longer needs one branch per index, and `checkMachine` answers as the machine written with one branch per index does. An index outside the list reads as absent, exactly as a constant index does: a comparison with it holds, and a value written into a required field of the next state fails the schema (an optional field accepts the absent value; `$.flag: Expected a boolean`, so `checkMachine` is `broken` with that reason; `runMachine` throws it). The index operator, `state.steps[state.i]`, cannot be typed (TypeScript takes no object as an index) and now throws `A list is indexed by a term with $at(index)` instead of `Cannot convert object to primitive value`. `$at` is for machines (it is registered by `machine`, `invariant`, `transition` and `requires`); `checkMachineTla` translates it to a sequence selection, `steps[i + 1]`, guarded by `i \in Int /\ 0 <= i /\ i < Len(steps)` so that an index outside the list holds as it does in TypeScript (`proveMachine` can check small exhaustively enumerable domains with Manyan), for a list that is always present whose elements are integers, booleans, strings or enums (or objects with such fields), and answer `undetermined` naming the element otherwise. The Lean proof (`proveMachine(specification, { backend: "lean" })`) reads a list as a `List` and would need an `Option` for an index outside it, so it answers `undetermined`, naming `the element of $.state.steps picked by an index`. See [`docs/array-index.md`](https://github.com/toiroakr/chisel/blob/main/docs/array-index.md).

For a machine whose commands or states are too many to enumerate, `simulateMachine(specification, { runs, steps, seed })` (also `chisel model-check <file> --simulate [--seed N] [--runs N] [--steps N]`; `--seed` alone turns it on) samples random command sequences from the starting states with a seeded random source, checking the invariants, transitions and `requires` after every command, with each effect failing (and, with `crashes`, the process dying) at random with chance `faultRate` (default 0.2). It answers `broken` with the sequence that violated a property, or `undetermined` with a `reason` that starts `sampled N runs, no violation` (and says what cut a run short, such as a limit, when one did), and never `held`, since sampling proves nothing. A walk is long and the violation needs only some of its commands, so `simulateMachine` then shrinks the trace: it drops commands from it one at a time and then two at a time, replaying each candidate from the start state (each command keeps the effect failures and deaths it drew), and keeps a drop when the replay breaks with the same `reason`, not merely the same invariant (a failed effect or a death that causes it is part of the reason). It repeats until nothing more can be dropped. A counter that must stay below 3, walked for 50 commands, reports `["inc", "inc", "inc"]` instead of the twelve commands the walk drew; the report says `shrunk: { from: 12, to: 3 }` (`chisel model-check --simulate` prints `shrunk from 12 to 3 commands`), and has no `shrunk` where the trace could not be cut. `shrink: false` keeps the walk as drawn; `shrinkLimit` (default 10000) caps the replays, and a search it cut off says `exhausted: true`, since a shorter trace may then exist. The shrunk trace is a run the machine can take, but it is the shortest only among those the search tried (a local minimum), not the shortest there is: `checkMachine` finds that one, and its counterexample is never shrunk. Both reports carry `Use seed=<n> to reproduce`: the same seed (default 1) draws the same runs, so the same trace. A machine that declares `reaches` or `terminal` is sampled for them too. A walk that is in a state a goal holds in (the start state, or the state after any step of a command) makes that goal `reached`: the report's `reached` lists each goal with the commands of the walk that got there (the walk's own prefix, not shrunk). Each goal also carries `observedIn`, how many of the `runs` walks entered it in some state (once per walk, however many of its states held), which `--simulate` prints as `entered in N of M runs`; Quint's `--witnesses` reports the same rate. `collect: "reached"` also lists, as `traces`, the trace of every walk that entered the goal (one per walk, not shrunk), so one simulation gives all the runs that reach a goal instead of one run per seed. Each trace is kept in memory, so the cost grows with `runs` times `steps`, and a walk that breaks a property ends the sampling, so only the walks up to it are listed. `seed` may be a string: it is folded into the 32-bit seed (FNV-1a), the same string drawing the same runs, and the report says `Use seed="<text>" to reproduce`. A goal no walk entered is `undetermined`, never `unreached`, and `reached` is absent where the machine declares no goal, so the report is as before. With `terminal`, a walk that is in a state that is not terminal, where no command run with every effect succeeding changes the state, is `broken` with the commands to it (`Stuck in a state that is not terminal: no command changes it`, shrunk like any other counterexample). That is claimed only when every command of the schema was enumerated: where `domainLimit` cut the commands short a command not listed might be the way out, so the state is not called stuck and the reason says so. Use `checkMachine` where the state space is finite and `proveMachine` where it is not; use the simulation to look for a counterexample in either.

`traces: n` (`--traces n`) keeps the first `n` runs that broke nothing, each with its start, commands and steps, in the report's `traces`: inputs for a test of the code the machine describes, as `quint run --n-traces` gives. With `--out-itf <file>` `model-check --simulate` writes them, and the counterexample if there is one, as ITF (`--mbt` adds the command taken), and `toItf(trace, { status: "ok" })` does so from code. Most commands of a large machine are refused in most states, so a run drawn at random is mostly steps that do nothing. `draw: "accepted"` (`--draw accepted`) still checks such a command but does not make it a step: another is drawn in its place, until none is left and the run ends. A command is refused where the update writes `refused`; for a machine that writes none, it is one that runs no effect and leaves the state as it was.

`requires` in `specifyMachine` states, per command, the states and commands in which the command is meant to change the state (`requires: { allocate: order => order.phase.$eq("approved") }`). `checkMachine` is `broken` when a step changes the state although its precondition is false, or leaves the state unchanged although it holds, and the counterexample is the shortest command sequence that reaches such a step. A command without an entry is not held to one. It is a law about the model, in both directions; to say only that the code under `replayMachine` may refuse a command somewhere, give that check `mayThrow` instead.

`checkMachine` draws each command field from its domain's borders and constants; where that domain is too wide to list (an `int` from 0 to 1e9), it also draws the numbers the machine's invariants, transitions, preconditions and goals compare with, and each such number's distance from a number a start state holds (the value minus it, the value plus it, and it minus the value), at most an eighth of `domainLimit` of them and only where the plain domain is not already exhaustive, so one command can carry the state to a value a law names (`x != 123456789` is broken by the single command `123456789` from a start of 0, and by `123455789` from a start of 1000). A violation found this way is a run of the machine as written. A violation that needs several commands to add up to the value, or a value no law names, is still not drawn, and the search answers `undetermined`, never `held`.

`terminal` in `specifyMachine` (`terminal: order => order.phase.$eq("closed")`) names the states the machine may rest in. With it, `checkMachine` reports as `broken` a reachable state that is not terminal and in which no command changes the state, with the shortest commands to it: an order that can be `approved` but has no `cancel` from `approved` is stuck there, and adding `cancel` makes the machine `held`. A command changes the state when the run in which every effect succeeds ends in another state (a run with a failed effect or a dying process is a fault, not a way out); the state is judged as it settles, after the commands a command emits. A stuck state is reported only when every command was enumerated and every run read to the end; a cut-off search (`domainLimit`, `maxCommands`, `maxOutcomes`, `maxDepth`, `maxStates`) is `undetermined`, never `held`. Without `terminal` nothing changes. It belongs to `checkMachine` only: `checkMachineTla` throws, because TLC's deadlock check cannot say it (the translated `Next` can always repeat the state, so `CHECK_DEADLOCK TRUE` on a machine with a stuck state reports no error), and `--engine tla` refuses it, as it does `reaches`; `simulateMachine` (`--simulate`) samples it, see above.

`liveness` in `specifyMachine` states that something eventually happens (`leadsTo` comes from `@toiroakr/chisel/verification`, and takes the state type as `reach` does): `liveness: [leadsTo<{ phase: "submitted" | "paid" }>("a submitted order is paid", order => order.phase.$eq("submitted"), order => order.phase.$eq("paid"))]` says that whenever the premise holds, the conclusion holds then or later. Invariants cannot say it, since a retry loop after a failed effect breaks none of them. `checkMachine` looks, in the graph of the settled states it explored, for a lasso: the commands to a state where the premise holds and the conclusion does not, then commands that repeat forever without the conclusion holding. It reports `broken` with that as the counterexample, whose `loop` is the index of the command where the repeated part begins and whose `reason` says that the repeated commands leave the state as it is where that is so (a command nobody is made to run, or an effect that keeps failing). Without a fairness assumption such a run always exists, as in Quint, where `leadsTo` on a retry example is violated by `State 2: Stuttering`, so `fair: ["retry"]` names the commands (by tag) that a run may not put off forever: a run in which a fair command could change the state with every effect succeeding in each state of the repeated part, and never does, is not a counterexample. The retry of a charge that can fail forever is `broken` without `fair` and `held` with it; an order that can also be cancelled while submitted stays `broken` however `fair` is stated, because `cancel` leads away from `paid`. `strongFair: ["fire"]` states strong fairness: a command that is enabled again and again, even if it is disabled in between, must run again and again. A gate that a lamp toggling on and off keeps from firing (`fire` works only while the lamp is on) is `broken` under `fair: ["toggle", "fire"]`, since the run that toggles forever disables `fire` in every other state, and `held` under `fair: ["toggle"], strongFair: ["fire"]`. `orKeep` is not offered. Only settled states are read (after the commands a command emits), as for `terminal`. A search cut off by `maxStates`, `maxDepth`, `maxCommands`, `maxOutcomes` or `domainLimit` that found no lasso is `undetermined`, never `held`; a lasso found in the explored part is real and is reported, except that where `domainLimit` cut the command enumeration short only `always` is still checked (a finite run is real whatever commands were left out), and `leadsTo`, `eventually` and `infinitelyOften` are `undetermined`. Three more formulas take one predicate each and are read on the same graph of settled states: `always("at most 3", n => n.$lte(3))` holds in every settled state, and breaks with the commands to the first state that does not hold it (a finite run, so the counterexample has no `loop`); `eventually("reaches 3", n => n.$eq(3))` holds when every run from an initial state reaches a state that holds it, and breaks with a lasso that stays where it does not (a stuttering run is one, so it needs `fair`); `infinitelyOften("the lamp is on", s => s.on.$eq(true))` holds when every run from an initial state holds it again and again, and breaks with a lasso whose repeated part never holds it, the commands before it free to pass through states that do. When a lasso exists only because nothing makes a command run, the `reason` names the declaration that removes it: `it holds if retry is declared in fair (weak fairness)`, or `... in strongFair (strong fairness), weak fairness is not enough` where only strong fairness does. `always` reads only the settled states, so it differs from `invariant`, which is held on every state a command passes through. `checkMachineTla` and `simulateMachine` refuse a machine that declares `liveness` (any of the four formulas), and `model-check` refuses `--engine tla` and `--simulate` while a liveness property is still selected (`--only` / `--except` that leave only invariants, transitions or goals pass the machine on without it): the TLA+ translation runs the commands a command emits as steps of their own, so a state predicate there is also read between a command and the commands it emits (a machine whose `a` sets `n` to 1 and emits `b`, which sets 2, is `broken` for the invariant `n != 1` in `checkMachineTla`, while `leadsTo(n == 1, n == 0)` is `held` in `checkMachine`, which reads only the settled `n = 2`), so a temporal property over that graph would answer a different question. `proveMachine` does not read it either.

`checkMachine` ends at the first violation it finds, which is a shortest one, so a second broken law shows only once the first is fixed. `checkMachine(specification, { counterexamples: "each law" })` goes on instead, through the states that broke a law, and lists in `report.counterexamples` the shortest run that breaks each law: each invariant, each transition law, each half of each command's precondition (`changed the state although its precondition was false`, `left the state unchanged although its precondition held`), the terminal states, each liveness formula, and each command the machine itself fails on. `counterexamples: "each state"` lists the shortest run to each state that breaks a law (for a transition law or a precondition, each step that does), so every kind of breaking state is read off one search, where the alternative was to weaken the invariant by the state just found and check again. `report.counterexample` is the first of them, in the order the search met them. `maxCounterexamples` (default 100) bounds the list: where a run was found that the list has no room for, the search stops and `reason` says `Reached maxCounterexamples (100); the search stopped there`. The states and transitions counted are those of the whole search, a run listed later may pass through a state that already broke another law, the starts are searched in one queue (no start groups, so `chisel model-check --jobs` gains nothing), and a machine that holds answers the same report with or without the option. `chisel model-check <file> --counterexamples each-law` (or `each-state`, with `--max-counterexamples N`) prints each. The multi-counterexample CLI modes are not supported for specifications declaring interleavings; with either multi-counterexample mode, sampled starts are searched in one queue with a global counterexample and state budget. Without collection, each sampled start is searched separately with its own search limits.

`checkMachine(specification, { where: ({ state, command }) => boolean })` searches some of the steps only: a step it answers `false` for is left out, and so is every state only such steps lead to, as `replayMachine` reads its `where`. `where: ({ command }) => command.type === "deploy"` with `terminal` asks whether a state is ever left by `deploy` alone (`Stuck in a state that is not terminal: no command that where leaves in changes it`), with no second machine over a smaller command schema, and `where: ({ state, command }) => !(state.b && command.type === "setC")` leaves one known violation out so the rest is checked. The laws are held over the steps left in, and `report.leftOut` counts the others, so `held` says nothing of them. An unfound `reaches` goal is `undetermined` when `where` actually excluded a step; if it excluded none and the exhaustive search ended, the goal is `unreached`. It is not used with `mutate`, `mutants`, `slice` or a declared `symmetry`, and it has no CLI flag, being a function.

`chisel docs <file>` writes Markdown for each machine specification the file exports (`--name` picks one): the state as a table of fields with their type, the values they allow (an enum's values with their `labels`, the bounds of the field's own refinements, and those written on an object or sum) and their `describe` text, the initial states (at most 50, the first ones, then a line with how many it left out and the total, since a machine may list hundreds of thousands), each command with its fields and its `requires` precondition, then the invariants, transitions, goals and liveness properties of the specification by name with their conditions and `description`/`authority`/`limits` notes, the terminal condition, and the names of the commands declared fair or strongly fair (names only). It reads only what the declarations already hold, adds no field to a specification, lists nothing the machine does not declare, and a condition that is a model expression rather than a rule is not printed. It is a CLI command and is not part of the library entries; `test/fixtures/order-machine.docs.md` is the page for `examples/order-machine.spec.ts`, and a test compares the output with it. (`chisel doc` is a different command: it explains a diagnostic code.)

`columns` in `specifyMachine` (`columns: ["phase"]`) names the state fields that tell the rows of a table apart. Then `checkMachine` adds `matrix` to its report: for each value of the columns reached and each command, whether the command `changes` the state (`always`, `sometimes` or `never`, over every reachable state that shares those column values) and, where `requires` has an entry, whether its `precondition` holds. `model-check` prints it, and `--json` carries it. For the order workflow, `receive` with one unit in `phase=issued` reads `changes sometimes, precondition sometimes`, since it takes effect only while the ordered quantity has room. A cell no run reached, such as one cut off by `maxCommands`, reads `unknown` rather than `never`. The table lists each command as it is invoked from a state, so a state that exists only between a command and the commands it emits (`approved` in the order workflow) has no row; the precondition of an emitted command is still checked at every step. A `sometimes` that you expected to be `always` or `never` is a row to read. Columns are always chosen by you: a state field with many values (a counter, an id) would give one row per value.

A command that writes to something outside the machine returns `effects` instead of `state`. Each `c.effect(name, stateAfter)` names a write and the state the machine is in once it has succeeded; the state after the command is the one after the last effect, and with no effects the state is unchanged. The expression stays pure: the effect only says what the state would be.

```ts
update: (state, command) => ({
  effects: [
    c.effect("writeLabel", { ...state, label: "in-progress" }),
    c.effect("runScript", { ...state, migrated: true }),
    c.effect("writeLabel", { ...state, label: "checkpoint" }),
  ],
}),
```

`checkMachine` explores both outcomes of every effect. A failed effect stops the command, drops the commands it would have emitted and leaves the state as it was before that effect, so the writes before it stay. Where a failure should leave something else, write it: `c.effect("runScript", after, { failure: state })` rolls the whole command back. Invariants, transition properties and preconditions are held on every outcome, the states a failure leaves are reachable states from which every command is explored (so an invariant such as "a half-finished deploy always has a label `resolve` accepts" is held there too), and a counterexample names the effect that failed (`... failed after runScript failed`). These properties are held on the state each outcome ends in, not on the state between two effects of one command that went on to fail (see `crashes` below), and the checker does not say whether a sequence of commands eventually converges. A command that stopped at a failed effect may have written nothing yet, so a precondition that held is not held against it for leaving the state unchanged. `runMachine(machine, state, command, { fails: effect => effect.name === "runScript" })` follows the machine with the effects you say failed, and each step lists what `performed`; `chisel run-machine ... --fail runScript` does the same. `maxOutcomes` bounds the outcomes explored for one command (default 1000). The TLA+ translation makes each effect a choice between its success and its failure, and `--engine tla` and `prove-machine` read effects the same way.

A process can also die between two effects, and then no failure handling runs. `specifyMachine(machine, { crashes: true })` makes `checkMachine` explore a death before the first effect of each command and after each effect. The state the death leaves is a reachable state from which every command is explored, a death skips the failure handling (a `failure` state names what a failed effect leaves, not what a death leaves, so the writes of the effects already done stay), a death after the last effect loses the commands the command would have emitted, and the commands still queued behind it die with the process, so the state a death leaves is where the next command starts. Take a checkout that reserves stock and then charges the customer, each effect rolling the whole command back when it fails:

```ts
import * as c from "@toiroakr/chisel/runtime";
import { invariant, specifyMachine, checkMachine } from "@toiroakr/chisel/verification";

const checkout = c.machine("checkout", {
  state: c.object({ reserved: c.boolean(), charged: c.boolean() }),
  command: c.enum(["checkout"]), initial: [{ reserved: false, charged: false }],
  update: state => ({
    effects: [
      c.effect("reserve", { reserved: true, charged: state.charged }, { failure: state }),
      c.effect("charge", { reserved: true, charged: true }, { failure: state }),
    ],
  }),
});
const leak = invariant("a reservation is never left unpaid", state => state.reserved.$eq(false).$or(state.charged.$eq(true)));
checkMachine(specifyMachine(checkout, { invariants: [leak] }));                       // held
checkMachine(specifyMachine(checkout, { invariants: [leak], crashes: true }));       // broken: checkout died after effect 1 (reserve)
```

A command without effects has no point to die at, and a command that stopped by dying is held to its precondition as a command that stopped at a failed effect is. `runMachine` takes `dies: point => point.completed === 1` to follow such a run, and `chisel run-machine ... --die-after 1` does the same. In TLA+ a death is one more outcome of the command, so `--engine tla` and `prove-machine` read it too.

`checkMachine(specification, { faults: false })` runs each command only with every effect succeeding and the process alive, as `replayMachine` does with the same option. It answers whether the laws hold while nothing fails, which tells a law the plain logic breaks from one only a failure breaks, with no second machine whose commands are written as one step. The report then holds `faults: false`, since `held` says nothing of a run where an effect fails; without the option the report is as before. `chisel model-check <file> --no-faults` does the same.

`runMachineOutcomes(machine, state, command, { crashes })` (from `@toiroakr/chisel/verification`) lists every way one command can end, as the checks explore them: the run where every effect succeeds first, then each run where an effect failed (and, with `crashes: true`, each where the process died), as `{ result }` with the state and the `steps` saying what each `performed`, or `{ error }` where the machine fails on the command. It is the oracle for a harness of your own: what the code may be left in after a command, whatever failed.

### A machine written with ordinary functions

`@toiroakr/chisel/plain` takes the update and the laws as functions of the values themselves. A condition is `===`, `&&` and `?:`, a value that may be absent is an optional field, and TypeScript narrows both:

```ts
import * as c from "@toiroakr/chisel/runtime";
import { checkMachine } from "@toiroakr/chisel/verification";
import { effect, keep, machine, specify } from "@toiroakr/chisel/plain";
import type { Given, Whole } from "@toiroakr/chisel/plain";

const State = c.object({
  status: c.enum(["open", "paid", "shipped"]),
  count: c.int().min(0).max(3),
  note: c.object({ by: c.enum(["a", "b"]) }).optional(),
});
const Command = c.variants("type", { add: c.object({}), pay: c.object({ by: c.enum(["a", "b"]) }), ship: c.object({}) });

const order = machine("order", {
  state: State, command: Command, initial: [{ status: "open", count: 0 }],
  update: (state, command) => {
    switch (command.type) {
      case "add": return state.status === "open" && state.count < 3 ? { state: { ...state, count: state.count + 1 } } : { refused: "not open, or full" };
      case "pay": return state.status === "open" && state.count > 0 ? { state: { ...state, status: "paid", note: { by: command.by } } } : { state };
      case "ship": return state.status === "paid" ? { effects: [effect("send", { ...state, status: "shipped" })] } : { state };
    }
  },
});
export const specification = specify(order, {
  invariants: { "paid has items": state => state.status === "open" || state.count > 0 },
  transitions: { "never fewer": (before, after) => after.count >= before.count },
  reaches: { "is shipped": state => state.status === "shipped" },
  requires: { pay: state => state.status === "open" && state.count > 0 },
  terminal: state => state.status === "shipped",
});
checkMachine(specification, { faults: false });
```

What `machine` answers is a machine and what `specify` answers a specification, so whatever *runs* one takes it: `runMachine`, `checkMachine`, `simulateMachine`, `replayMachine`, `checkInterleavings` and `chisel model-check`. The functions are never read as they stand, so whatever reads a model does not: `proveMachine` is `undetermined`, the TLA+ translation and `mutate` refuse the machine, `stateSpace` gives no advice about it, and `simulateMachine` cannot draw the constants the update compares with, so a rule that turns at exactly 123,457 is likely missed there. [`terms`](#reading-those-functions-as-terms) reads the source of the functions and gives these back.

A state handed to a function is frozen, a `Date` in it included, so changing it in place throws. An update answers one of `{ state }`, `{ effects }` and `{ refused }`, and two of them together are an error; `simulateMachine` counts a command nothing came of as one the machine did not take. A law answering anything but `true` or `false` (a `&&` that ended in `undefined`) is an error, not a law that holds. The functions must answer the same for the same values: one that reads the clock or a variable that changes makes the check mean nothing. `liveness`, `conditions` and the notes of a law take terms, as in `specifyMachine`; the other options of `specifyMachine` are passed on as they are.

`{ ...state, step }` carries every other field over without a word, so a field an update forgets to clear still type-checks. To have each field accounted for, write the next state from scratch, in a function returning `Whole<State>`: `keep(state, names)` takes over the fields it names, and a field neither kept nor written, an optional one included, does not compile. Give `keep` its names written out or `as const`: a list whose length the type does not tell may name none.

```ts
const paid = (state: Given<c.Infer<typeof State>>, by: "a" | "b"): Whole<Given<c.Infer<typeof State>>> =>
  ({ ...keep(state, ["count"]), status: "paid", note: { by } }); // without `note`, a type error
```

`initialFrom: { schema, where, state }` draws the starts from a schema of their own: `where` says which draws are taken and `state` makes the start of one. `set(names)` is `c.set` whose operations answer at once, `fields(names, schema)` is `c.fields` whose entries may be left out where `schema` is optional, `each(names, name => value)` builds an object with one value for each name, and `same(a, b)` compares two values by what they hold, a field written as `undefined` being one left out, which `===` does not.

The entry reaches the checks, so keep it out of production code; a machine that production runs is written with `/runtime`.

### Reading those functions as terms

`terms(specification)` from `@toiroakr/chisel/lift` reads the source of a machine written with `/plain` and answers the same specification written with terms, which the proofs, the TLA+ translation and the simulation's choice of constants read. The source comes from a plugin of Vite, so run it in Vitest:

```ts
// vitest.config.ts
import { source } from "@toiroakr/chisel/source";
export default defineConfig({ plugins: [source()] });
```

```ts
import { mutants, terms } from "@toiroakr/chisel/lift";

const { specification: read, assumes } = terms(specification);
await proveMachine(read, { backend: "lean" }); // every obligation of the order above is proved
simulateMachine(read, { runs: 1000 }); // draws the constants the update compares with

for (const { description, specification: changed } of mutants(specification)) {
  if (checkMachine(changed).status !== "broken") console.log(`no law notices: ${description}`);
  // order.ts:12: > becomes >= in `state.count > 0`
}
```

The plugin notes the functions of every file that imports `/plain`; a file of helpers the machine calls is named in `source({ include: ["helpers.ts"] })`. The functions run as they were written. Write `update` and the laws as functions (`update: (state, command) => …`): one written as a method (`update(state, command) { … }`) cannot be noted, and `terms` says so.

`terms` follows each function over a state that stands for any state, taking both sides of a condition that turns on it. Constants, helpers, tables and lists of the program are what the program holds, so `if`, `switch`, `?.`, `??`, destructuring, spreads, `for … of` over a written list and the callbacks of `map`, `some`, `every`, `find` and `reduce` are read. Of a list the state holds, `map`, `filter`, `flatMap`, `find`, `findIndex`, `reduce` with what it begins from, `some`, `every`, `concat` and a spread anywhere in a list are read too, as a `map` or a `fold` bound where it is read; `slice`, `sort` and the like are not, nor is a callback that is handed the whole list, a text put together in a walk of texts that are not plain ASCII, or an accumulator begun from `Infinity`. `checkMachine`, `simulateMachine` and `mutants` take such a walk; Lean and the TLA+ translation refuse most laws that hold one. A sum inside a walk that passes the exact whole numbers stops the terms with an error, and no assumption says so. What it does not read it refuses, saying the file and the line, and never guesses: a variable or a list changed in place, a loop (`for … of`) over a list the state holds, an error thrown while such a list is walked or for what the walk answers, a comparison of a product of two values of the state, a regular expression, the length of a text, `===` between two objects (write `same`), and a function whose source it does not see, given a value of the state. Before it answers, it runs what it read beside the functions, on the steps of 200 drawn runs and on 500 states drawn from the schema whether a run reaches them or not, and throws where the two differ, or where a function throws and `assumes` does not say so; that guards against a mistake of the reader and proves nothing.

Two things the terms do not say: an error a function throws, and a sum that passes the whole numbers JavaScript adds exactly (`state.count + 1` of a count with no upper bound), which a rule adds without rounding. `assumes` lists the conditions under which neither happens (`{ in, holds, condition }`, by the function and as text), and what is proved or checked of the terms holds where they do. `checkMachine` on the specification as written still stops at such an error.

`mutants` makes one mistake at a time in the source of the update and the helpers it calls (an operator exchanged, a condition negated, a constant moved by one) and words it by its line. A mutant may throw where the model does not, which its terms do not say either: `assumes` of the mutant holds the conditions for that, so one that no law notices and that assumes something may be caught by an error. Each backend reads of these terms what it reads of a machine written with terms, so `checkMachineTla` still refuses `terminal`, and a rule on an optional field inside another one may be beyond Lean. Use `mutants` in place of `mutate`, which on the terms counts one mistake of the source many times.

### Saying why a law exists and what it does not claim

An invariant has a name and an expression; a later change that breaks it cannot tell which decision it protects. `invariant`, `transition` and `reach` take a last argument `{ description, authority, limits }`, three optional non-empty strings: what the law says in words, the decision or contract that established the law, and what it does not claim.

```ts
import { invariant } from "@toiroakr/chisel/verification";

type Order = { ordered: number; received: number };
const cap = invariant<Order>("cannot receive more than ordered", order => order.received.$lte(order.ordered), {
  authority: "ADR-12: the supplier contract caps a delivery at the order",
  limits: "says nothing about returns or about stock held elsewhere",
});
```

Nothing checks them, and they change no verdict. When the law is broken, `checkMachine`, `simulateMachine` (`--simulate`) and `explore` put `description`, `authority` and `limits` on the `counterexample` beside its `reason` (and on a `reach` goal's entry in `reached`, whatever its status); `model-check` prints them as `description: …`, `authority: …` and `limits: …` lines under the counterexample or the goal, and `--json` carries these fields. A law declared without them reports exactly as before: the fields are absent, not empty. The `--engine tla` report carries them on a `reach` goal's entry in `reached`; it reads them nowhere else.

### Counterexamples as ITF traces

`toItf(counterexample, { vars?, source?, description?, status?, schema?, sets?, mbt? })` (from `@toiroakr/chisel/verification`) writes the counterexample of `checkMachine` as an [Informal Systems Trace Format](https://apalache-mc.org/docs/adr/015adr-trace.html) document, which Quint, Apalache and the trace viewers read. `#meta.format` is `"ITF"` and `#meta.status` is the status the run had: `status: "ok"` for a run that held and `"violation"` for a counterexample (by default `"violation"` when the trace holds a `reason` or a loop, as `checkMachine` writes it, and `"ok"` otherwise; `fromItf` returns it as `status`); `vars` lists the state fields (every field any state holds, sorted, by default; a state that is no object is the one variable `state`); `states` holds the start state and the state after each step, so it has one more entry than the trace has steps, each with its `#meta.index`. Tags follow what Quint 0.35.0 writes: an integer (a `number` that is a safe integer, or a `bigint`) is `{"#bigint": "1"}`, a list is a JSON array, a record a JSON object, strings and booleans are as they are, and a field left out stays out. With `schema` (the machine's state schema; `chisel model-check --out-itf` passes it) the forms of Quint's tooling are written: a `record` is `{"#map": [[key, value], …]}` and a `variants` value is `{"tag": <case>, "value": <its other fields>}` (`{"#tup": []}` when it has none), and a variable named in `sets` (a list with no repeated element, since a chisel schema has no set) is `{"#set": […]}`. `mbt::actionTaken` is a string as it is and the fields of `mbt::nondetPicks` are written as Quint's `Some(value)`. `fromItf(text, { schema?, commandSchema?, integers? })` (`schema` applies to the fields of an object state, or to the `state` variable of one that is no object; `commandSchema` reads the sums among the fields of `mbt::nondetPicks`) reads such a document back to states: `#map` as a record (a key that is not a string throws, since a chisel record has string keys), `#set` and `#tup` as lists, `{ tag, value }` as the sum's case where `schema` says the place holds a sum (without it the pair stays a record of `tag` and `value`), and `mbt::nondetPicks` as the command's fields (`Some(x)` is `x`, `None` leaves the field out); any other tag, such as `#unserializable`, throws naming the place. Integers read as numbers where they are safe, as bigints otherwise, or all as bigints with `{ integers: "bigint" }`.

ADR-015 has no tag for these values, so `toItf` throws a `SpecificationError` naming the place, instead of writing something close: a decimal (written as a string it would read back as text), a number that is not a safe integer (including `-0`), `null`, a temporal value, any class instance, `undefined` inside a list, and a field whose name starts with `#` (ITF reads it as a tag). A state field that `vars` leaves out throws too, so no field is lost without notice, and so does a name in `vars` that no state holds.

`chisel model-check <file> --out-itf <file>` writes the counterexample of every machine the chisel engine found broken (and of its interleavings; a lasso, which `eventually`, `infinitelyOften` and `leadsTo` give, is written with `"loop"`, see below): to the file given when exactly one is broken, otherwise with a counter and the machine name before the extension (`out.0.order_fulfillment.json` for `--out-itf out.json`). With `--engine tla` the TLC counterexample, which is text, is replayed through the native evaluator to get typed states (`itfTraceOfTla(specification, report.trace)`, from `@toiroakr/chisel/verification`): the replay must reproduce the printed state and pending queue. When the machine declares preconditions, the trace includes `last` after each step. Replay also matches that full command, including its arguments, because several commands may give the same state. An older trace without `last` is refused if the command is ambiguous on such a machine. If a step is not reproduced the command fails with `--out-itf: <machine>: At step N, TLC printed state … which the native evaluator does not reproduce …; nothing was written`, since that is a fault of the translation, and no file is written. `mbt: { command }` (the machine's command schema) writes `mbt::actionTaken` and `mbt::nondetPicks` into every state, each step's command read through that schema (a sum's tag must be one of its cases and its picks are written in the forms the schema gives). With the chisel engine, `--mbt` writes the same two variables (`toItf(trace, { mbt: { command: machine.command } })`: `init` and no picks for the first state, then each step's command named by its tag, or by itself when it is a string, with the other fields as picks; a step with no command, a state that is no object or a command that cannot be named throws, and so does an interleavings counterexample, whose steps are not whole commands), so a Quint model-based-testing driver can follow the trace. Each state after a command, when it is an object, also carries `mbt::actionTaken` (the command's tag, or the command itself for an enum) and `mbt::nondetPicks` (its other fields), which `replayMachine(…, { traces })` reads the command from. As with the chisel engine, a command that emits others is several steps, and `replayMachine` reads each state of a trace as the end of one external command. Not written, with the same kind of message: a machine with effects (the TLC step does not name which outcome it took), and an interleavings check (the TLA+ report holds no trace for it).

A lasso counterexample (from `eventually`, `infinitelyOften` or `leadsTo`: commands that repeat forever) is written with ADR-015's optional `loop`, the index in `states` of the state where the repetition begins; the last state is that state again. `checkMachine` gives it as `counterexample.loopState` (`counterexample.loop` counts commands, which differs from the state index where a command emits others and so takes more than one step), and `toItf` writes it as `loop`; `fromItf(text).loop` reads it back. An `always` violation is finite and has no `loop`; finite counterexamples are written exactly as before, and `toItf` refuses a `loopState` whose state is not the last state.

### Writing a scenario

`scenario(machine, start)` from `@toiroakr/chisel/verification` runs commands one after another and holds the state after a command to a condition written as an invariant, as Quint writes `init.then(up).then(up).expect(n == 2)`:

```ts
type Order = { phase: "draft" | "issued"; ordered: number; received: number };

scenario(order, { phase: "draft", ordered: 2, received: 0 })
  .then({ type: "submit" })
  .expect<Order>("the order is issued", order => order.phase.$eq("issued"))
  .then({ type: "receive", units: 2 })
  .expect<Order>("everything is received", order => order.received.$eq(order.ordered))
  .run(); // { state, steps }
```

`then` takes `runMachine`'s `fails` and `dies` as a second argument. A broken expectation throws `ScenarioFailure` with the steps run so far and a message such as `Scenario expectation "two units are received" failed after command 2 {"type":"receive","units":1}: state {...}`; a command the machine refuses fails the same way, naming its place in the scenario. `chisel repl` is the interactive counterpart.

### Running a machine in production

`runMachine` only follows the machine; `driveMachine` runs it. The transition that `checkMachine`, `model-check` and `prove-machine` read decides each next effect, and the `perform` you pass makes the outside world reach the state the effect names, so production code holds no second copy of the order of the steps or of what a failure leaves:

```ts
const { state, failures } = await c.driveMachine(order, current, { type: "submit" }, {
  perform: async effect => { await reconcile(effect.before, effect.after); },
});
```

`perform` gets the effect's name, its index and command, the state before it and the state it is to leave. When it returns, the effect succeeded; when it throws or rejects, the effect failed, and the command ends in the effect's failure state and drops the commands it would have emitted, exactly the outcome `checkMachine` explored. The error is listed in `failures` instead of thrown. `perform` may return `{ commands }`: what it observed, run as commands after those the transition emitted. Every command of the domain is explored in every reachable state, so these are checked like any other. A transition still cannot call a dependency; what reaches outside the machine is an effect.

Two runs of one flow can also work on the same state at once. `checkInterleavings(specification, { copies: [commandA, commandB] })` runs one copy per command against a single shared state. A copy reads the state when it starts a command, then performs that command's effects one step at a time, and every order in which the steps of the copies interleave is explored. An effect writes only the fields it changes from what its copy last saw (or the fields `writes: ["stock", "a"]` names, which must be fields of the state) onto the state as it is by then, so a write computed from a stale read overwrites what another copy wrote since, and `c.effect(name, after, { ifUnchanged: true })` applies only if nothing was written since the copy read the state, otherwise the copy ends `refused` with the shared state unchanged. Take two customers buying the last unit of a stock, each copy reading the stock and then writing it with its own flag:

```ts
const shop = c.machine("shop", {
  state: c.object({ stock: c.int().min(0).max(1), a: c.boolean(), b: c.boolean() }),
  command: c.variants("type", { buy: c.object({ customer: c.enum(["a", "b"]) }) }),
  initial: [{ stock: 1, a: false, b: false }],
  update: (state, command) => ({
    effects: c.choose(state.stock.$gte(1), [
      c.effect("take", {
        stock: state.stock.$minus(1),
        a: c.choose(command.customer.$eq("a"), true, state.a),
        b: c.choose(command.customer.$eq("b"), true, state.b),
      }, { ifUnchanged: true }),                                 // drop the option to see the lost update
    ], []),
  }),
});
const once = invariant("the last unit is sold once", state => state.a.$eq(false).$or(state.b.$eq(false)));
const specification = specifyMachine(shop, { invariants: [once] });
checkInterleavings(specification, { copies: [{ type: "buy", customer: "a" }, { type: "buy", customer: "b" }] });
// held; terminals: finished/refused, refused/finished, and the sequential finished/finished
```

Without `ifUnchanged` both copies read a stock of 1 and both write, the report is `broken`, and the counterexample lists the order of the steps (`read`, `read`, `write`, `write`, each with its `copy`). The report's `terminals` list how each copy ended and the state left, so a claim such as "one copy always ends refused when they overlap" can be read off it. A command that declares a state instead of effects reads and writes in one step. `maxCopies` (default 2) and `maxStates` keep the search bounded and leave the result `undetermined` when exceeded.

Pass `{ copies, faults: true }` to `checkInterleavings` or `checkInterleavingsTla` to explore faults.
The default explores successful execution and guard refusals only. For the CLI, declare
`interleavings: { copies, faults: true }` in `specifyMachine`. The CLI checks it as `<name> (interleavings)`.
Optional `starts` and `maxCopies` apply to both engines.

- `failed` ends the command, skips its emissions and keeps already queued siblings. A declared `failure` replaces
  the entire shared state and counts as a write even if equal. Without one, concurrent writes survive unchanged.
- `crashed` stops that copy before an effect. `writeCrash` commits the final patch and stops before delivering
  new commands. Both clear just that copy's queue and leave its terminal status `crashed`.
- A stale `ifUnchanged` allows refusal or a crash before the effect. It blocks both success and recovery.
  A write followed by a return to the original value still invalidates the read.

Use `external: [{ before, after }]` on either checker or the CLI's `interleavings` declaration to
include optional atomic writes from outside the copies. Each pair is enabled whenever the entire
shared state matches `before`. It replaces the state with `after` and invalidates all earlier reads,
including when the values are equal. External events can repeat without consuming a command budget.
They can also occur before the first read and after every copy has stopped. The terminal list includes
the states reached by these later writes. Native counterexamples identify each outside step by
`action: "external"` and the zero-based `index` of the pair. No copy or command owns it.

`checkInterleavingsTla` (also `chisel model-check --engine tla`) checks the same invariants and transitions
on enumerable object states. It reports no terminals. It compares the generated scheduler and reachable
configuration graph against the native explorer, including states reached by concurrent patches.
When the commands fit within `domainLimit` it also compares individual steps and laws. With a larger command
domain it checks the graph for the specified copies and their emitted commands. A disagreement yields
`mismatch`. An incomplete graph comparison or exceeding `maxCommands` prevents a `held` result.
The separate comparison of state and command pairs may sample pairs within `validationLimit`.
A custom `validate` replaces the built-in comparison.

### Proving safety for any finite number of copies

Use the `shop` and `once` above to prove the sale flags for A and B are never both true, even while commands are in flight.

```ts
import * as verification from "@toiroakr/chisel/verification";

const safety = await verification.proveInterleavingSafety(shop, [once]);
if (safety.status === "proved") console.log(safety.region);
else console.log(safety.reason);
```

Lean checks that every listed start and every permitted write stays inside `region`, and that every state there
satisfies all the supplied invariants. The theorem covers every finite prefix for any number of copies, without
fairness or a termination assumption. In this example the region contains the initial state and the two possible
single-buyer states. The flags cannot count repeated sales to the same buyer. Removing `ifUnchanged` lets a stale write combine both sales and returns `undetermined`.

For successful effects, Lean also checks both directions of the translation. Fix a listed start and any finite list
of copies. The source and translated Lean models admit the same sequences of copy choices and actions, including
maximal schedules and weakly fair timelines. Each translated prefix replays from that start, even when commands
keep emitting new commands. This says which schedules are possible. It does not guarantee that they finish.

For failures and crashes, the same certificate proves replay equivalence when copies take turns running
**whole commands**. Each command follows `runMachine` semantics. A failed effect drops that command's emissions
but keeps its pending siblings. A crash drops the entire queue of that copy, even if its last write succeeded.
The models agree on the state, queues and outcome history after any finite sequence of these choices.
The certificate also proves replay equivalence with switches **between effects**, using the `faults: true`
semantics above. The models agree on the original reads, write version, remaining queues and moves for each
finite prefix. They admit the same maximal schedules and weakly fair timelines. Fairness applies to copies,
so it guarantees neither successful effects nor delivery after a crash.

The invariant check includes interruptions between atomic writes, retries from committed states, whole effect results,
declared failure states and partial writes. Include any other shared-state writes as explicit `external` pairs.
Lean allows each listed write whenever the current state equals its `before` value. It compares replay
with these events mixed into fault schedules, including weak fairness for copies. Each external write
invalidates earlier reads even when `after` equals `before`. No external event is required to occur.
For example, the following restock after a sale to A allows another sale to B and prevents the proof.
Pass the same pairs to the native checker to see the sequence that violates the invariant.

```ts
const external = [{
  before: { stock: 0, a: true, b: false },
  after: { stock: 1, a: true, b: false },
}];
await verification.proveInterleavingSafety(shop, [once], { external });
verification.checkInterleavings(specification, {
  copies: [{ type: "buy", customer: "a" }, { type: "buy", customer: "b" }],
  external,
});
```

The default environment makes no extra writes. A guarded commit assumes an intervening change invalidates the read.
A crash preserves the last committed state. Effects outside the model, torn writes and an implementation's adherence
to these assumptions require separate checks. The region can include unreachable states, so `undetermined` is
inconclusive. Use `checkInterleavings` to look for a concrete counterexample.

Use the version in [lean/lean-toolchain](lean/lean-toolchain) and small exhaustive domains (`domainLimit` defaults to 32 per domain). Use nonempty
flat state records with all fields present in every state, and flat record commands. Fields may hold
booleans, strings, null or safe integers. A command field that preserves `-0` cannot be encoded safely because
`-0` and `0` can cause different writes. The check also rejects negative zero in states or schema-generated starts.
The compiler accepts scalar comparisons, logical
combinations, integer linear terms, choices, addition, subtraction, multiplication, effect lists with static write keys
and guards, and lists of literal emitted commands. Choices can select whole plans or individual effects,
with up to 1,024 expanded plans. Unsupported syntax, disagreement with TypeScript, or an incomplete
proof returns `undetermined`. The [proof boundary](lean/TRUSTED.md) describes the remaining assumptions.

The native explorer distinguishes `0` and `-0` in starts, in-flight copies and terminal states. A write from
`-0` to `0` counts as a change. The TLA+ translation refuses a start containing `-0` because its integers cannot
represent this distinction.

### Proving completion for any finite number of copies

`proveInterleavingCompletion` takes a machine and generates a standalone Lean proof. For each listed start and every finite
list of commands from the returned domain, it proves a weakly fair schedule exists and every weakly fair schedule finishes
all copies. Weak fairness requires a continuously enabled copy to eventually run. It places no deadline on a write.

```ts
import * as c from "@toiroakr/chisel/full";
import { proveInterleavingCompletion } from "@toiroakr/chisel/verification";

const mark = c.machine("mark", {
  state: c.object({ marked: c.boolean() }),
  command: c.object({}),
  initial: [{ marked: false }],
  update: () => ({ effects: [c.effect<{ marked: boolean }>("mark", { marked: true })] }),
});
const proof = await proveInterleavingCompletion(mark, { maxCommands: 1 });
if (proof.status === "proved") console.log(proof.axioms);
else console.log(proof.reason);
```

Use the version in [lean/lean-toolchain](lean/lean-toolchain) on PATH, `CHISEL_LEAN` or the `lean` option. Save `proof.source` when present to recheck with
`lean Proof.lean` without a project. With `allowRefusal: true`, a copy may also terminate by explicitly refusing a stale guarded write.
The default rejects guarded plans. As with `checkInterleavings`, effects succeed unless refused. Crashes, external effects and
application invariants are outside this theorem. Keep checking the laws separately.

This API targets small finite models. It enumerates both domains (`domainLimit` defaults to 32), evaluates every state and
command pair and calculates a per-copy budget for emitted commands (`maxCommands` defaults to 1000). States must be nonempty
plain records with fixed fields holding booleans, strings, null or safe integers. Use the enumerated commands returned in
`proof.commands`. Commands receive distinct IDs for `0` and `-0` when their parser preserves both, including
inside records and arrays. A start, state update or effect result containing `-0` returns `undetermined` because
Lean integers have one zero. A command can choose a direct update, an empty plan or a list of effects
with different guards and write selections based on the state at command start. For the shop above,
`await proveInterleavingCompletion(shop, { maxCommands: 1, allowRefusal: true })` checks completion even when stock
determines the plan length. It leaves the single-sale invariant to the separate check.

A command can emit itself if the remaining work decreases. For example, decrementing a counter from three and emitting
the same command until it reads zero takes four slots. A cycle outside the set closed under direct updates,
effect results and concurrent patches from all starts does not consume budget. The proof checks that every direct update and concurrent patch
preserves or reduces the work reserved for each waiting command. A reset that restores the counter can prevent a proof,
even when that particular interleaving is unreachable. Unsupported inputs, missing bounds, insufficient budget, missing
Lean or a failed proof return `undetermined`.
The [proof boundary](lean/TRUSTED.md) explains what is checked and what relies on TypeScript.

When the code you ship is an existing implementation, not a machine, the machine you check and the code can drift apart. `replayMachine(machine, subject)` (a specification works too) runs the model's transitions against the code. After the shortest command sequence to every state the machine reaches it replays each command, one command at a time from a `reset`, so the transitions that only come back to a state already seen are run as well, and after every command it reads the code's state back and compares it with the machine's using `deepEqual`. The subject is three functions, with the external parts of the code faked by the caller:

```ts
let store, service;
const subject = {
  reset: state => { store = fakeStore(state); service = new OrderService(store); },
  run: async (command, faults) => {
    for (const fault of faults) store.inject(fault); // e.g. fail the effect `markPaid`, or die after one effect
    await (command.type === "pay" ? service.pay() : service.ship());
  },
  read: () => service.snapshot(),
};
await replayMachine(orderFlow, subject); // { status: "passed", replayed: 6, states: 3 }
```

Where the machine and the code disagree the report is `failed` and `failure` holds the shortest sequence: `steps` with each command, the state the machine expected and the state the code answered, and a `reason` such as `After pay, ship, pay the machine reaches {"status":"shipped",...} but the subject reads {"status":"paid",...}`. The reason writes each command as it was issued, its case and then its fields (`After create, find {"name":""} the machine reaches …`), cut at 120 characters; `steps` holds each command whole. Where the code answers a state the machine's state schema refuses, the step holds what was read as `read`, in place of `actual`, and the reason writes it before what the schema refuses in it: `After go the subject reads a state the machine does not allow, {"phase":"looping","runs":7}: $.phase: Expected one of "idle", "done"; $.runs: Invariant violated: $.runs <= 1`. A throw from `run` is accepted only where the model says the code may refuse: where the `requires` precondition of a command the run executes is false, or where an effect failed or the process died. Any other throw is a disagreement, unless `mayThrow` (below) allows it. A false `requires` changes nothing else: the machine runs its update there as everywhere, and the state the update gives is the one compared, whether or not `run` threw. Code that refuses with no change therefore passes where the update leaves the state as it was, which is what `checkMachine` holds a `requires` to (a command that changes the state where its precondition is false is `broken`), and where the update changes it all the same the reason says so: `After up {"by":0} the machine reaches {"n":1} but the subject reads {"n":0}; the requires precondition of up {"by":0} is false there, yet the machine's update changes the state, and it is the state the update gives that is compared (checkMachine reports such a step as broken)`. An effect the machine fails, or a process death with `crashes: true`, is replayed too, and `faults` lists what to inject for the command (`{ kind: "fails", effect: "markPaid", index: 1, command, step: 0 }` or `{ kind: "dies", after: 1, command, step: 0 }`, where `step` is the place of `command` among the commands the run executed, 0 being the one replayed and the rest the ones it emitted); `faults: false` replays only the runs where every effect succeeds. A throw from `reset` or `read` reaches the caller, since the test harness is broken, not the code. `maxReplays` (default 10000), `maxStates`, `maxCommands`, `maxOutcomes` and `domainLimit` keep it bounded; a limit reached before any disagreement leaves the report `undetermined`, while earlier disagreements keep it `failed` and add the limit reason.

The replay ends at the first disagreement. `replayMachine(machine, subject, { maxFailures: 20 })` goes on and lists up to that many in `report.failures` (`report.failure` is the first), each ending at another step of the machine: a state, a command and its faults. Nothing is replayed through a step the code disagreed at, since the code is then no longer where the model is, so a state is replayed from only where another way leads to it, and `report.unreplayed` counts the states found that no agreeing way led to. What the code does once it has left the model is not explored, as nothing says what it should do there: fix the step, or leave it out, and replay again. A list as long as `maxFailures` means the replay stopped there, and a limit that cut the replay is said in `reason` beside the failures.

`where: ({ state, command }) => boolean` chooses the steps to replay: a step it answers `false` for is left out, and so is every state only such steps lead to. `where: ({ command }) => command.type !== "refund"` replays the machine without one command, and `where: ({ state, command }) => !(state.paid && command.type === "pay")` leaves one known disagreement out, so that the next one shows and the rest is shown to agree. `report.leftOut` counts the steps left out. An unfound `reaches` goal is `undetermined` when at least one step was left out; if `where` excluded none and the exhaustive replay ended, it is `unreached`.

`mayThrow: ({ state, command }) => boolean` says where the code may refuse a command the machine runs: a throw from `run` is accepted where it answers `true` for a command the run executed, given the state before that command, and the state is still compared. `requires` says more than that, since `checkMachine` also holds the command to change the state wherever its precondition holds (a deploy with nothing new to publish breaks it), so use `mayThrow` where the code may refuse and the model has no such law: one specification then serves both checks.

`depth: n` replays every sequence of at most `n` commands (each outcome of each), and then each command after one way to each state first reached beyond them. By default only one shortest way to each state is typed into the code before each command, which passes code that is wrong only after another way to the same state of the model: code that keeps something the model's state does not hold. With `depth` both ways are replayed. The sequences grow as the number of commands to the power `n`, and `maxReplays` bounds them. `where`, `depth` and `resetTo: "state"` are not used with `traces`, which say themselves what is replayed; `maxFailures` (one failure for each trace that disagrees), `mayThrow` and `answers` are.

`answers: ({ state, command, next, faults }) => answer` says what a command answers, where that is no part of the state: an exit code, an error code, a returned value. It is given the state before the command, the command, the state the machine reaches (`next`) and the faults injected, and what it gives is compared, with `deepEqual`, with what the subject's `run` returned for that command: `answers: ({ state, command }) => command.type === "create" && state.profiles.includes(command.name) ? "PROFILE_EXISTS" : "ok"` holds a `run` that returns the code's exit code to it, with no `last` field in the machine's state to multiply its states. A step then holds `answer: { expected, actual }`, and a disagreement reads `After remove {"name":"dev"} run answers "ok" but answers gives "PROFILE_NOT_FOUND"`; the state is compared first. Where `run` threw and the throw is accepted nothing was answered, so nothing is compared: code that reports a refusal by throwing has its `run` catch the error and return what it says. Without `answers`, what `run` returns is not read. The answer is said in TypeScript beside the machine, not by the machine, so `checkMachine` knows nothing of it. Replay copies ordinary records, arrays, dates and decimals for the report. Other objects such as class instances and maps are kept by reference. Return an ordinary record or array if the subject later mutates these objects.

`resetTo: "state"` runs each command from a `reset` straight to the state before it, in place of the commands from a start that lead there, so `run` is called once for each replay and not once for each command on the way. The time of a replay is the subject's, chisel's own work for each replay being small beside any code that touches a store, so a replay whose states lie several commands from a start takes a fraction of the time. It asks more of `reset`, which must build the code in any state the machine reaches, and it checks less: the code is never taken along a sequence, so what it keeps that its state does not show (a cache, a counter, a file left behind) is never built up, and code that is wrong only after the commands that lead to a state passes. That is exactly what the default replay exercises, so keep one default replay where the time allows. A failure then starts at the state the code was reset to (`failure.start`), holds the one command, and says the state: `From {"a":true,"b":false}, after setB the machine reaches … but the subject reads …`. With `maxFailures` the replay goes on from the state the model reaches after a disagreement too, since the code is reset to the next state whatever it did on the way, so every state and command that disagree are listed and `unreplayed` is 0. It is not used with `depth`, which replays sequences.

`replayMachine(machine, subject, { traces })` replays recorded runs instead of the machine's own: `traces` is a list (an empty one is `undetermined`) of what `fromItf` (from `@toiroakr/chisel/verification`) reads from an [ITF](https://apalache-mc.org/docs/adr/015adr-trace.html) document, such as a Quint counterexample or a production log written as ITF: `traces: [fromItf(text, { schema: machine.state })]` (the schema reads `#map` records and `{ tag, value }` sums as Quint writes them). Each trace is replayed from a `reset` to its first state, which may be any state of the machine; for every later state the subject runs the command that state names, with no faults, and is read back. A state names its command as Quint 0.35.0 `quint run --mbt` does: `mbt::actionTaken` is the case of the command and `mbt::nondetPicks` holds its fields (the variables `mbt::…` are not part of the machine's state). The variables of a state are read as the fields of the machine's state, so a machine whose state is no object is not replayed from ITF yet (its states are `undetermined`). A state without `mbt::actionTaken` is `undetermined` (`the state names no command`). Actions must be named: with anonymous `any { ... }` branches Quint writes `""`, and a `toItf` document names none, which is `undetermined`.

The report is `failed` when the machine does not take the trace (the named command leads to another state than the trace's) or when the code disagrees with the trace after a step; `failure.trace` is the place of the trace, and `failure.steps` and `reason` are the ones of a replay (`After pay, ship the machine reaches … but the subject reads …`) or, where the machine does not take the trace, `Trace 0, step 2: the machine does not reach …` (state 2 of the document). It is `undetermined`, not `failed`, where the trace is not about this machine: a state that does not parse as a state of the machine (`Trace 0, step 1: state is not of the machine`, or `Trace 0 starts at no state` for the first), a command the machine does not have (`"refund" is not of the machine`), or a command the machine cannot run in that state (the machine's own error is the reason, since nothing then says whether the trace or the model is wrong). A throw from `run` is accepted only where a command the run executes (the replayed one or one it emitted) has a false `requires`. `replayed` counts the traces and `states` the states they hold.

`replayMachine(machine, subject, { traces, calibrate: true })` checks the comparison itself, as a calibration: a recorded run that a wrong observation could still pass proves nothing. For every state of every trace that replayed, the subject is reset to that state with one value changed (a number by one, a boolean flipped, a string or enum value replaced by another value the machine has at that place, a field dropped; a change that is no state of the machine is not tried) and read back, and the state read must differ from the trace's. A change read back as the trace's state is a gap: `report.calibration.gaps` lists it with `trace`, `step` (the state's place in the trace) and `path` (the field, `lines[0].qty`), so a subject whose `read` ignores `charged` is named as `{ trace: 0, step: 1, path: "charged", from: true, to: false }`, and reading the field back makes `gaps` empty (`calibration.status` is `calibrated`). `calibration.status` is `gaps`, `calibrated` or `undetermined`; a trace that is itself undetermined (a first state or a step that is not of the machine, or a command the machine cannot run; its own reason is kept) is not calibrated and is listed in `calibration.skipped`, and any skipped trace, or a state domain too large to enumerate for alternatives, makes the status `undetermined` even where other traces found gaps (`gaps` still lists them). `report.status` stays about the code against the machine, so a gap never turns `passed` into `failed`; it is not run where the replay failed, needs `traces` (otherwise it throws), and without it the report is exactly as before.

When the machine declares `reaches`, `replayMachine` also adds `report.reached`, one `{ name, status, trace?, step? }` per goal, read from the states the subject was read back to after each command (the state it was reset to is not read back, so a goal that holds only there is not counted). A goal some read-back state held is `reached`, with the `trace` (its place in `traces`; absent without `traces`, where the replayed sequences are explored instead) and the `step` (how many commands in) where it first held; one no read-back state held is `unreached` when the replay ran to its end, so a suite of traces that passes without ever touching the situation a goal names is visible. A replay that failed or is `undetermined`, or a goal that could not be evaluated, leaves an unfound goal `undetermined`, since a later step might have entered it. `report.status` never changes, and a machine that declares no goal gets the same report as before.


### Following code that takes many steps in one call

`replayMachine` asks the code for one command at a time. A deploy or a saga has no such entrance: one call goes through every step to the end. `followRuns(specification, subject)` draws runs of the machine as `simulateMachine` does, runs the code once for each, and compares the two wherever the code stands at a step of the machine:

```ts
import "@toiroakr/chisel/vitest";
import { followRuns } from "@toiroakr/chisel/verification";

const report = await followRuns(deploySpec, {
  run: async ({ start }, reached) => {                 // one whole run of the code, from the drawn start
    const cloud = fakeCloud(start);
    cloud.onScript = number => reached(`script ${number}`, cloud.tables());
    cloud.onCommit = number => reached(`commit ${number}`, cloud.tables());
    await deploy(cloud);
    reached("done", cloud.tables());
  },
  place: state => state.step === "done" ? "done" : `${state.step} ${state.number}`, // what `reached` names a state by
  shows: state => state.tables,                        // what the code must show there
}, { runs: 1000, seed: process.env.SEED ?? "1" });
expect(report).toHavePassed();
expect(report).toReachEveryGoal({ atLeast: 10 });      // the cases the drawn runs must cover, declared as `reaches`
```

The steps of a run are the states its commands lead to, in order; one that leaves the state as it was is none, and a state `place` answers `undefined` for is one the code cannot be seen in. The code must reach each in that order and show there what `shows` answers, where a field written as `undefined` is one left out. It fails where a value differs, a step is left out, added or out of order, or the code throws, so let an expectation of your own throw inside `run`. Each different run is run once, one after another, and every one is run: `failed` counts the disagreements, and `failures` keeps `maxFailures` (10) of them, those of the fewest steps and the smallest start first. Each says in `differences` every value shown otherwise, with its place, what was expected and what was there.

`run.commands` and `run.steps` hold what the machine did, for code that is told which command comes next or which effect fails. `traces` takes runs already drawn in place of drawing them. A run ends where no command changes the state; where `steps` (20) cut it before that and the code goes on past it, the report is `undetermined` and says to raise `steps`. It is `undetermined` too, with the `counterexample`, where the machine breaks a law of its own, since then it says nothing of the code. `passed` holds for the runs drawn, which are a sample.

### Holding a mock to the service it stands in for

`replayMachine` holds code to a model, so what the model gets wrong about a real service passes. Where the service itself can be called, run it once, keep what it did, and hold the mock to that. The machine then only says which commands to try, never what is right:

```ts
import { coveringSequences, recordRuns, replayRecording } from "@toiroakr/chisel/verification";

const { status, sequences } = coveringSequences(accounts, { maxLength: 50 });        // every command in every state, with few commands
const recording = await recordRuns(sequences, realService);                         // rarely, with credentials
writeFileSync("accounts.recording.json", JSON.stringify(recording));
await replayRecording(JSON.parse(readFileSync("accounts.recording.json", "utf8")), mock); // in every test run
```

`coveringSequences(machine, { where, maxLength, maxStates })` goes on from the state it is in, where `replayMachine` goes back to a start before each command, so a slow service is called little more than once for each pair of a state and a command, and reset once for each sequence. `status` is `undetermined`, with a `reason`, where a limit cut the search. Every effect succeeds; no fault is injected.

A subject is `reset(state)`, `run(command)` and `read()`, the same for the service and the mock. `recordRuns` keeps what `run` answers, that it threw, and what `read` shows after each command. All of it must be plain data that JSON writes as it is, and values that differ from run to run, such as a generated ID or the time, must be left out or named by the subject.

`replayRecording` lists every difference in `failures`. Where the answers differ and the states agree, it goes on; once the states differ, the rest of that sequence says nothing and is counted in `unreplayed`, so a smaller `maxLength` hides less and costs more resets. That code throws is compared, its message is not. `passed` means that the mock did what the service did when it was recorded: record again to see that the service has changed.

`recordingOf(traces, { state, command })` makes a recording of the traces of a Quint model (`quint run --mbt --out-itf`, read with `fromItf`), so code is held to that model with no machine written a second time. `state` picks out of a trace's state what `read` shows, and `command` reads a step's `action` and `picks`. Such traces hold only the steps the model takes, not the commands it refuses.

### Rerunning a command after its process died

`replayMachine` needs a machine that holds the same state as the code. Where the only question is whether a command can be run again after it was killed (a deploy, a migration, a sync), that machine would restate the command write by write. `checkRecovery(subject, { start })` needs none: it runs the code itself, and where the uninterrupted run ends is what every rerun is held to.

```ts
import { checkRecovery } from "@toiroakr/chisel/verification";

const cloud = fakeCloud(); // calls `cloud.wrote(name)` right after each write it applies
const report = await checkRecovery({
  reset: state => { cloud.state = state; },     // what outlives the process; forget everything else
  run: wrote => { cloud.wrote = wrote; return deploy(cloud); },
  read: () => cloud.state,                      // plain data, answered at once
}, { start: { tables: {}, checkpoint: 0 } });
```

One run gives the state left by a death after each of its writes. Each state not seen before is rerun, and the deaths of that rerun are tried in turn, so a state is run from once however many deaths and whichever writes lead to it. When the search ends, `passed` holds for any number of deaths in a row. A failure after the fewest deaths comes first: `failure.interrupted` lists the writes of each run that died, `failure.rerun` those of the last run, and `reason` says it in one line (`Interrupted after create table, then after record, the rerun threw "drift"`). `maxFailures: 20` lists more of them in `failures`; the writes of a rerun that failed are not interrupted.

One mistake often fails after many deaths. `groupBy: "outcome"` keeps the first failure of each group, those that threw the same message or ended different from the settled state at the same places, with its `group` (`threw "drift"`, `differs at $.checkpoint`) and how many more were found in `alike`. A function of the failure that answers a string groups them your way, such as by the code of the error. `maxFailures` then counts groups, and without it every group is looked for. A group says the failures look alike, not that they have one cause.

**A write that fails while the process lives on** runs the command's own handlers, which a death does not. `writeErrors` tries it: each write of each run is failed in turn, refused (not applied) or with its answer lost (applied, and the command gets an error all the same).

```ts
await checkRecovery({
  reset, read,
  run: (wrote, writing) => { cloud.wrote = wrote; cloud.writing = writing; return deploy(cloud); },
}, {
  start,
  writeErrors: {                                // the errors the real client throws; undefined leaves a write out
    refused: name => new CloudError("invalid argument", name),
    lost: name => new CloudError("deadline exceeded", name),
  },
});
```

The fakes call `writing(name)` right before they apply a write, after their own checks, and `wrote(name)` right after, and let what either throws reach the command. A run in which a write failed may throw, and what it left is rerun like what a death leaves, the writes of its handlers included. If it does not throw it claims to have finished, so it must end where the uninterrupted run does; a command that reports a failure another way has to be made to throw in `run`. `failedWrites` of a failure says which write failed in which run, and `report.writeFailures` counts them. One write fails in a run, so a failure of the handler's own writes is not tried, though a death among them is.

`accepts: ({ interrupted, state, rerun, actual, threw }) => boolean` takes a rerun that ends elsewhere as intended, such as one that refuses to go on until a person has looked; `report.accepted` counts them. Keep it narrow, since it hides whatever it answers `true` for. `maxStates` (10000 by default) bounds the search, and reaching it is `undetermined`, never `passed`.

It assumes that a death falls between two writes, that a write is applied whole or not at all, and that nothing else writes meanwhile. Without `writeErrors` it does not try a write that fails while the process lives on. A change after the last call of `wrote`, a write after `run` ended, a `reset` that does not put the state back and a state holding what is not copied (a `Map`, an instance other than a `Date`, a `Decimal` or a Temporal value, a field keyed by a symbol) throw, since deaths would be missed. Two mistakes in a fake are not seen: a write that forgets `wrote` before another that calls it is taken as one write with it, and a write left running after `run` ended may be counted to the next run, or come after the report. Two states that differ only in the order of their fields are one state.

### Running two operations at the same time

`checkInterleavings` reads two machines. Where the question is whether the code itself is safe when two of its operations overlap (two people receive one delivery, a payment is made while it is cancelled), `checkConcurrency(subject, { operations })` runs the code and needs no model: whatever overlaps, the end has to be one that running the two one after the other gives.

```ts
import { checkConcurrency } from "@toiroakr/chisel/verification";

const report = await checkConcurrency({
  open: async () => {                                  // a world of its own for one run
    const db = await databaseFromTemplate();           // such as PostgreSQL's `create database … template …`
    const clients = { first: await db.connect(), second: await db.connect() };
    return {
      // each statement goes through `step`, which holds the operation before it until its turn
      run: (operation: (db: Db) => Promise<unknown>, step, side) => // the type is what `operations` are checked against
        operation({ query: (sql, values) => step(sql, () => clients[side].query(sql, values)) }),
      waiting: side => db.waitsForLock(clients[side]), // wait_event_type = 'Lock' in pg_stat_activity
      read: () => db.allRows(),                        // plain data, without times of writing
      close: () => db.drop(),
    };
  },
}, {
  operations: { receive: db => receive(db, "D1"), cancel: db => cancel(db, "D1") },
  generated: /[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}/, // ids each run makes anew
});
```

Every pair of operations is tried, each with itself too (`pairs` names fewer). One of the two is held before a step while the other runs to its end, or as far as a lock lets it, for each step of either. The orders are chosen and not left to chance, so a mistake is found every time and at a named place: `With cancel run while receive was held before its step 3 (update "Delivery" …), the state is one neither serial order ends in: it differs at $.Delivery[0].status`. `kind` is `state` where no order of the operations that did not throw ends so, `answer` where the state is right and what the operations answered or threw is not, and `stuck` where each waits for the other for ever, or one goes on for ever after the other has ended. `failures` holds the first of each kind for each pair, `alike` how many more orders failed so, and `report.pairs` what was tried; `refused` there names an operation that threw in both serial orders, of which little was tried.

An operation that waits by trying again and again (`nowait` or `pg_try_advisory_lock` in a loop) gives way to the other once it has begun more than twice the steps it has in a serial order, and 20. A lock the database waits for is seen through `waiting` alone.

The store has to be a real one with a connection for each side. An in-memory database behind one connection runs the operations one after the other, and nothing is found.

`accepts: ({ kind, answers, state }) => boolean` takes an end as intended, such as the second of two alike refused by a unique index with the database's own error. `generated` names texts that differ from run to run: they are compared by what refers to what, and lists of objects without their order (where too many of them are alike in all else, the check is `undetermined`). Anything else that differs, such as a time or a number from a sequence, `read` and `run` leave out; the first serial order is run twice, and one that ends apart is refused with the places it differs at. `parallel` opens several worlds at once, `maxOrders` (10000 by default) bounds the orders and reaching it is `undetermined`, and `stepTimeout` (10 seconds) is how long a step may take without `waiting` saying that it waits.

It tries two operations at a time, with one switch made on purpose, between two steps: an operation put through `step` as a whole is never held, and a check that held none is `undetermined`. A mistake that takes three operations or two switches is not found, nor one in a start state nobody wrote.

### Checking a machine against an independent implementation

A `machine` is also the reducer that runs in production (`runMachine`, `driveMachine`), so `checkMachine` on it checks the model against itself: a mistake the reducer and the model share, because they are one expression, cannot show. Suppose the order flow lets `ship` run before `pay`, and no invariant says it must not:

```ts
import * as c from "@toiroakr/chisel/runtime";
import { checkMachine, replayMachine, specifyMachine } from "@toiroakr/chisel/verification";

const State = c.object({ status: c.enum(["new", "paid", "shipped"]), paid: c.boolean() });
const Command = c.variants("type", { pay: c.object({}), ship: c.object({}) });
const flow = c.machine("order", {
  state: State, command: Command, initial: [{ status: "new", paid: false }],
  update: (state, command) => c.matchValue(Command, command, {
    pay: () => ({ state: { status: "paid", paid: true } }),
    ship: () => ({ effects: [c.effect("ship", { status: "shipped", paid: state.paid }, { failure: state })] }),
  }),
});
checkMachine(specifyMachine(flow, {})); // { status: "held" }: the model agrees with itself
```

`replayMachine` is the check that does not reuse that logic. The subject is the code written separately (a service, a handler), with its outside parts faked, and it answers for the state the model reaches. Here the service refuses to ship an unpaid order:

```ts
let state;
const service = {
  reset: start => { state = { ...start }; },
  run: async command => {
    if (command.type === "ship" && !state.paid) return;          // the rule only the code has
    state = command.type === "pay" ? { status: "paid", paid: true } : { status: "shipped", paid: state.paid };
  },
  read: () => state,
};
await replayMachine(flow, service, { faults: false });
// { status: "failed", failure: { reason: "After ship the machine reaches {\"status\":\"shipped\",\"paid\":false} but the subject reads {\"status\":\"new\",\"paid\":false}", ... } }
```

The disagreement is the finding: either the model is missing the rule (add `requires` or an invariant, and the model then fails on its own) or the code is wrong. Keep the subject independent for this to mean anything: if `run` calls `runMachine` or `driveMachine` on the same machine, both sides are the same expression and the replay passes whatever the bug.

### What each kind of failure is reported as

| What went wrong | Where it shows | Reported as |
| --- | --- | --- |
| The model breaks a law (an invariant, a transition law, a deadlock) | `checkMachine`, `simulateMachine`, `explore` | `status: "broken"` with the shortest `counterexample` and its `reason` (`Invariant shipped only when paid failed`); `checkMachine` lists one for each law with `counterexamples: "each law"` |
| An effect failed, or the process died after an effect | `driveMachine` in production; `checkMachine` and `replayMachine` explore them (`crashes: true` for deaths) | the command ends in the effect's `failure` state; `driveMachine` lists the error in `failures` and does not throw; `replayMachine` passes it as `faults` to `run` |
| A command or state outside its schema | `perform`, `runMachine`, `driveMachine` | a thrown `SpecificationError` that names the path (`Command: $.type: Expected one of pay, ship`); the machine is never run |
| An exception thrown by the host code | the subject's `run` under `replayMachine` | `status: "failed"` (`pay threw "boom" although the machine runs it`), unless a `requires` is false there, `mayThrow` allows it or a fault was injected; `reset` and `read` are not caught |
| Something that could not be decided (a limit, a trace that is not about this machine) | any check | `status: "undetermined"`, never `held` or `broken` |

A business refusal is none of these: the model answers it as a result case or a state, so it is data the model checks, not a failure.

A report is a union on its `status`, so what a failed check found is there once the status is read: after `if (report.status === "broken")` the report of `checkMachine`, `simulateMachine`, `checkInterleavings` or `explore` holds its `counterexample` and that of `checkRefinement` its `failure`, and after `report.status === "failed"` the report of `replayMachine` holds its `failure`, with no `!` and no second check. Under any other status the fields are optional as before. The fields themselves are declared by `MachineReportFields` (and `SimulationReportFields`, `InterleavingReportFields`, `RefinementReportFields`, `MachineReplayReportFields`, `ExploreReportFields`), which is what an interface of your own extends, since an interface cannot extend a union.

To fail CI unless the finite state check completes, export a machine and run:

```sh
chisel model-check examples/order-machine.spec.ts
chisel model-check examples/order-machine.spec.ts --engine tla
chisel tla examples/order-machine.spec.ts --output-dir ./model
chisel prove-machine examples/open-machine.spec.ts
chisel prove-machine examples/open-machine.spec.ts --backend lean   # every value, checked by Lean (needs lean; --lean <path> or $CHISEL_LEAN)
chisel model-check examples/order-machine.spec.ts --json --max-states 10000
chisel model-check examples/order-machine.spec.ts --max-depth 8
chisel model-check examples/order-machine.spec.ts --only "cannot receive more than ordered"   # or --except <name>
chisel model-check examples/order-machine.spec.ts --mutate   # also change each guard once and report the changes nothing rejects
chisel run-machine examples/order-machine.ts --state '{"phase":"draft","ordered":2,"received":0}' --command '{"type":"submit"}'
printf 'init\nstep {"type":"submit"}\nback\n' | chisel repl examples/order-machine.spec.ts
```

`run-machine` returns the next state and all internal steps as JSON; it does not save them. When a module exports multiple machines, `--name` selects one for `run-machine`. `chisel repl <file>` keeps the current state of one machine in a session and reads one command per line from standard input, so exploring by hand needs no pasting of states and a scripted session can be piped in. It prints the states `run-machine` prints (a `step` prints `{ state, steps }` exactly as `run-machine` does). `init` picks the initial state (`init #<index>` where there are several, `init <state json>` for any other state the schema takes); `step <command> [--fail a,b] [--die-after n]` runs one command with the machine's own transition (a command with no fields can be written bare: `step submit`); `commands` lists the commands of the command schema (a schema that cannot be enumerated exhaustively shows samples and says so) with what its `requires` precondition says in the current state (`accepted`, `refused`, or `no precondition`); `back` returns to the state before the last `init` or `step`; `state` prints the current state; `invariants` says which declared invariants hold now; `reach <goal>` prints the shortest commands from the current state to a state a declared `reach` goal names (or `unreached`, or `undetermined` when a limit cut the search); `help` prints the command list; `quit`, `exit` or the end of input leaves. The preconditions, invariants and goals come from the `specifyMachine` declaration found in the file, and a file exporting only a machine still runs. A command that fails is reported on stderr as `error: <reason>` and the session goes on; the process exits 1 if any did. The session runs in the process itself, not in the isolated worker the other commands use, so it has no `--timeout`. The session is CLI code: no library entry imports it.

`model-check` checks all exported machines by default and exits nonzero for `broken` or `undetermined`. Give multiple specifications of one machine distinct `name` values in `specifyMachine(machine, { name, invariants, transitions })` to select them with `--name`.

`--engine tla` also checks `requires` (a step whose precondition disagrees with whether it changes the state is a violation), and `prove-machine` proves each precondition as two obligations, one for "changes only if it holds" and one for "holds only if it changes". The matrix is produced by the native checker only. The proof compares object states field by field; any other value, such as a state that is a sum, an array field or a sum held in a field, is compared as a whole, which the prover may not discharge, so those obligations can stay `undetermined`.

`--engine tla` compiles the same expression-based update and invariant into a TLA+ `Step`, `Init`, and `Next` and checks them with [Manyan](https://github.com/soasme/manyan). On first use Chisel downloads and verifies only the Manyan release for the current platform (Linux/macOS x64 or arm64, Windows x64 or arm64), then reuses it from the user cache. No npm installation script or JVM is needed. Unsupported platforms or failed downloads use WebAssembly. Set `CHISEL_MANYAN` to an absolute native executable path to override the selection, or `wasm` to force WebAssembly without downloading any executable. The checker supports signed 64-bit integer literals and wider intermediate arithmetic, and preserves exact counterexample integers beyond JavaScript’s safe number range. Use `c.int64()` and bigint literals for those values. It models emitted commands as a pending queue, so intermediate states are checked. `chisel tla` returns the module and config as JSON, or writes both `.tla` and `.cfg` files with `--output-dir`. TLA+ translation requires exhaustively enumerable state and command schemas and refuses unsupported operators instead of claiming a result. It reads `null` (as the model value `Null` under `--engine tla`, which the checker finds equal only to itself, and as the empty set, which no other value a machine holds is, under `prove-machine`), empty objects, field names TLA+ cannot spell (read by name, `s["foo-bar"]`), an array's `$length()`, and a supported `matchValue` or schema-preserving `map` (a direct array field of the state or command whose element and output are one schema, with a body that keeps to it) over a field held under its own schema; a `bind` or `map` of a field that may be left out is refused. For open state spaces the native `model-check` remains the available finite reachability check when commands can be enumerated; its result is `undetermined` if exploration does not complete. Existing output files are preserved; pass `--force` to replace both files. Use `--max-commands` to choose the generated command budget.

`--engine tla` also reads `reaches` and `terminal` (`checkMachineTla` puts one entry per goal in `reached`). A goal is one more Manyan run with the goal negated as an invariant (`INVARIANT ~goal`): the counterexample is the shortest path of states to it, printed as `reach <name>: reached [...]` and kept as `trace` in the JSON (steps of `state` and `pending`, where the chisel engine prints the commands), and a run that finds none over the whole listed state space is `unreached`. An invariant that is broken elsewhere does not hide a goal: it is read in a run of its own. `terminal` is the invariant "a settled state is terminal, or some command changes it": a violation is `broken`, `Stuck in a state that is not terminal: no command changes it`, with the path to the state. For commands with effects, an exhaustive negative goal run also needs full validation of the intermediate writes. If a write is neither the command input nor a possible outcome of that command, validation checks whether the goal holds there. `validation.coveredGoals` lists the goal operators for which no such write can hide a witness. With `crashes`, every prefix is already a possible outcome. A sampled check, an uncovered goal or a search cut off by `maxCommands` leaves the negative result `undetermined`. A terminal check remains `undetermined` for machines with effects or commands that emit further commands, since their settled state can depend on the remaining queue. `liveness` is still refused.

Before exploration, `checkMachineTla` compares the generated TLA+ with TypeScript. A separate renderer writes the expected values. A `mismatch` stops exploration and identifies the input and the law or step that disagrees. A violation on which both sides agree is reported as `broken`.

| What is compared | Inputs |
| --- | --- |
| `StateDomain`, `CommandDomain` | The values enumerated by the two schemas |
| `Init` | Every distinct initial state, an empty queue, the previous state, depth zero and the initial stop flag and command when present |
| `Step` | Each selected state and command, including emitted commands, failure states and the difference between inferred writes and `writes: []` |
| `Outcomes` | The set of successful, failed and crashed outcomes of each accepted plan, including the emitted queue and both stop flags |
| Invariants, translated goals and the translated terminal predicate | Each state on the validation walk. Manyan checks a negated goal, so validation reverses that negation before comparing with TypeScript. |
| Transitions and preconditions | The initial configurations and the results of each selected command, including failure and crash outcomes. Stopping can leave a permitted command without a write. |

`validation: { status: "validated", pairs: 6, of: 6 }` means the walk completed and every pair was compared. Above `validationLimit` (`--validation-limit`, default 20000), the walk and pair count are bounded. `sampled` distributes the budget over states and commands. The count `of` covers the states found on that walk. An unreadable goal or terminal predicate appears in `validation.unread` and stays `undetermined` unless a goal witness can be replayed and confirmed in TypeScript.

For enumerable commands, `checkInterleavingsTla` compares steps and invariants on shared states reached by the requested copies, including concurrent merges. It also checks that `Next` offers both `Begin` and `Run` for every copy with all actions enabled. Even when the command domain exceeds the enumeration limit, the checker compares the graph for the given copies and reports `sampled` with zero independent command pairs. When `validation.interleaving.complete` is true, the real `Init` and `Next` agree with the native walk on the projected configurations and edges, including transition predicates. The edge count includes one entry per distinct initial configuration. If the graph comparison is incomplete, validation is `sampled` and a successful Manyan run returns `undetermined` instead of `held`. This check covers the specified finite model and copy list. A negative zero encountered when rendering a native value for comparison makes the result `undetermined` because a TLA+ integer loses the sign. See the [verification audit](docs/verification-audit.md) for the limits and regression cases.

`==` and `!=` on objects, arrays and null compare what they hold, as `deepEqual` does. A state or command may have a field `kind: "effect"` without becoming an effect.

A `fold` over an array field of the state or the command is written as a recursive operator inside a `LET` (`LET RECURSIVE F(_, _) F(acc, i) == IF i > Len(xs) THEN acc ELSE F(step, i + 1) IN F(seed, 1)`), in `checkMachineTla` and `checkInterleavingsTla`, and `checkMachineTla` compares the translation with TypeScript like every other expression. The accumulator is an integer or a boolean, and the element schema is the array's own. TypeScript parses the accumulator against its schema after every step, so an invariant of the accumulator (`c.int().min(0).max(100)`) is written inside the recursive operator as a check on each value it is handed, the seed and every step: `F(acc, i) == IF range(acc) THEN … ELSE CHOOSE refused \in {} : TRUE`. A machine whose steps stay in the range is `held` and its translation is compared with TypeScript; a step that leaves it is an evaluation error in Manyan, as it is a throw in TypeScript, so the result is `undetermined` (`the translation could not be validated`, as for an inexact `divide`) and never `held`, although `checkMachine` reports `broken`; an invariant the translation cannot read is refused with its own reason, and an accumulator of any other kind is refused (`TLA+ translation cannot preserve fold element and accumulator schema validation`). A fold over anything but such a field is refused likewise. A step is an argument of the recursive operator, so, in a fold whose accumulator has no invariant, a step that fails in TypeScript (an integer outside the exact range) but whose value the final result does not read is never met by TLC (with an accumulator invariant the check forces each value the operator is handed, so such a step is met): `checkMachineTla`'s translation validation compares the two, while `checkInterleavingsTla` compares its translation of the step with TypeScript the same way, so the same difference is a `mismatch` there too. `prove-machine` refuses a fold: TLAPS does not support recursive operators (`Recursive operators not supported by TLAPS`, and `LET RECURSIVE` does not parse for it either; TLC reads both forms), so it is TLAPS's limit; the translator only surfaces it by refusing the fold early.

`append(list, item)` answers the array of the state or the command with one element added at the end (`c.append(state.items, command)`); `checkMachineTla` writes it as `Append(items, command)` and compares the translation with TypeScript like every other expression. The translation is refused for anything but an array field of the state or the command (or an `append` to one), since the element is written in the scale and kind its schema gives it. There is no set type: keep a set as an array and have the update add an element only when `$includes` says it is absent (`c.choose(state.items.$includes(x), state.items, c.append(state.items, x))`), since `append` itself adds duplicates.

What TLA+ cannot take is refused before the check with what to change, and the result stays `undetermined` (null is the model value `Null`, declared as `CONSTANT Null` in the module and set to itself in the configuration, so Manyan compares it with every other kind and finds it equal only to itself, as TypeScript does; `prove-machine` has no model value and still writes it as the empty set and refuses to compare it with a sequence or a record): a string with a control character TLA+ has no escape for (anything below U+0020 except tab, newline, form feed and carriage return) or an unpaired surrogate, text not in NFC inside an array, a record or a `map` body, or as a `hasKey`/`includes` constant, and a `-0` literal anywhere but as an operand of a comparison (a text elsewhere is written in NFC and `-0` in a comparison as `0`, which is what a rule reads; TypeScript tells `-0` from `0` by `deepEqual` inside an array or a record and when it compares a state with the one before, and text as written there, which TLA+ cannot: TLA+'s limit, since it has one zero and compares text as written, and the translator refuses what it cannot fold into the form a rule reads; validation reports `undetermined` if an arithmetic result such as `multiply(0, -1)` reaches the renderer as `-0`), `<`, `<=`, `>` or `>=` on anything but integers, strings, enums and booleans, or on two values of different kinds (a string or an enum is ordered by its place in a `Rank` table the module holds, which lists every string the module writes in code point order, as `compareText` orders them, and a boolean has no order: `<` and `>` never hold and `<=` and `>=` hold when the two are equal, as `compares` answers; `prove-machine` still orders integers only), `add`, `subtract`, `multiply` and `divide` of anything but whole numbers of one kind (`divide` of whole numbers is written where the quotient is exact: TypeScript's 7 / 2 is 3.5, which no integer holds, so an inexact one is an evaluation error in Manyan and the result is `undetermined`; a zero divisor is one too, as it is a throw in TypeScript) (an integer field or constant, the length of an array, a linear term of integer fields, or such arithmetic: signed 64-bit bigint is supported separately; an unsupported decimal or rational operation is refused), a `decimal()` without a scale, `quotient` on its own (a rational, which no field holds: write it as the operand of `round`, or use `divide(a, b, scale, mode)`; the translator's limit, not yet written), `round` and `divide` anywhere but where a decimal field of a scale stores the result (the translator's limit: a rounded value needs the scale of the field that holds it), and a decimal that is neither an operand of a comparison nor written where a field of a scale stores it (a decimal field, constant, linear term, sum, difference, product, `round`, `divide` or choice is taken (`round(x, scale, mode)` and `divide(a, b, scale, mode)` over whole numbers and decimals of a known scale are written for every mode on the integers `N` and `D` with `x * 10^scale = N / D`, as a floor division and a remainder of the sign-normalised pair, which Manyan evaluates using strict arithmetic; an arithmetic evaluation failure returns `undetermined`): it is written as the integer count of units of its last digit, a comparison in units of the finest scale among its two sides, so `price > 0.005` over `decimal(2)` is `10 * price > 5`, in a paired transition too, and an update in the scale of the field it is stored in; a result with more places than its field is kept only when its trailing digits are zero, as TypeScript keeps it, and where they are not Manyan meets an evaluation error and the result is `undetermined` although `checkMachine` reports the refused next state as `broken`; a literal unit count outside the signed 64-bit range is refused like any integer), a read of a field that may be left out where it is absent (TLA+'s limit: it has no absent field; write the absence as a case of a sum), and an object whose fields may all be left out, or a record, compared with an array (TLA+'s limit: the object with no field, the empty record and the empty array are all `<<>>` there and compare equal, which TypeScript tells apart). A field that may be left out is taken, in an object with other fields and in one whose fields may all be left out: each state or command with the field and without it is a record of its own, and the object with no field is the empty function `<<>>`, in `checkMachineTla` and `prove-machine` (a transition may carry the field whole or leave it out). `model-check --engine tla` for interleavings (`checkInterleavingsTla`) takes an optional state field and an optional command field the same way.

`prove-machine` checks inductive obligations for the initial states, state contract, emitted commands, invariants, transition properties and command preconditions. It no longer depends on tla-ts. The default `--backend auto` tries Manyan on small, exhaustively enumerated finite domains (starting at **every** state satisfying the invariants, not just reachable ones). Otherwise it tries configured native Z3; unsupported or incomplete SMT results may fall back to Lean, but SAT remains undetermined. The JSON result names the successful `engine` (`manyan`, `lean` or `smt`); `source`, where present, is the diagnostic TLA+ induction module, not the input executed by Lean.

Manyan downloads the matching native release once and caches it on Linux/macOS x64 and arm64 and Windows x64 and arm64. Windows uses the author's own build, taken from its official wheel on PyPI together with the library it needs. Other platforms or failed downloads use WebAssembly. Set `CHISEL_MANYAN` to an absolute native executable path to override it or `wasm` to force WebAssembly without a download. The old `--backend tla` spelling is an alias of `auto`. Open-domain proofs may require a Lean toolchain. Use `--lean <path>` or `CHISEL_LEAN` to configure it; without it those proofs are undetermined. See [the proof backend migration](docs/proof-backends.md) for the trust boundary and limitations.

For supported integer, nested-object, bounded-array (capacity at most 16) and shared-layout variant machine specifications, opt in to the native Z3 solver with `proveMachine(specification, { backend: "smt" })` or `chisel prove-machine --backend smt`. On supported Linux/macOS/Windows targets, Z3 is downloaded and verified on first use; use `--z3`, `CHISEL_Z3` or the `z3` API option to select an existing executable. Configuring an executable also enables Z3 in the automatic dispatcher, without any implicit download in auto mode. Unsupported specifications and incomplete solver results remain `undetermined` when selected explicitly.

`proveMachine(specification, { backend: "lean" })` (`chisel prove-machine --backend lean`) states the same obligations as Lean theorems over every value of the state and command schemas, with no range cut and no enumeration bound on the integer domain (a state `int().min(0).max(10_000_000_000_000)` is `proved` in about 1.6 s, which the default backend can also prove with Lean). It needs a `lean` (`lean: <path>` / `--lean` / `$CHISEL_LEAN`) and reports `proved` only when every obligation closes on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`; a `sorry` or another axiom is `undetermined`), `undetermined` naming the first obligation that did not close and why, and `broken` with the trace when `checkMachine` finds a violation (it runs first; `search: false` skips it). Where an invariant's obligation stays open, the result also carries `induction`, a counterexample to induction found by the bounded checker (a state satisfying every invariant, a command and the state it ends in that breaks the invariant, `reached: false` when the bounded search finished and no run settles in it, `"unknown"` when it was cut off or `search: false` skipped it): strengthen the invariant or the machine is wrong; it never makes the answer `proved` or `broken`. Obligations it does not read stay `undetermined`, naming the construct; `liveness`, `reach` and `interleavings` are not read (see the paragraph on effects below). What was tried, what closes and what does not is in [`docs/lean-unbounded.md`](docs/lean-unbounded.md).

A machine that carries an `instant()`, a `time()` or a `jsDate()` field (a `createdAt` or `paidAt`) is proved by both backends, which read the value as one whole number: an instant and a time of day as nanoseconds (a time since midnight), a `Date` as milliseconds, each held to the range its schema takes (an instant within 10^8 days of 1970-01-01), so an invariant that compares two of them, or one with an instant written in the rule, is a theorem over every value, and a step that writes a value outside the range does not keep the state contract. `plus` and `minus` of an instant by `hours`, `minutes`, `seconds` or `milliseconds` are read (units of a fixed length); a step of an instant that nothing keeps among the instants (no guard, no bound) is `undetermined` at `state contract`, as `Temporal` throws there. These are refused naming the kind: a `date()` and a `datetime()` (Temporal keeps the calendar they were written in, `2020-01-01[u-ca=hebrew]` parses as is and `deepEqual` tells it from the ISO date, which a number of the timeline would lose, so two states differing only in calendar would be one state to the proof), `plus`/`minus` of a time of day (it wraps at midnight) and by `days`, `weeks`, `months` or `years`, and `between` (it counts whole units toward zero, which TLA+ `\div` does not). The default backend answers a refuted theorem `undetermined` as it does for an integer; `broken` with the trace comes from `checkMachine`, which the Lean backend runs first.

A machine whose state carries a record (`stock: record(int().min(0))`, a balance per account) is proved by the Lean backend, where the key set is open and no enumeration reaches it: the record is the list of its entries, so a theorem is over every set of keys and every value the schema allows (the lists are a superset of the real records: they may repeat a key, and `length` counts the repeats, so a proof is at least as strong as the property of a real record). A guarded step that writes `{ a: command.onHand - command.qty }` only when `command.qty <= command.onHand` is `proved` to keep every stock non-negative (the schema `int().min(0)` is what the `state contract` obligation checks of the new state), and the same step without the guard is `broken` with the trace `checkMachine` finds. What is read of a record: `hasKey`, `length` (an invariant `stock.$length().$lte(1)`), a record copied from the state or the command, written out with entries given by terms, or chosen between by `choose`. A record's own invariant the translation cannot read makes the obligation `undetermined` (a record's promises are also what the next state must meet, so none is left out), and a comparison of a record with `==`/`!=` is refused, since the entries have no order and a list has one. Reading one entry by its key is refused by chisel itself where it is written (the entry may be missing), and `all`/`any` over a record is refused by the translation (`a quantifier over something that is not an array`). The default backend does not answer every such machine: `proveMachine` with `tla` answers `undetermined` (`Invalid string length`) for the machine above, which Lean proves.

A command whose `update` writes `effects` is read by the Lean backend: the state it leaves is one of several, and each obligation is stated of every one of them, in the cases of the update (`choose`, `bind`) around the list of effects. The states are the one after the last effect (every effect succeeded), the one each effect that fails leaves (its `failure` state, else the state before it) and, with `crashes: true`, the one after each effect (the process died there), so an invariant or a transition is a theorem over each, as `checkMachine` holds each outcome to it; `state contract` covers every state any effect writes (a rule on the state or on an emitted command that the translation cannot read, such as the order of booleans or of a `rawString`, now makes `state contract` or `emitted commands` `undetermined` instead of being left out, which let a state the schema refuses be `proved`, with or without effects), and a `requires` that the command changes the state only when it holds is stated of every outcome (that it changes the state when it holds, of the one where every effect succeeded). A state an effect writes that no run ends in (the first effect's, when the second declares a `failure` state and the process does not die) is held to the schema and not to the invariants, as in `checkMachine`. What the effects are is read from the list written out (`[c.effect("a", …), c.effect("b", …)]`, or a `choose` between such lists); an effect built by a choice or a bound value is refused (`an effect that is not written out as effect(...)`). `ifUnchanged` and `writes` matter to interleavings only, which are not read, and the commands a `perform` hands back exist only in production, so neither is part of the proof.

A transition over the records of a field (`c.transition("a line never loses quantity", { each: "lines", by: "id" }, (before, after) => after.qty.$gte(before.qty))`) is read by the Lean backend as three obligations: the keys of the records are distinct in every initial state (`<name>: keys at lines distinct initially`), a step keeps them distinct (`<name>: keys at lines stay distinct`; two records with one key cannot be paired, which breaks the transition in `checkMachine`), and, given distinct keys, the state is unchanged or every record of the state before and the record of the state after that have one key are equal or satisfy the condition (`<name>`). The proof is over every list the schema allows, with one lemma (`key_unique`, proved in the theorem's own file: records of a list with distinct keys that share a key are one record) and the list lemmas for `map`. An update the proof cannot close (a step that may give two records one key, as an update that writes a list of the command's ids) stays `undetermined` at the obligation that did not close, not `proved`. An array is paired by a `by` field of an object whose kind is text, an enum or a whole number, and a record by its keys, at a path through the fields of objects. Anything else is refused naming it: `a transition over the elements at lines paired by id, a decimal (a key is read as text or a whole number)`, `… reached through a field of kind optional (only the fields of objects are walked)`, `… paired by id (a record is paired by its keys)`.

**A start given as a schema.** A machine whose start is a choice among far more values than anyone would list gives `initialFrom: { schema, where? }` instead of `initial` (exactly one of the two; `where` is a condition over a term of the state, written as an invariant is). `simulateMachine` draws a start from the schema for each run (an invariant is checked on the drawn start first), reports it as `counterexample.start`, and repeats it for the same `seed`; shrinking works on the commands, and the start is kept as drawn. `checkMachine`, `checkMachineTla`, `proveMachine` (both back ends) and `toTla` list the starts, every value of the schema as `valuesOf` (below) lists them, when the schema holds no more than `domainLimit` of them (those meeting `where`) and then answer exactly what the machine with `initial` listing them answers; past it they answer `undetermined` naming the number of candidate starts before `where` where the schema's size can be read (`initialFrom of deploy has 100000000000000000000 candidate starts (before where), more than domainLimit (10000), so they are not all enumerated`; otherwise `more than <domainLimit>`), never `held` from a sample, and `toTla` throws that message. `replayMachine` (unless `traces` is given), `checkInterleavings` (unless `starts` is given), the repl's `init` and the ITF export list the starts the same way within `domainLimit` and refuse the machine past it. An invariant of the schema makes a choice less rare than the few values that go with it would: where `there: false` goes with only one value of the other fields, `c.object({ there: c.boolean(), shape: Shape }).refine(…)` draws it about as often as `there: true`, since a draw the invariant refuses is made again under the same booleans, enum values and case of a sum. The attempts are bounded, so this is no promise that starts are balanced: a choice that hardly any draw goes with stays rare, and with `derive` an invariant on the whole state is held only once the fields are derived, by drawing the start again.

**Sampled starts.** Where the starts of `initialFrom` are too many to list, `checkMachine(specification, { sampleStarts: n, seed })` (`chisel model-check <file> --sample-starts n [--seed s]`, with `--engine chisel`; not with `mutate`, `simulate` or `--engine tla`) draws `n` starts with the draw `simulateMachine` makes (`derive` and `where` apply, the same `seed`, default 1, gives the same starts, and a start drawn twice is searched once) and searches each exhaustively on its own, each with its own `maxStates` and `maxMemory`. This finds a violation that needs a specific order of many commands, which a random walk finds only by luck, at the cost of the starts it does not draw. A violation from any start is `broken` with the shortest trace from that start (the first start, in the order drawn, that breaks one), a real counterexample. With none the answer is `undetermined`, never `held`, and `reason` says what was covered: `3 sampled starts of 200 candidates (seed 7), each searched exhaustively, 27 states in all, no violation; the other starts were not searched, so this is not held`, followed by `start 2 {...} is cut off: Reached maxStates (...)` for each start whose search a limit cut off. `report.sample` (`--json` too) holds `{ starts, candidates, seed }`, `candidates` being the size before `where` or `more than <domainLimit>`. A machine whose starts fit within `domainLimit` answers exactly as without the option, and without it a machine with too many starts answers `undetermined` at once as before. `--jobs` does not run the sampled starts in parallel: they are searched one after the other, and the answer is the same.

**Where the states come from.** `checkMachine(specification, { stateSpace: true })` (`chisel model-check <file> --state-space`, with `--engine chisel`) adds `report.stateSpace` (`--json` too) to the answer: `{ states, exhaustive, fields, advice }`. Each entry of `fields` is `{ name, values, growth, constant, read, readBy? }`: `values` is how many distinct values the field took in the states reached, `growth` how many times it multiplies them (the states reached over the distinct states left when the field is dropped, so a counter `retries: 0..9` that nothing else depends on has `values: 10, growth: 10`), `constant` that no command writes it but back as it was (the fields start groups hold apart), and `read` is `"read"` (`readBy` names the invariant, transition, `requires`, goal, terminal or liveness property, column, update of another field, the starts (`initialFrom`), a transition pairing its records, or the state schema's own invariants that reads it; `readBy` reads `invariant bounded`, `the update of another field`, `the starts`, `columns` and so on), `"unread"` or `"unknown"`. A field the update reads only to compute its own next value (`retries: choose(state.retries.$lt(9), state.retries.$plus(1), state.retries)`) is `unread`. `advice` has one line for each `unread` field that took more than one value: `retries takes 10 values and no rule reads it, so it multiplies the states by 10: leave it out of the state or give it fewer values`. `unread` is said only where every place that could read the field was read; a law that takes the whole state, or an update of a shape the reading does not know, leaves the fields nothing else is seen to read `unknown` and gives no advice for them rather than a guess (a field with a known reader stays `read`). The numbers describe the states the search reached, which are the whole space only where `exhaustive` is true (the report of a cut-off or broken search counts what it had reached), and the starts are searched in one queue (no start groups, so where a broken search of grouped starts stops at the first violation it can count fewer states and transitions than the grouped search; `--jobs` above 1 is refused). Dropping a field also drops it from what "the command changed the state" means, so a `requires` or `terminal` property whose only change is to that field answers differently afterwards. Nothing is said for a machine with `symmetry` (its states are orbits) or states that are not records, and `stateSpace` is refused with `sampleStarts`. Without the option nothing changes.

**Slicing by cone of influence.** `checkMachine(specification, { slice: true })` (`chisel model-check <file> --slice`, with `--engine chisel`) knows a state by the fields the checked laws can come to depend on and leaves the other fields out of the key, so states that differ only there are one state: a machine with a purchase part (`items`, `paid`) and a log part (`audits`, `note`) that no law reads is searched over the purchase part only (20 states become 5 in `test/machine-slice.test.ts`, with the same `held`). A field is kept if an invariant, goal, transition or the state schema reads it, if a guard, `commands` or a choice that decides which update runs reads it, or if the update of a kept field reads it (closure). A field is dropped only when the code was read to the end to prove it: one that is bounded (its schema has an invariant such as `max(9)`) or written by anything but a copy, a constant or a choice between such (so a counter, `n + 1`, stays) is kept, since it could fail to parse at a value the one representative of its states never takes. Where a law or the update cannot be read (a law taking the whole state, an opaque value, `ifUnchanged`), or the machine declares `requires` or `terminal` (their checks read whether any field changed), `liveness` (its graph needs every state), `columns` (they tabulate every state), `symmetry` (its states are orbits) or `interleavings` (the copies share one state), slicing is off: every field is kept, the answer is the one without the option, and `report.slice` is `{ kept, dropped: [], reason }`. Otherwise `report.slice` is `{ kept, dropped }`. The search is the same breadth-first search, so where both searches finish the answer and the shortest counterexample are the same (`maxStates` counts sliced states, so a limit that cuts the full search can leave the sliced one finished), and the counterexample is a run of the full machine (the first full state reached for each sliced key is the one expanded); `states` counts sliced states. The starts are searched in one queue (no start groups), and `slice` is refused with `--state-space` and `--jobs` above 1. Not applied to `proveMachine`, TLA+ or Lean output. Without the option nothing changes.

**A detailed machine against a coarse one (`abstracts`, `assumes`).** A purchase flow with an approval step is one machine, and from the purchase side only the approval's outcome matters (pending, approved, rejected); its inner states (draft, first approval done, second approval waiting, comments left) only multiply the purchase machine's states. Declare the coarse view and check that it is sound: `abstracts("Approval refines ApprovalOutcome", approval, outcome, { map: state => ({ outcome: c.choose(state.phase.$eq("approved"), "approved", c.choose(state.phase.$eq("rejected"), "rejected", "pending")) }) })` takes a state of the detailed machine to a state of the coarse one (a model expression, so a choice is written with `choose`; the coarse machine may be given as a `specifyMachine` result, whose `terminal` then names the outcomes). `checkRefinement(abstraction)` searches the detailed machine breadth first and answers `held` only when (1) every detailed start maps to a start of the coarse machine, (2) every reachable detailed state maps to a coarse state the coarse state schema takes (*total*), (3) every step of every outcome of every command, emitted commands and failed effects included, is a stutter (both ends map to one coarse state) or a step of some command of the coarse machine from the mapped state to the mapped state (the coarse command runs to its end, so its emitted commands count), and (4) every reachable coarse state the coarse specification calls `terminal` is the image of some reachable detailed state. `broken` carries `failure` (`start`, `not total`, `unsound step` or `outcome`). The first three carry the shortest detailed trace (`counterexample.commands`, `steps`; empty for a start) and, for an unsound step or a start, the coarse state or states involved (`counterexample.coarse`); `outcome` has no trace, since it is an absence, and lists the terminal coarse states no detailed state maps to in `unreached`: an approval that can go from `rejected` back to `draft` fails with `["reject", "reopen"]` and the step `{outcome: "rejected"}` to `{outcome: "pending"}`; a map that sends `secondWaiting` to a value the coarse schema refuses fails as not total with `["approveFirst", "requestSecond"]`. A limit (`maxStates`, `maxDepth`) stops the search from taking new states but not from checking the steps already reached, so a violation on the boundary is still `broken`. A cut-off search (`maxStates`, `maxDepth`, a limit of a run), a command of the detailed machine that fails (its transition throws, which `checkMachine` of that machine reports) and a command domain not all enumerated (`domainLimit`) answer `undetermined`, never `held`, unless a violation is found among what was tried (that is `broken`), since "no coarse command takes this step" and "no detailed state maps there" are shown only by every command and every state.

**Memory and exploration options of `checkRefinement`.** The refinement search keeps, for each detailed state found, its key and the way back to it, not the state and the steps that led to it: a state of plain data waits as its key and is read back when expanded, and the trace of a counterexample is rebuilt by running its commands again from the start, so every report is the one the search gave before. Measured on a deploy flow of five interchangeable tables (73,728 states, 737,280 transitions, refined onto none / some / all verified), the search that stored each state and its steps needed more than 96 MB of heap (it ran out at `--max-old-space-size=96` and passed at 112), and this one passes at 48 MB (and runs out at 40). Three options bound the rest, as `checkMachine` has them: `symmetry` (the same declaration as `checkMachine`'s) explores one detailed state of each orbit, which took the same machine from 73,728 states to 1,452 (and 6 tables to 3,300); the map must give the same coarse state for a state and for each permutation of it, and the machine's update must be symmetric, so the search holds both to a sample of the states it explores (the first 64 and every 1,021st) and answers `undetermined`, naming the state and its image, where they are not. `fingerprint: true` keeps a 128-bit hash of each state's key instead of the key (probabilistic: `report.fingerprint` is `{ bits: 128, collisionBound }`, counting every key hashed, the states looked up as well as those kept; the detailed trace of a counterexample is a real run, but a collision can hand a state another state's coarse image, so confirm a fingerprinted `broken` without the option; a collision can also make the search skip a state, so `held` and `unreached` hold unless that happened, as for `checkMachine`). `sampleStarts: n` (with `seed`, default 1) checks `n` starts drawn from `initialFrom` where the starts are too many to list, each on its own: a violation from one is `broken` with a real counterexample, and otherwise the answer is `undetermined`, never `held`, with `report.sample` holding `{ starts, candidates, seed }`. A check that holds a coarse machine in a field (`assumes`) takes only the limits (`maxStates`, `maxDepth`, `maxCommands`, `maxOutcomes`, `domainLimit`) from its own options: its `symmetry`, `fingerprint` and `sampleStarts` are about the larger machine.


To use it, give the larger machine a state field typed by the coarse machine's state and declare `specifyMachine(purchase, { assumes: [assumes("approval", abstraction)] })`. `checkMachine` then also runs the refinement check (once per abstraction and set of limits) and reports it in `report.assumes`, one entry per declaration: `{ field, name, detailed, coarse, status, states?, reason?, counterexample? }` (`states` is left out for `not run`) with `status` `held`, `broken`, `undetermined` or `not run` (`checkMachine(spec, { refinements: false })` leaves it out). The purchase result is conditional on it: a search that held is reported `held` only if every refinement is `held`; otherwise it is `undetermined` and `reason` says `held only if Approval refines ApprovalOutcome, which the refinement check answered broken (…)`. A `broken` over the coarse machine stays `broken`, but it is a run of the machine as written, which the detailed machine may not realise (the refinement is one direction: every detailed step is a coarse step, not that every coarse step is possible in the detailed machine). `test/machine-refine.test.ts` holds the purchase example: the purchase over the whole approval has 33 states, over the coarse approval 7, with the same `held` (and the same `broken` with the same reason for a purchase that may place an order before approval). What it does not check, and trusts: that the larger machine moves the field only by steps of the coarse machine, and that it allows every coarse step there (a larger machine that lets the approval be granted but never rejected still gets `held` from the refinement, which compares the detailed and the coarse machine, not the larger machine's enabled steps); a specification given to `abstracts` with `crashes` has its process deaths explored by the refinement check as it is by `checkMachine`; and `proveMachine`, TLA+, Lean and `checkInterleavings` refuse a specification that declares `assumes`, since they would report a result without the refinement answer. A machine that declares no `assumes` answers exactly as before.

`checkMachine` enumerates command values from their schema, then explores reachable states breadth first. A failing invariant or invalid state reports `broken` with the shortest *initial command sequence among explored paths* reaching it. An open command domain or a `maxStates` / `domainLimit` / `maxCommands` cutoff reports `undetermined`. `maxDepth` (`--max-depth`, default unbounded) bounds the length of the command sequences explored: a violation within it is `broken` with the usual shortest trace, a search that meets a new state past it is `undetermined` with `reason: "No violation within N commands; states remain beyond that depth"` (never `held`), and a state space no deeper than the bound is `held`. The states at depth N are still expanded, so a violation among their successors (a sequence of N+1 commands) takes precedence and is `broken`; only a new, safe state beyond N leaves the result `undetermined`. It belongs to `checkMachine` only: `--engine tla` refuses it and the `(interleavings)` report of a machine that declares them ignores it. `--only <name>` (repeatable) checks just the named invariants and transitions and `--except <name>` all but them, for both engines (names are unique within a machine; the two cannot be combined); a name no selected machine declares exits 2 with the known names, a machine holding none of the `--only` names is left out of the report, and the initial-state and state-contract checks are not selectable. `reaches: [c.reach("an order can close", state => state.phase.$eq("closed"))]` in `specifyMachine` names states some run must reach, since an invariant holds trivially of a machine that is stuck or over-constrained by its `requires`. `checkMachine` adds `reached: [{ name, status, trace? }]`: `reached` with the shortest commands to a state that satisfies it (`trace.commands` is empty when an initial state does), `unreached` only after the search was exhaustive, and `undetermined` when `maxStates`, `maxDepth`, `maxCommands` or `domainLimit` cut the search, or an invariant violation ended it before the goal was seen; it is never `unreached` from a cut-off search. A goal is read on the state after a command and everything it emits, as invariants are, and does not change `status`. `model-check` prints `reach <name>: <status>`, exits 1 while any goal is not `reached`, and `--only` / `--except` select goals by name too. Goals belong to `checkMachine` and `simulateMachine` (which can only say `reached` or `undetermined`): `checkMachineTla` and `--engine tla` (an `INVARIANT ~Goal` run would need one TLC run per goal and a negation of model expressions) refuse a machine that declares them. `held` means all commands from the declared finite domain and all reachable states were checked. No claim is made about commands outside the schema or states outside the declared initial states. The reducer is built from Chisel terms and expressions; external dependency calls are refused. Emitted commands are internal transitions, not I/O. `runMachine` validates input and output schemas, while the verification tools check invariants and transition properties; `maxCommands` bounds recursive emissions. This executes the checked model itself without a separate runtime implementation. `world` and `explore` below remain useful when input domains cannot be enumerated, but their successful walks are samples.

**Memory.** A state costs the search its key and the way back to it, not the state and its history. `checkMachine` keeps, for each state found, a compact key (a state of plain data, that is booleans, strings, finite numbers, arrays and plain objects, is written once with its key names interned, and two states share the key exactly when they are equal and their object keys come in the same order (a state read from the schema always does; a record with more than 4,096 distinct key lists writes its key names out, which costs space, not exactness); any other state, holding a bigint, a Decimal or a Temporal value, keeps its JSON text and its object, and is told apart by `deepEqual` as before), the parent state, the command and which of the command's outcomes it was. A state of plain data waits in the queue as its key only and is read back when it is expanded, and the commands and steps of a counterexample, a reach goal's trace and a lasso's prefix are rebuilt by running the commands again from the start, so every report is the one the search gave before. Measured on a deploy flow (a record of tables of four boolean flags, 65,536 states, measured in the pull request for #274), the live heap after a forced `gc` fell from 1,693 to 153 bytes per state (4 tables) and from 3,380 to 220 bytes per state (12 tables). `maxMemory` (bytes in `checkMachine`, megabytes in `--max-memory <megabytes>`) bounds the run: every 256 states expanded, and every 1,024 transitions, the search reads `process.memoryUsage().heapUsed` (and where it is past the bound and `gc` is exposed, collects and reads it again, since the figure counts garbage not yet collected, so a run may stop a little early), and past the bound it stops and answers `undetermined` with `states` the number reached and a `reason` such as `Reached maxMemory (… bytes, … in use) after reaching 41 states, 1 of them not yet expanded`, so a violation found before the check is still `broken` and a run that stays under the bound answers exactly as before. A runtime without `process.memoryUsage` refuses `maxMemory`. `fingerprint: true` (`--fingerprint`) is the opt-in for a run that does not fit even so: the seen set keeps a 128-bit hash of each state's key (as TLC does) instead of the key, so a state costs its hash and nothing else once expanded. The answer is then probabilistic: a state whose hash another state shares is never explored, so `held` and `unreached` mean "unless that happened", the report carries `fingerprint: { bits: 128, collisionBound }` (n (n − 1) / 2^129 for the n states and transitions seen, skipped ones included, on the assumption that the hash spreads the states evenly; the hash is not cryptographic), and `model-check` prints that `held` is not a proof. A counterexample is never in doubt, since it is a real run, though it may not be a shortest one. The default stays exact; `fingerprint` is refused with `liveness` (whose graph reads every state again), and neither option applies to `--engine tla`, `--simulate`, the `(interleavings)` check or the mutants' comparison with the original, which keep their own storage.

**Derived fields of a start.** A relation between fields of a start (a list `b` equal to a list `a`, a field `tables` that must be `h[cp]`) is met by chance when the fields are drawn, with a probability that falls with their number: two boolean lists that must agree are drawn right about once in 2^n, so 14 positions already fail with `drew no start that meets where in 1000 attempts`. `initialFrom: { schema, derive: { b: s => s.a }, where? }` names fields that are computed from the drawn ones instead: `schema` stays the whole state, the derived fields are left out of what is drawn and of the candidate count (so `domainLimit` counts the drawn fields only), each `derive` function is written like `where` and update (a term of the state, reading only the drawn fields, answering an expression), the value is set before the start is parsed, and `where` is checked on the full start. The listing for `checkMachine`, `checkMachineTla`, `proveMachine` and `toTla` sets derived fields the same way, so a machine with `derive` answers as the machine that draws the field under a `where` equality. A completed start is held to the whole `schema` (its object-level invariants too) and to the state. When `where` still rejects every draw (and the starts are too many to list), the error says how many starts were drawn and parsed and which fields `where` reads. A machine without `derive` is unchanged.

**Groups of starts.** Starts that differ in a field no command ever changes (a deploy flow's list of steps, its configuration) can never reach one another's states, so `checkMachine` searches them one group at a time and drops a group's states when it is done: the search holds the largest group, not the whole space. A field counts as constant only when the machine's update provably writes back what it read (`tag: state.tag`, or a `choose` both of whose branches do, in the state a command answers and in every effect's state and failure state); a field written any other way, a value read through a `bind`, a rebuilt object, is variable, so a machine the analysis cannot read is searched in one queue as before. The starts are grouped by the values of the constant fields, in the order a group's first start comes (the starts of `initialFrom` when they can be listed), and the report adds the groups' states and transitions and says `groups: { count, largest }` (`largest` the most states one group reached); a machine with one group has no `groups`. The answer is the one the single queue gives: a counterexample is the one the single queue finds first (the shortest, then the one from the earlier start, which is how a breadth-first queue orders states of equal depth), a reach goal's trace is the first one found and a goal found only after the violation is not reported, and a held report has the same `states` and `transitions`. What differs is only what a `broken` report counts: its `states` and `transitions` are those of every group searched through (each stops at its own violation), not of the queue at the moment of the first. Where an answer needs the whole graph (`liveness`, `columns`), a group is cut off by `maxStates`, `maxDepth`, `maxMemory` or a limit of evaluation, or the groups together reach more than `maxStates` states, the machine is searched in one queue and answers exactly as it did before, and so it does if a search of a group sees a state that differs from its start in a constant field (which the analysis rules out; it is checked all the same). Measured on a deploy flow of 3 tables of 4 boolean flags with 24 different lists of steps (24 groups of 4,096 states, 98,304 states and 1,572,864 transitions, measured in the pull request for #275), the live heap above the baseline, read after a forced `gc` every 4,096 map insertions, peaked at 18.6 MB in one queue and 1.5 MB by groups, in about the same time (78 s and 70 s). `chisel model-check --jobs <n>` (`checkMachineParallel(specification, { jobs }, run)` in `@toiroakr/chisel/verification`, where `run(index)` searches one group elsewhere and `checkMachineGroup(specification, index, options)` is what a worker calls) searches the groups in `n` worker threads, each loading the specification file again (a specification holds functions, which a thread cannot be sent) and sending back plain numbers; the winning counterexample and the goals' traces are then rebuilt by searching only the groups they come from, so the report is the same whatever `n` is. On 8 groups of 4,096 states it took 14.1 s with one job and 6.1 s with four. `--jobs` is only used with `--engine chisel`, without `--simulate` and `--mutate`. The number of groups is not limited: only each group's summary (a few numbers) is kept, and the report of the group a counterexample or a goal's trace comes from is searched again when the answer is written, so a machine whose starts form 340,000 groups answers (it overflowed the stack before), and 1,000,000 groups of two states took about 7.8 s and 0.9 GB resident in the pull request for #286.

**Interchangeable names.** A machine with several interchangeable items (tables named A, B, C, workers, accounts) explores every renaming of a state as a state of its own: a state with A in one shape and B in another has the same future as the one with the two exchanged. `specifyMachine(machine, { symmetry: [{ names: ["A", "B", "C"], keys: ["tables"], values: ["holder"], commands: ["table"] }] })` declares them: `keys` are paths in the state to an object or record whose keys are renamed (`tables.A` becomes `tables.B` under A→B), `values` paths in the state to a string (or, through `[]`, an array of strings) that is renamed, and `commands` paths in a command to a string that is renamed (`{ op: "advance", table: "A" }` becomes `{ op: "advance", table: "B" }`); a path is field names joined by `.`, with `[]` for every array element and `{}` for every value of an object, and a path that leads nowhere in the states and commands it is tried on is refused. Several declarations may be given, each of its own names (a name in two is refused), and the permutations are the product of theirs, at most 5,040. `checkMachine` then keeps, as the seen key of a state, the least key among the states every permutation gives (an exact comparison: a state that is not plain data keeps its least image to tell two with one text apart by `deepEqual`), so it explores one state of each orbit, and `states` and `transitions` count orbits. The queue holds the states the machine really reached, not the images, so a counterexample, a goal's trace and a stuck state are replayed from the start with the machine's own states and have the length the full search gives (the quotient's distance to an orbit is the shortest distance to any of its states, so a shortest run of the quotient is a shortest run of the machine; the states of one orbit may lie at different distances, and the search keeps the first it finds); the report adds `symmetry: { permutations }`. The reduction is the number of orbits, not one in n!: a state with two equal items has an orbit of half the size and one whose items are all equal is the only one of its orbit, so the deploy flow of the tests (each table is planned, applied one at a time and verified, and may be flagged) went from 96 to 52 states for 2 tables, 896 to 192 for 3 and 8,192 to 570 for 4, with the same `held`, and 5,376 to 1,152 transitions for 3. The declaration is checked, not trusted. Where it is written, `specifyMachine` holds every invariant, goal and terminal condition to the machine's starts and a sample of the state schema's values and their images under each tested permutation, and throws `Machine deploy declares a symmetry, but Invariant A is never flagged is not symmetric under A→B B→C C→A: it holds of … and fails of its image …; it names A` for a law that tells the names apart (one naming `state.tables.A`, or comparing a field with `"A"`), and for names whose images the state schema refuses; `liveness` and `columns` are refused with it, since their answers need every state. While the search runs, the first 64 states it expands and then every 1,021st (at most one state in every 1,021 beyond the first 64, so a large search pays little) are held to the same laws, and the update, the transitions and the preconditions are run on each of them and on its image under every permutation (under the permutations that exchange two neighbours, once there are more than 25 permutations): a different outcome, an update that fails for one and not the other, a transition that refuses one step and not its image, or a command or state whose image the schema refuses, makes the check answer `undetermined`, with `reason` such as `The declared symmetry does not hold: Command {"op":"advance","table":"A"} from {…} under A→B B→A: the update answers {…}, whose image is {…}, but for the image of the state it answers {…}`. This is a test on a sample, not a proof that the update is symmetric: a `held` report says the machine holds its laws on the orbits explored, on the condition that the declaration is true of the machine, and `chisel model-check` says so. A machine without `symmetry` is searched exactly as before. `symmetry` applies to `checkMachine` and its mutants; start groups (and so `--jobs`) are not used with it, since each group has a seen set of its own and two groups would count one orbit twice; the simulation, the `(interleavings)` check, replay, the TLA+ translation and the Lean proofs read the machine as written and ignore it.

**Speed.** `checkMachine` steps a machine 3.6 times faster than it did on the benchmark below, with every answer, counterexample and count unchanged. What the profile of `checkMachine` showed (a deploy flow of two tables of three boolean flags and two counters, 102,400 states and 1,228,800 transitions, `npm run bench:machine`) was the transition read again each time it ran: the generator that interprets the update expression, the walk of the invariants and preconditions, the parse of the state a command started from (a state the search itself took from an earlier step), a deep comparison with the bookkeeping for cycles, maps and sets, and the key written for a state a command left as it was. The search now compiles the update expression, each invariant and each `requires` into closures once (a model that calls a dependency or walks a list, and a run that asks for an observer, still take the general path, so they answer as before), compares plain data (objects of `Object.prototype` and arrays with no symbol key, hole or extra key, holding primitives and more of the same) without that bookkeeping and leaves anything else to the general comparison, orders ASCII text unit by unit (any text with another character goes through the NFC comparison as before), finds a state's key list by walking the names rather than writing them out, does not parse a state that equals the one the command started from, and does not write the key of a state equal to the one being expanded. These paths are installed by `src/machine-fast.ts`, which only the search imports, so a bundle that runs a model (`performSync`) carries none of it. `bench/model-check.ts` prints the states per second of the best of several runs (`BENCH_REPEATS`, `BENCH_COUNTER` for the size), so that a later change that slows the search is visible; it is not run by CI, since wall-clock numbers belong to the machine they were taken on. Measured on an Apple M3, Node.js 26.13.1, one run at a time: 3,902 states per second before, 14,219 after (best of three; the same `checkMachine` call, `npx tsx bench/model-check.ts`).

An invariant that is too weak lets a machine that has been changed in a harmful way stay `held`: with the guard `amount > 0` as the only thing the invariants rely on, `amount >= 0` is still `held`. `checkMachine(specification, { mutate: true })` (`chisel model-check <file> --mutate`) finds such guards by changing the machine's update one guard at a time: a comparison flipped (`>` to `>=`, `<` to `<=`, `==` to `!=`, and back), a whole-number constant moved by one, a conjunct left out of an `and`, or a whole `choose` guard deleted (the choice then always takes its `yes` branch). The report gains `mutants`, one entry per change, each classified and never guessed:

- `killed`: checking the changed machine is `broken` (an invariant, transition property, precondition or state contract fails), with the counterexample.
- `equivalent`: the changed machine reaches the same states by the same outcomes as the original over the same finite command domain (both are walked from the original's reachable states and every command, effects and deaths included), so it is no gap.
- `gap`: it differs, and every property still holds. The entry carries the mutation and the shortest commands after which the mutant answers differently from the original.
- `undetermined`: `maxStates`, `maxDepth`, `domainLimit`, `maxCommands` or `maxOutcomes` cut the search, or the original was not `held`, so the two cannot be compared. Such a mutant is then sampled with `simulateMachine`: a run that breaks a property kills it, and otherwise it stays `undetermined` with `not killed in N runs`, never a gap.

A broken original gets `mutants: []`, since a change to a broken machine proves nothing; `maxMutants` (default 100) bounds the changes tried, and `mutantsOmitted` counts the rest. Without `mutate` the report is exactly as before. Adding an invariant that needs the guard (`placed == false || amount > 0`) turns the `>=` mutant from `gap` into `killed`. The CLI prints one `mutant <status>: <change>` line per entry and, with `--mutate`, exits 1 when any mutant is a gap. It is chisel-engine only: `--engine tla` and `--simulate` refuse it, since the TLA+ engine would translate and start TLC once per mutant, and the equivalent class needs the two reachable graphs compared, which `checkMachineTla` does not build. Mutations run on the expression the machine is made of, so a machine whose `update` is not built from `choose` has none to change (`mutants: []`).

In CI, `chisel model-check <file> --mutate --strict` also fails if a machine has no changes to try, a limit omits any, or any change is still undetermined after sampling. Proved equivalent changes and gaps accepted with a reason are allowed. Without `--strict`, inspect the printed counts before relying on the result.

**Mutants written by hand.** The changes `mutate` makes are small and mechanical; a change that means something (a script that runs after the commit instead of before it, a start that ignores a flag) has to be written by whoever knows the machine. Name the place in the machine with `mutationSite(name, template, context?)`, which returns `template` unchanged, so the machine is the same with or without it, and write the mutant outside the machine: `checkMachine(specification, { mutants: { "script after commit": { "during script": replacement } } })`. A mutant names each site it replaces and what takes its place; a replacement that is a function (and no term) is handed the `context` written beside the site, for what a place was built from and the code writing the mutant cannot reach (`mutationSite("during script", during, { commit })`, replaced by `site => site.commit`). Declare a site once with `site<Context>(name)` to type that context on both sides: `const scriptSite = c.site<{ before: Tables; after: Tables }>("during script")` is called in the machine as `scriptSite(during, { before, after })` and in the mutant as `c.mutant(scriptSite, ({ before, after }) => …)`, whose argument is typed by the declaration (a mutant takes one entry, so `{ ...c.mutant(a, f), ...c.mutant(b, g) }` replaces two sites). A name may stand on several places, as one written in a loop does, and a mutant replaces each of them; one record or expression is named once, so naming it again under another name, or under the same name with another `context`, is refused. A site wraps an expression (a `choose`, a term), a record or a rule; a record is named leaf by leaf as well, since `ite` and `select` take a record apart and choose between its leaves, and a replacement that is a record gives each leaf its own (a leaf that is a constant has no identity to name and stays as written). A choice's condition can be a site as a whole or inside, and so can a rule inside `and`/`or`/`not`; a site in the `where` or `derive` of `initialFrom` changes where the machine starts. The report's `mutants` lists them first, in the order written, with the same four statuses, and `mutate` can be given as well to add the automatic changes after them (`maxMutants` does not limit the ones written). A mutant is meant to be **killed**: `gap` says every property still holds, so the invariants are too weak, and `equivalent` that the replacement changed nothing reachable, so the mutant was written wrong; both are what a test asserts against. A name the machine does not declare, or a mutant naming none, is refused. With `sampleStarts` a mutant is `killed` by a violation the sampled starts show, and otherwise `undetermined`, never a gap.

**Accepting a gap.** A gap `mutate` finds that is fine as it is can be written down with its reason: `checkMachine(specification, { mutate: true, accepted: { "<description of the change>": "why it is fine" } })` (`chisel model-check <file> --mutate --accepted accepted.json`, a JSON object of the same shape). The reason must not be empty. The mutant stays a `gap` and carries `accepted`; the CLI prints it as `mutant gap (accepted)` and leaves it out of what fails the run. An entry that matches no gap in the run (the change is gone, or something now notices it) is listed in `acceptedNotUsed` and printed, so a stale entry does not stay; nothing is listed where the changes were not all judged (the machine is broken or did not hold, `maxMutants` left some out, or a mutant is `undetermined`), since the entry may name one of those. The CLI takes one file for one machine: with more than one machine in the file, select it with `--name`.

## Explaining what a check guarantees

`held` says the laws held over the states searched. It does not say which mistakes those laws would catch, or under what bounds. `chisel explain <file>` (`explainMachine(specification, report)` in `@toiroakr/chisel/verification`) runs the check and states the result from what it observed:

- each invariant, transition and precondition in words, with its evidence: `exhausted` (every state the search reached), `sampled` (only some starts), `assumed` (rests on a declared symmetry or an unproved refinement), `refuted` (a counterexample names it) or `unestablished` (a limit cut the search), together with the law's `description`, `authority` and `limits` notes;
- goals (`reach`) no run reached, since a machine that cannot get there shows nothing about it;
- with `--mutate`, how many changes to the update no law noticed, each named;
- with `--mutate`, which declared law rejected each change first (`claim.noticed`: a change that breaks several laws is listed under the first one the check named, a law none rejected says `none of the changes was rejected by this law`), the changes only something else refused (`noticedElsewhere`, such as the state schema's own constraints or a liveness check), and each gap worded as a sentence (`gapSentences`): `if the guard $.x > 0 used >= instead of >, nothing would notice`;
- with `--examples` (`explainMachine(specification, report, { examples: true })`), the cases it found of each invariant and precondition: a state the invariant allows (none when the search found no state it holds in) with the commands that reach it, and for each precondition a command it accepted and one it refused, each with the state before and after, counting the commands a transition emits. A precondition no examined state accepted is listed under vacuity only where the search was complete: every state reached within 200 states, every command value enumerated, every effect succeeding, and no run cut by a limit. The effects of a command are only tried succeeding, so a precondition that holds only after a failed effect is not called vacuous; the scope names whatever kept the search from being complete;
- the bounds of the search, and what was not checked, such as a machine with no liveness law.

A claim never reads as universal: a bounded result says how many states it covered.

A report written about the result (by a person or by an agent) can claim more than this. `chisel explain <file> --lint report.md` (`lintOverclaims(text, explanation)`) reads the report one sentence at a time and exits 1 listing each sentence that says `no bugs` or `bug-free`, uses a universal word (`always`, `never`, `every`, `all inputs`) without saying what the search reached, or names a law whose evidence is `sampled`, `assumed`, `refuted` or `unestablished` without saying so (a sentence is matched to a law by the law's whole name). With several machines in one file, `--name` picks the one the report is read against.

The package also ships an agent skill for this conversation, [`skills/chisel-explain/SKILL.md`](skills/chisel-explain/SKILL.md): it starts from the explanation, has the reader say which bug classes matter and judge the example cases, goes through the changes no law noticed, ends with the unchecked list and lints the written report. It also says how to draw for the reader: which diagram kind answers which question, how to fold thirty thousand states into a view of a few stages, what to do when a diagram is refused above the node limit, which questions to put to the reader about each state and arrow, and how to say what each arrow's condition means: from the specification's own names (`conditions`), `describe` texts and `labels` first, which chisel prints on the arrows and in a table of definitions, and only for an arrow the specification does not word, as sentences beside the figure, not on its arrows (the whole set of alternatives and their count, with a code such as `s10100` decoded from the specification, or flagged as undescribed, instead of copied, in the specification's own terms), with a suggestion to name or describe it so the next run needs no summary. The figure and its legend are drawn as chisel prints them; their language comes from the specification's `describe` and `labels` texts, never from the agent rewriting them.

A table of states and commands is hard to read as text. `chisel diagram <file>` (`diagramMachine(specification, options)` in `@toiroakr/chisel/verification`) explores the machine and writes its reachable states as a Graphviz DOT graph (`dot -Tsvg graph.dot -o graph.svg` draws it): each state is a node, each command an arrow labelled with its tag and, where `requires` declares one, the precondition in the words `explain` uses. A command that leaves the state as it was is left out (`--show-refusals` lists it, marked `(no change)`). A command that changes the state but not the node (because of the view) is one loop arrow on that node; all the commands that leave a node where it is are one loop arrow, one command to a line, so a node never carries several loops that would overlap. The DOT output colours a box by what the model says of it, never by its name: blue where the machine starts (the box the arrow from the dot enters), grey for a state it passes through, green for an end (no command leaves it to another box; a box that only loops back to itself is one), red for a box that breaks a law, and a dashed outline, keeping the colour of its role, for a box also reached when a write fails or the process dies; a loop and its label are amber, an arrow of a failed write red and of a death grey and dashed. The model has no mark for "a failure end" apart from those (a command named `fail` is a name like any other, and an end reached by it is green like `done`), so no further colour is drawn. Long labels are broken into lines, a loop hangs to the east of its box (below it in the deepest rank, where no arrow comes in or goes out), and the fonts are monospaced, a list that starts with the slab-footed IBM Plex Mono and goes on through JetBrains Mono, SF Mono and Menlo to the generic monospace, so a machine without the first still draws in the next it has. `--legend only` is a key of samples in the same colours, with a row for each colour the figure uses.

- **Folding states.** Without a view every state is a node, written as its values alone (`issued, 2, 1` for a record state, in field order, with no `field=` in front; JSON for any other value), and the diagram is refused above the node limit (`--max-nodes`, default 60) with a message naming the ways out: a view or a higher limit. `--view phase` (the option `view: state => state.phase` in the library; the CLI takes comma separated state fields) folds the states by the value of the view, so an order with a hundred quantities reads as its few phases. Exploration is capped by `--max-states` (default 10000), counted before the view folds them.
- **Violations.** A state that breaks an invariant, or a step that breaks a transition law or a precondition, is styled `violated`, and the arrows of the shortest run to the first one (a step that changes nothing is such an arrow only with `--show-refusals`, which lists it on the loop arrow of its box with the same `counterexample N -` label) are labelled `counterexample 1 -`, `counterexample 2 -` and so on (a folded node can make the run use one arrow more than once: `counterexample 1, 3 -`). `diagram.violations` lists the reasons, and the CLI prints each as a `// violated:` comment after the diagram, and each note (`diagram.notes`) as a `// note:` comment; with several machines each figure is headed by a `// <name>` comment.
- **Effects that fail or die.** An effect that fails (and, with `crashes`, a command that dies) is an arrow labelled `<command>, <effect> failed` or `<command>, died ...` to the state the machine is left in, and that state node is drawn with a dashed outline (unless it also breaks a law, when it is styled `violated`).
- **Wording and the legend.** A value of an enum declared with `labels` (a top-level field of the state, or the state itself when it is an enum) is written as its label, and a top-level field's `describe` text is used in the legend line that says what the values in a box are (`the values in a box are step, count (how many ran), in that order`); a field below the top level that a condition reads (`h0.A`, an entry under a top-level object or record) is worded the same way in the arrows and in the `// guard` lines: by its enum labels, else by its `describe` text, else by the nearest described parent's text followed by the rest of the path (`table shape (A)`), and by its path where nothing describes it (the box values and the legend's field list still name only top-level fields). The diagram carries a `legend` block (`legend: "inline"`, the default; `"none"` or `false` leaves it out; `"only"` makes the text the legend alone as a DOT graph, to be drawn as a separate image; the result's `legend` holds that standalone source whichever is chosen, and `chisel diagram --legend inline|none|only`, `--legend-out <file>` and `--legend-text <json file>` do the same on the command line), a key with one entry per mark the diagram uses and none for a mark it does not, each mark drawn as itself with its meaning beside it: a box (a state the machine reaches, and what the values in it are), an arrow with a command name (running the command moves the machine from the box it leaves to the box it points to; present whenever the diagram has an arrow), `command [field = value]` (the same command can lead to different boxes, the bracket, or the lines under the command, say what must hold), `command all of a, b` (present where a condition has several members: `all of` lists conditions that must all hold, `any of` conditions of which at least one must hold, a group inside a group indented below it), `command [name]` (present where an arrow is worded by a named condition: the table of definitions says what the name stands for), `…` as the last member of a group (only with `--guard-limit`: the group lost members, the first clause is reduced to the field that tells the arrow from the others, and the whole condition stays in the arrow's `// guard` line; the sample is `command all of a = b …`; a condition within the limit is written whole), `counterexample N -` (the arrows of the shortest way to a red box), a blue box (where the machine starts), a green box (an end: no command moves the machine out of it), an amber loop arrow (the commands that leave a box as it is, one to a line; one legend row for each form the figure has: `command` changed only what the view hides, `command (effect failed)` stopped at a failed write, `command (died)` died, `command (no change)` was accepted and changed nothing, drawn with `--show-refusals`), a dashed box (also reached when a write fails and the run stops there) and a red box (breaks a law). `legendText: { plain, initial, terminal, fields, arrow, guards, groups, definitions, cut, counterexample, loop, loopsFailed, loopsDied, loopsUnchanged, stopped, violated }` replaces the English wording of those lines (`chisel diagram --legend-words` prints the English wording as a JSON object under those keys, for translating into the language of the page and passing back with `--legend-text`; `{fields}` in `fields` stands for the list of the box's fields, and a key left out keeps its English line); the sample on each arrow (`command`, `command [field = value]`) is fixed. A state diagram is DOT text: `dot -Tsvg x.dot -o x.svg` draws it (Graphviz is needed), and the colours and fonts are in the text, so there is no configuration to pass. No box is greyed out, since the exploration draws only states some input reaches.
- **Guards are written whole, as a structure.** A condition on an arrow is the whole of it by default, reduced to what tells the arrow from the others leaving the box (a field the arrow does not turn on is not written). A condition of one member stays on the command's line (`advance [stocked = false]`); one of several members is a heading, `all of` (every member holds) or `any of` (at least one holds), and one line per member, a group inside a group indented below it, so how far each connective reaches can be read at first sight (`advance`, then `all of`, then `  stocked = true`, `  paid = true`). Every guarded arrow also gets a `// guard s1 --> s2: <command>` comment line after the arrows, followed by the same lines on comment lines (`//   all of`, `//     stocked = true`), or `// guard s1 --> s2: <command> [<member>]` for one member. `--guard-limit <n>` (`guardLimit` in the library) cuts a condition longer than n characters on the arrow at a group boundary: whole clauses are kept while they fit, the first one reduced to the field that tells it from the other arrows where it alone is too long, and a `…` line ends each group that lost members; the `// guard` line keeps the whole condition, and writes each value an enum's `labels` words as its label followed by the value itself in brackets (`field (unique) [s10100]`), so a counterexample or a `chisel docs` table that prints the value can be matched to the condition; the arrow text keeps the label alone, and a value without a label is written as it is.
- **Named conditions.** `specifyMachine(machine, { conditions: { "existing data may not fit the new schema": state => state.tables.$any(…) } })` gives a condition over the state and the command a name, written once by the author of the specification (a record keyed by the name rather than a free `named(name, condition)` function: the condition is typed against its machine as `requires` is, and a name cannot be given twice). For every state and command an arrow was drawn from, the diagram evaluates each named condition as one more true-or-false field; where the names alone tell the arrows of one box and one command apart, the arrows are worded by them (`advance [stock is missing]`, `all of` / `not stock is missing` / `payment is missing`; a name that is false is written `not <name>`), and otherwise the fields are used as before with the names among them. A table of definitions, one `name = condition` line for each name an arrow is worded by (`diagram.definitions`, a box beside the legend in the figure, and `// definition <name> = <condition>` comment lines), says what each stands for; a name no arrow shows is left out. A name may not start with `not ` (an arrow writes a condition that does not hold as `not <name>`, so such a name would read like the negation of another). A name is written with single spaces and none at either end (a line break, a tab or a doubled space would be changed on its way to the diagram, so two names could read alike), and a condition is a comparison or a combination of them (`state.paid.$eq(true)`, not the bare `state.paid`), since a definition could not say what a bare term stands for; `specifyMachine` refuses both. Wording a condition so that a reader can follow it is thus the specification's work, written once, and not a summary written again for each arrow.
- **Exclusive and exhaustive arrows.** For every box and command with two or more arrows, `diagram.checks` (and a `// check <box> / <command>: 16 states, 8 + 4 + 2 + 2 take the arrows, overlap 0, uncovered 0` comment line) counts the states and commands the arrows were drawn from, how they split between the arrows, the ones for which the conditions *as drawn on the arrows* hold for two or more arrows (overlap) and the ones for which they hold for none (uncovered), each with one example. The count is over the states the exploration reached, since a state it never reached has no arrow to compare; and it reads the conditions as drawn, so a condition cut by `--guard-limit` can overlap or leave a state out where the whole one cannot, and that is what the report is for. An overlap or a gap is also a `// note:` line (`advance from start: the conditions drawn on the arrows overlap for 8 of 16 states, for example step=start, paid=true, … satisfies those of the arrows to done and to pending`), so the CLI prints it after the diagram. A state where the command is accepted and changes nothing (the `(no change)` loop, grouped apart and drawn only with `--show-refusals`) is counted as an overlap, with the arrows' states left out of `states`, where a condition drawn on an arrow holds for it too, since the arrow then does not tell it from staying. Where the same state and command lead to different boxes, or more than 20000 states lead along one arrow (or along the `(no change)` loop of the same command), the group is `not checked` and says why.
- `--out <file>` writes the diagram to a file (for example a `.dot` file, drawn with `dot -Tsvg`), and with several machines in one file `--name` picks one.

The diagram draws what the exploration reached and is not a claim that the laws hold; a draw is cut off, never partial: where a limit stops the exploration the diagram is refused instead of drawn from the states seen so far.

### The choices of a model as a flowchart

`chisel diagram <file> --kind flow` (`diagramFlow(implementation, { coverage })` in `@toiroakr/chisel/verification`) draws each `model()` of an implementation as a Mermaid `flowchart`: every `choose` is a diamond holding its condition in the words `check` uses, its `yes` and `no` outcomes are the arrows, and each result is a box (`result=add(1, 0), effects=[]`). A model with independent parts (fields of its answer that read nothing of one another), or with a `map` or `fold`, is drawn as one flow per part and per iteration body, so the boxes are the ways `check` counts and they add up rather than multiply; any other model with several choices draws the later one under each outcome of the earlier one. The CLI runs `check` first and passes its `measures.rules` as `coverage`: a way no example takes (`gap`, `answer owed`) is drawn dashed in red, and one no input can take (`no row owed`) greyed out, so a reader sees at a glance which outcomes the examples never reach. Every implementation of a behavior is drawn (several are written as separate fenced `mermaid` blocks, since one block holds one diagram). A decision written with guards instead of `model()` is named in a `%% note:` and not drawn (an implementation with no model at all is refused, naming them). The diagram is refused above `--max-nodes` (default 40), and `--behavior` picks one behavior in a file with several.

`chisel diagram <file> --kind table` (`wayTable(specification, { coverage })` in `@toiroakr/chisel/verification`) writes the same ways as a Markdown table, one row per way of each case of the input: the case, the condition that selects the way (in the words `check` uses, `$.big == true holds`), the result, and whether an example row takes it. Where the diagram of a model that answers case by case has no condition to show, the table still says what each case answers, and a case whose object schema carries `.describe("…")` is worded by it in the condition of a way the case's model does not choose between (`any input of this case` is written only where nothing describes the case; a way chosen by a `choose` keeps its guard text). The result is written as the answer's own value (`"keep"`, `verdict="keep"`), with `effects=[…]` after it only when the model emits some. The last column reads `measures.rules` as the diagram does (`a row takes it`, `no row takes it`, `a row takes it, its answer is not written`, `no input can take it`, `not decided`, and `not measured` for a way `check` left out); a case the model cannot be read from says so in its condition (`not written as a model, so the condition is in code the table cannot read`) and counts the rows of that case instead. An input case with no implementation case, or one still a `todo`, is a row of its own, so an input no rule covers shows. Every implementation of a behavior gets a table under its own heading, `--max-nodes` limits the rows (default 200), and the table is refused past it.

`chisel diagram <file> --kind examples` (`exampleTable(examples)` in `@toiroakr/chisel/verification`) writes the rows of `c.examples` as a Markdown table for each case of the input, with only the fields that change from row to row as columns (`given.quantity`, `expect.result.total`; a record is taken apart into its leaves). In a case with two or more rows, a field with one value in every row is written once above the table; a case with one row keeps every field as a column (`Same in every row: given.currency = "JPY"`), a field a row leaves out (such as the answer of a `todo` row) is a dash and stays a column, a key that is not an identifier is written in brackets (`given["a.b"]`), `--max-nodes` limits the rows written (200 by default), and a row whose answer is still a `todo` is named under the table with its reason. Cell values are written as the TypeScript `generate` prints them, so a decimal, a date or a list reads as it is declared.

### The data of a behavior as an entity-relationship diagram

`chisel diagram <file> --kind data` (`diagramData({ name: schema, … })` in `@toiroakr/chisel/verification`) draws what the schemas declare as a Mermaid `erDiagram`. An object is an entity and a sum is one entity per case (`Payment@card`), each carrying the tag it is told apart by (`literal kind "'card'"`). A field is a row of its entity with its type and, in its comment, what bounds it in the words `check` uses (`string id "length($) >= 1"`, `enum tier "one of 'basic' (default), 'gold' (10 percent off)"`, `may be left out`, the field's `describe` text). An object a field holds, a list or record of objects and a sum field are edges (`||--||` one, `||--o|` optional or one of the cases, `||--o{` many); a `data()` object held by several fields is one entity. A list of plain values stays a row (`array tags "of string"`). An invariant relating several fields has no row to sit in, so it is a `%% note:`. The CLI draws the input, result and effects of every behavior in the file in one diagram, and refuses above `--max-nodes` (default 40) naming `--behavior` and the limit as the ways out.

### A counterexample as a sequence diagram

`chisel model-check <file> --out-sequence <file>` (`diagramTrace(counterexample, { name })` in `@toiroakr/chisel/verification`) writes each counterexample as a Mermaid `sequenceDiagram`, so a violation reads as a story instead of JSON. Each command is an arrow from `caller` to the machine; each effect the command ran is a round trip to a participant of its own (`succeeded`, or `failed` ending in a cross); a death is a note (`the process died after 1 effect`); the state fields a command changed are a note (`reserved: false → true`); and the reason the run broke (the invariant or transition it violated, an effect that failed, a state that could not be left) is the last note. A lasso (a liveness counterexample) says where the run repeats from. The run still fails as before and the diagram is written beside the report; several counterexamples put the machine name before the extension, as `--out-itf` does. It is refused above `--max-steps` (default 60), and `--engine tla` keeps its trace as TLC wrote it, so it has none to draw.

`diagramStyle` (`@toiroakr/chisel/verification`, also shipped as `skills/chisel-explain/mermaid.json`) is the Mermaid configuration the flow, data and sequence diagrams are drawn with (`mmdc -c`), not the state diagram, which is Graphviz DOT: plain-text labels and a white patch behind an arrow's label. `npm run check:render -- <file.mmd>` draws such a diagram with it in headless Chrome and fails when text sticks out of its box or an arrow does not reach a box.

## Reviewing verification assumptions

Collect the checks you run in a TypeScript module. Give each check a stable name. For example, a file `evidence.ts` can export this report using the machine specification from your project.

```ts
import { checkMachine, verificationEvidence } from "@toiroakr/chisel/verification";
import { order } from "./order.spec.js";

export const evidence = verificationEvidence({
  orders: { kind: "machine", report: checkMachine(order, { mutate: true }) },
  clock: { kind: "assumption", reason: "The host supplies a monotonic clock" },
});
```

```sh
chisel trust evidence.ts > reviewed.json
chisel trust evidence.ts --baseline reviewed.json
```

Review the first output before committing it. The second command exits 1 for an added assumption or a changed reason and lists removed assumptions too. `compareTrust(current, baseline)` compares the same records in memory. It compares the supplied trust decisions only. Keep running the checks themselves in CI, since a failed replay or a missing check can leave the assumptions unchanged.

Use `kind: "external"` with an `implementation` from `c.external`, or `kind: "lean"` with a `report` from `proveProperty` or `proveEquivalent`. A proved result includes its axioms and actual hypothesis statements. Machine reports include accepted mutation gaps, fingerprints and unproved refinements. For a machine using symmetry, also pass its original `symmetry` declaration alongside the report. Use `simulation`, `replay` and `protocol` with their reports to keep the samples and checks of actual code visible beside proofs. Only checks and boundaries you supply are included. An external service's name and justification cannot detect a change in its implementation.

## Invariants a world keeps

Examples show that each behavior answers as its rows say. Some properties hold of a record only because the guards of several operations keep them together, and no single guard says so: a purchase order never receives more than it ordered because receiving checks what is open and changing the quantity checks what is received. Leave out either check and every example of each operation still passes, yet create, approve, issue, receive 3 of 8, then change the quantity to 2 reaches an order that has received more than it ordered.

A world declares the state its operations share, the states it starts from, the operations that move it, and what must hold of every state they reach, apart from the state's type: the type says what a state may hold, an invariant what a reachable state does hold.

```ts
type State = c.Infer<typeof Orders>;
type Order = State["orders"][number];

const purchasing = c.world("purchasing", {
  state: Orders,
  initial: [{ orders: [] }],
  operations: [
    { implementation: creating, input: (state, draw) => ({ kind: "create", id: `po-${state.orders.length + 1}`, quantity: draw.int(1, 10) }), next: appended },
    { implementation: receiving, input: (state, draw) => onOneOrder(draw.pick(state.orders), draw.int(1, 10)), next: replaced },
    { implementation: counting, state: "state" },
  ],
  invariants: [
    c.invariant<State>("no order receives more than it ordered", state => state.orders.$all(order => order.received.$lte(order.quantity))),
  ],
  transitions: [
    c.transition<State>("no order is lost", (before, after) => after.orders.$length().$gte(before.orders.$length())),
    c.transition<Order>("a closed order stays closed", { each: "orders", by: "id" }, (before, after) =>
      before.status.$ne("CLOSED").$or(after.status.$eq("CLOSED"))),
  ],
});

const report = await c.explore(purchasing, { runs: 100, steps: 20, seed: 1 });
```

An invariant is a condition over the state, written with the term operators as a guard is, or a model expression answering a boolean when it needs `fold`, `bind` or `plus` to say; a transition relates the state before an operation to the state after it, as an action property `[][P]_vars` does in TLA+: a step that leaves the state as it was is not held to it. With `each` and `by`, a transition relates one record before and after: the records at the field `each` names are paired by their field `by` (or, in a record, by their keys), as `\A id : orders[id] … orders'[id]` pairs them in TLA+, and each pair that changed is held to it; a record only before or only after is not paired, so that one disappearing is said by a transition over the whole state. Keys are compared as values, so a key may be an object, and a step whose state before or after holds two records with one key breaks the transition, since it cannot tell which record became which. `world` refuses a transition whose `each` reaches no array or record of the state, or whose `by` the records do not declare, since it would find no pair and hold of every walk. A property of how a state may change can also be an invariant of a state that keeps its history (received quantities that equal the receipts recorded); a transition says what needs the change itself: a status the state machine has no arrow to, a field that changed without a revision, a posted record that disappeared. An operation either acts on the whole world, taking the state at the input field `state` names and answering the next one at the same field of its result (an answer without the field, a refusal, leaves the state as it was; one holding it, even as `null`, is checked as the next state; `world` refuses an operation whose input or result declares the field in no case; a sum's discriminant may be the field, the state then naming the input case it is handed to) while the rest of its input is drawn at random, or acts on part of it, such as one order, with `input` building its input from the state through `draw` (`pick`, `int`, `value` of a schema; undefined when there is nothing to act on) and `next` placing the answer back in the world. Both are handed a copy of the state, which they may change in place: the state before the step is kept for the transitions.

`explore` first checks every invariant of every starting state (a broken one is reported with no steps and `runs: 0`), then starts each of `runs` walks from one of the starting states and takes `steps` operations chosen at random, so it only ever checks states the operations reach. At every state it checks the state's type and every invariant, and across every step every transition. The report is `held`; `broken` with the invariant broken (or the operation that failed) and the steps from the starting state, each with its operation, input and the state before and after; or `undetermined` with a reason when nothing broke but an operation never ran (it had nothing to act on in any state reached, or no step chose it) or was reached where a case is still `todo` or implemented outside Chisel, since the walks said nothing about it. It says how often each operation ran, moved the state, had nothing to act on (`skipped`) and could not be run (`pending`). `runs` and `steps` must be positive integers. A broken walk is shortened before it is reported: each step records the random numbers it drew, and steps are dropped one at a time while the rest, replayed with their numbers, still break the same invariant. The same `seed`, an integer from 0 to 4294967295 (1 by default), draws the same walks. A walk that finds nothing is evidence, not a proof, as sampled successes never are.

## Composition

`c.compose(name, [firstImplementation, secondImplementation, ...more])` connects behaviors the way Souther's `>->` does: of the cases a stage answers, those the next stage takes as input flow on to it, and the rest depart the main line and are answered as they are. It takes the stages' implementations and returns the composition's declaration and its implementation together.

```ts
const [quote, quoteImplementation] = c.compose("quote", [validateImplementation, priceImplementation]);
// validate: order -> valid | invalid, price: valid -> quoted
// quote: order -> invalid | quoted

export const quoteSpec = c.spec("quote", {
  examples: c.examples(quote, { /* rows expecting quoted, and invalid */ }),
  implementation: quoteImplementation,
});
```

A stage need not be written yet: `generate` prints an implementation whose every case is `c.todo(...)`, so a composition can be declared and given examples before any stage is implemented. A stage Chisel will never run, one answered by another service, is `c.external(behavior, reason)`: it is not `todo` (nothing is owed), and `check` reports the rows it cannot run (`incompleteness`, printed as rows it could not run) and leaves the verdict `undetermined`; the production code is checked with `c.test` instead.

The composition is an ordinary behavior, so a row may expect a case that departed at an early stage, which no stage's own examples can state. A stage may itself be a composition's implementation. The stages must name their cases by one discriminant; a case that would both depart one stage and be answered by a later one is refused, since a value cannot say which rail it is on. A case that flows on must not carry a field the next stage does not declare, at any depth (`validate answers @valid.total, which price does not declare`), nor a case of a nested sum the next stage does not declare (`@valid.payment@card`); and a field the next stage requires must always be answered (`validate does not always answer @valid.total, which price requires`), so leaving it out or answering it only as optional is refused too. The next stage would refuse such a value the first time the composition runs, so it is refused when composed instead. The same holds for types: every value the first stage may answer must be one the next stage takes, so a leaf of another type (`validate answers @valid.total as number, which price takes as integer`), a container of another kind, a literal of another value, a string where the next stage takes one literal, or an enum where it takes an enum missing one of its values is refused, while an integer where it takes a number, a decimal where it takes a decimal keeping at least as many digits, or a literal where it takes that literal's type, is accepted. Invariants are left to run time: an `int()` answered where the next stage takes `int().min(1)` composes. A literal is the exception, since it has only one value: it is parsed with the next stage's schema, so `literal(0)` answered there is refused. A departed case stays departed through the later stages. Effects and dependencies are united. A composition has no arms or ways of its own, so those measures are `not applicable` for it; its adequacy is measured over its own input and result cases.

## Conformance

`test` runs the human-approved examples against an external controller or service. This keeps model evaluation separate from checking whether infrastructure code conforms to the model. It returns the rows whose answer disagreed and the rows it skipped because their answer is still `todo`, so a test can choose whether an open answer may pass:

```ts
it("the order API answers as the examples say", async () => {
  expect(await c.test(cancelOrderExamples, callOrderApi)).toStrictEqual({
    failures: [],
    skipped: [], // drop this line to let rows still marked todo pass
  });
});
```

Before calling the subject, `test` validates the row's input, expected result and expected effects, including their invariants and any applicable `ensures` clause. The answer must also satisfy the result/effect schemas and `ensures`, even when the row expects only `caseOf(...)`. Invalid values and exceptions are reported as failures of that row. An unanswered row is skipped without calling the subject.

When each row needs its own database setup or transaction, the caller can own the loop:

```ts
for (const row of cancelOrderExamples.rows) {
  await arrangeDatabase(row.name);
  const outcome = await c.evaluate(cancelOrderExamples, row.name, callOrderApi);
  expect(outcome.status).toBe("passed");
}
```

`evaluate` returns `{ name, status: "passed", actual }`, `{ name, status: "failed", message, actual? }`, or `{ name, status: "skipped", reason }`. A failed row includes the answer when the subject returned one. A missing row name throws `SpecificationError` instead of silently skipping the test. `test` uses the same evaluation and keeps its existing `{ failures, skipped }` return shape. Neither function runs `with` or `fakes` against production code; the subject and the caller provide that environment.

## Comparing a model with the function it replaces

`c.compareWith(implementation, { reference })` runs the model and an existing function on every input the behavior's schema holds (booleans, enums, bounded integers, the cases of a sum) and returns `{ compared, mismatches }`, each mismatch being `{ input, model, reference }`: the input and what each side answered, the model's read through `project`. Neither name says which side is right, since the model may be the documented intent and the reference the code under test, or the reference the code a model is written to replace (`expected` and `actual` are the earlier names of `reference` and `model`, and are still there). `project` reads the model's result as the reference answers (the whole result when left out), `where` narrows the inputs to those the real code can receive, and `deps` passes the dependencies a model declares. `deps` is one fixed value for each dependency, not a list of them. `limit` (100000) counts the inputs the schema holds before `where` narrows them, `-0` counted where a number takes it. A schema that cannot be listed whole (a free string, an unbounded number, a record, more inputs than `limit`) throws instead of skipping the field, since a skipped field would make the comparison look complete. `reference` and `project` answer values (a promise is refused, with `compareWithAsync` named), and a model, reference or projection that throws names the input it threw on.

```ts
const report = c.compareWith(classifyOwnershipImplementation, {
  reference: input => realClassify(toRealArguments(input)),
  project: result => result.outcome,
});
expect(report.mismatches).toStrictEqual([]);
```

Code that answers a promise (a command line parsed, a file read, a client called) is compared by `c.compareWithAsync`, which takes the same options and answers a promise of the same report. `reference` and `project` may each answer a promise, `deps` are taken as `perform` takes them (a function dependency may answer a promise), and the inputs are run one at a time, in order, each side awaited before the next input, so code that shares a directory or a server is never run twice at once. `where` still answers `true` or `false` at once.

```ts
const report = await c.compareWithAsync(classifyOwnershipImplementation, {
  reference: async input => (await runRealCommand(toArguments(input))).outcome,
  project: result => result.outcome,
});
```

`c.inputsOf(implementation, { where, limit })` (a behavior works too) lists the inputs those two run, in the order they run them, for a harness that drives the code itself. `c.valuesOf(schema, { where, limit, negativeZero })`, also exported from `@toiroakr/chisel/verification`, lists every value of any finite schema and throws as `compareWith` does where the schema cannot be listed whole; it leaves `-0` out unless `negativeZero` is set. For a machine whose commands `checkMachine` and `replayMachine` list whole, `valuesOf(machine.command, { negativeZero: true })` is that list, in their order. Enumeration has a separate bounded candidate-work budget for refinements and refuses an incomplete listing rather than returning a sample.

## Asserting in a test that a model is verified

`import "@toiroakr/chisel/vitest"` (once, in a setup file or a test file) adds Vitest matchers that print the reason and the counterexample, one field per line, instead of leaving a report to be read as JSON:

```ts
expect(implementation).toBeVerified();      // or a report from verify(); names the decision, the clause and the input
const report = checkMachine(spec, { mutants });
expect(report).toBeHeld();                  // on failure, the counterexample command by command
expect(report).toKillAllMutants();          // on failure, each surviving mutant and the commands that show the difference

expect(await replayMachine(machine, service)).toHavePassed();  // also followRuns, checkRecovery, checkConcurrency, replayRecording
const sampled = simulateMachine(spec, { runs: 1000 });
expect(sampled).toFindNoViolation();        // a sample never answers `held`, so `toBeHeld` is not for it
expect(sampled).toReachEveryGoal({ atLeast: 10 }); // on failure, the goals too few runs entered
```

`toHavePassed` fails for `undetermined` too, with its reason, and prints the first failure whole and the reasons of a few more. `toReachEveryGoal` reads the goals a specification declares in `reaches`, from any report that lists them; `atLeast` counts runs, which only `simulateMachine` and `followRuns` draw. Both throw for a promise, so a forgotten `await` does not pass.

`toKillAllMutants` counts a mutant as killed only when a property fails: a gap, an `equivalent` mutant (the replacement changed nothing, so it was probably written wrong) and an `undetermined` one (a limit cut the search) all fail it, each with what it means; an accepted gap is the caller's own decision and is left out, and a report with no mutants fails rather than passing for nothing. So `.not.toKillAllMutants()` passes for `undetermined` and for a report with no mutants as well as for a surviving mutant, and `.not.toBeVerified()` passes for `undetermined` as well as `refuted`. Counterexamples write Temporal values, Maps, Sets, bigints and `-0`, and mark a cycle as `[Circular]`. In Vitest, put `import "@toiroakr/chisel/vitest"` in a file listed under `setupFiles` of `vitest.config.ts`. The plain functions the matchers are made of (`whyNotVerified`, `whyMachineBroken`, `whyMutantsSurvived`, `survivingMutants`, `whyNotPassed`, `whyViolated`, `whyNotReached`) are in `@toiroakr/chisel/matchers`, for another test runner. Vitest 5 or later is an optional peer dependency, needed only for the `vitest` entry (its matcher types are declared as Vitest 5 does, which an earlier Vitest's types do not merge with).

## Proving two models equal with Lean

`proveEquivalent(left, right, schema, options)` from `@toiroakr/chisel/verification` asks whether two model expressions answer alike for every input the schema takes. Lean 4 is an optional external tool: chisel never depends on it, and it is found through `options.lean` or the `CHISEL_LEAN` environment variable, else `lean` on the path.

```ts
import { proveEquivalent } from "@toiroakr/chisel/verification";

const result = await proveEquivalent(maxOf, maxSwapped, inputSchema, { lean: "/path/to/lean" });
// { status: "proved", engine: "lean", axioms: ["propext", "Quot.sound"], assumptions: [...], signedZero: "not told apart", scope: "...", source }
```

The answer has three cases:

- `refuted` carries an input that chisel itself ran both models on, with the two answers that differ (`input`, `left`, `right`). Lean never refutes: the schema's domain is sampled first (`options.candidates`, 256 by default), and a model that throws on a sampled input is not counted as a difference.
- `proved` means `lean --stdin` accepted the statement and `#print axioms` showed no `sorryAx`. `source` is the Lean text that was checked, and `assumptions` labels what the schema promises that it took as hypotheses (`int().min(0)` on `a` becomes `(h0 : («v_a» ≥ 0))` in `source`, labelled `a: invariant`, and every integer field also carries the range of a safe integer, `a: safe integer`; a field name is written `«v_<name>»`, so a name Lean cannot read is no obstacle, apart from one holding `»` or a control character, which is refused). `scope` says what the claim covers: the two models are equal wherever both answer, with integers exact, and an input on which a model throws (an integer result past the safe range, a value a bound schema or a `construct` refuses) is outside it. Lean's `Int` has one zero where chisel tells `-0` from `0`, so `proved` is equality as integers (`signedZero: "not told apart"`); every sampled input is also run with its zeros as `-0`, which can refute a difference such as `multiply(a, 0)` against `0`.
- `undetermined` carries a `reason`: no `lean` executable, Lean did not prove the statement (a proof search that fails says nothing about equality), or a construct the translation does not cover (`Lean has no translation of the operation quotient`).

From the command line, `chisel equivalent <file> --left <export> --right <export>` compares two exported implementations of one behavior case by case and prints one line per case (a case only one of them answers is `undetermined`); it exits 1 unless every case is `proved`, as `verify` does for what it cannot prove. `--lean` names the `lean` executable (else `CHISEL_LEAN`, else `lean` on the path), `--timeout` bounds the whole run (120000 ms by default), `--lean-timeout` one case's wait for Lean, `--candidates` the inputs chisel itself tries first, and `--json` prints `{ case, result }` per case. Cases not written with `model()`, and behaviors with dependencies, are `undetermined`. An answer written as an object or an array (`{ result, effects: [] }`) is proved part by part, so two answers of different shapes are refused rather than called equal.

What it translates: fields of every kind that has a Lean type of its own. `integer` and `int64` are `Int`, so are `instant` (nanoseconds), `time` (nanoseconds since midnight) and `jsDate` (milliseconds), each with its range as a hypothesis (`plus`/`minus` of an instant by hours to milliseconds are read), a `decimal` and a `rational` are `Rat` (the exact fraction they hold, so `0.1 + 0.2` is `3/10` in both chisel and Lean), `boolean` is `Bool`, `string`, `rawString` and `enum` are `String`, a `literal` is its value, an `array` is a `List`, a `record` is a `List (String × V)` of its entries in some order (`hasKey` is membership among the keys, `length` the length of the list, a record written out in a `construct` or in an update is its entries, and every entry's value carries what the value schema promises), an `optional` is an `Option`, and an `object` and a `variants` (its tag with the fields of every case) are tuples, so a place of any depth (`$.order.lines`) and the case of a sum are read. Rules are `==`/`!=` of values of one kind, the four orders of integers, decimals and rationals (a decimal is compared exactly with a whole number or a plain number written as a decimal, a rational only with a rational; the four orders of `string` and `enum` text are read too, since chisel orders NFC code points (`compareText`) and Lean's `String` order is by code points, which `test/lean-text-order.test.ts` checks with a real `lean` run over strings with astral characters (U+1F600 against U+FF5E, where JavaScript's own `<` orders by UTF-16 units and differs), combining marks, and prefixes; the order of a `rawString`, which is kept as written and not in NFC, is refused), `length` of a text or an array, `and`/`or`/`not`, `all`/`any` over an array, and `startsWith`/`endsWith`/`contains`/`includes`; expressions are `choose`, `add`/`subtract`/`multiply`, `quotient` (an exact fraction; Lean's division by zero is 0 where chisel throws, an input outside the claim) and `arithmetic("divide", …)` of two decimals or two rationals (`divide(a, b, scale, mode)` is a `round`, below), `concat` (text is NFC, so `nfc` is a function of the theorem, with `nfc x = x` for every `string` the schema takes (a `rawString` keeps its text as written, so it carries no such hypothesis)), `construct` of objects, sums and arrays, `bind`, `map` and `fold` written in place. Invariants of the schema (including those of a case of a sum, which hold only under that tag), the range of an integer, the places of a decimal of a scale (`x = k / 10^scale` for a whole `k`, which the proof names and cuts at each written constant and at the sum and difference of two decimals of one scale, so `> 0.5` and `>= 0.51` agree in cents; a decimal inside an array, an optional or a case of a sum has no such cut, so a proof that needs its places is `undetermined`, which is a scope cut and not a limit of Lean), an enum's values and a `literal` are hypotheses. An invariant that reads something the translation cannot read is left out, which only makes the theorem stronger. `round`, `date` and `datetime` values, `plus`/`minus` of anything but an instant by a unit of fixed length, `between`, `number` (a floating-point value), the entries of a record read by a key or ranged over (`all`/`any` over a record), a comparison of a record, dependencies and `call` are not translated and give `undetermined` naming the construct. The kernel's check is of the translated statement, so the correspondence between the translation and what chisel computes is the one `lean/README.md` describes for the TLA+ translation.

## Proving laws and inductions with Lean

`proveProperty(property, schema, options)` from `@toiroakr/chisel/verification` states a property over every input of a schema, translates it to Lean 4 and has Lean check it, with no proof written by the user. It answers as `proveEquivalent` does (`proved`, `refuted` with an input chisel ran, `undetermined` with a reason) and finds Lean the same way. A property is one of:

- `{ kind: "relation", left, operator, right, given? }`: `left` and `right` stand in `==`, `!=`, `<`, `<=`, `>` or `>=` for every input that keeps `given`. An algebraic law is a relation between two spellings of a model: commutativity `f(a, b) == f(b, a)`, associativity, idempotence `f(f(x)) == f(x)`, monotonicity `f(a) <= f(b)` with `given` `a <= b`, a conditional inverse `g(f(x)) == x` with `given` a rule on `x`.
- `{ kind: "fold", fold, invariant }`: a rule on the accumulator, written with `selfTerm`, holds of the result of the `fold` for a list of any length. Lean proves it by induction on the list: the invariant holds of the initial accumulator, and every step keeps it for any element the schema allows (`int().min(0)` on the elements is a hypothesis of that step).
- `{ kind: "map", map, every }`: a rule on an element (`selfTerm`) holds of every element a `map` answers, for a list of any length.

```ts
import { proveProperty, selfTerm } from "@toiroakr/chisel/verification";

const total = model("total", input => c.fold(c.int(), c.int(), input.amounts, 0, (sum, x) => c.arithmetic("add", sum, x)));
await proveProperty({ kind: "fold", fold: total, invariant: selfTerm<number>().$gte(0) }, schema, { lean });
// amounts: c.array(c.int().min(0)) → { status: "proved", ... }; with int().min(-5) the sum can fall below 0 → { status: "refuted", input, answers }
```

The scope is that of `proveEquivalent` (every field kind and rule it translates, and `bind`, `map` and `fold` written in place; a walk whose step is chosen with `step()` is refused); what it does not translate gives `undetermined` naming the construct, and equality is as integers (`-0` is not told apart from `0`; sampled inputs are also run with `-0`). An invariant of a fold is proved only when it is inductive: a true claim that needs a stronger invariant than the one written stays `undetermined` (a failed proof search says nothing about truth). An integer field is held to the safe range by a hypothesis, and a result that leaves it is an input on which chisel throws, outside the claim. What each engine (native enumeration, `verify`, `checkMachine`, tla-ts, Lean) answers on representative workloads, and what each costs, is measured in [docs/lean-benchmark.md](docs/lean-benchmark.md).

## JSON boundaries and running a model

`decode(schema, jsonValue)` converts parsed JSON into domain values and validates them. `encode(schema, domainValue)` validates domain values and returns JSON-compatible data. Both return the same `{ success, value }` / `{ success: false, issues }` shape as `schema.parse`; neither parses or prints JSON text itself. `schema.parse` continues to accept domain values only.

```ts
const Amount = c.decimal(2);
const decoded = c.decode(Amount, "9007199254740993.25");
if (decoded.success) {
  const encoded = c.encode(Amount, decoded.value);
}
```

Decimals cross as strings, never JSON numbers, so large amounts retain their digits. Temporal values cross as strings accepted by their corresponding Temporal `from` method and are encoded with `toString()`. Objects, variants, arrays, records and optional fields are converted recursively. Unknown object keys remain errors. A missing optional object field stays missing, and `null` remains a value rather than meaning absence. An absent array element, absent record value or absent root cannot be encoded: silently replacing it with `null` or dropping a record entry would change the value. Non-finite numeric literals cannot be encoded either.

To run a model, export its implementation directly, or export a `spec` that contains it:

```sh
chisel run ./cancel-order.spec.ts --behavior cancel-order \
  --input '{"state":"paid","orderId":"o-1","paymentId":"p-1"}'
chisel check ./cancel-order.spec.ts --behavior cancel-order --json
chisel generate ./cancel-order.spec.ts --behavior cancel-order
```

`run` decodes the input using the behavior's schema, calls `perform` and prints `{ result, effects }` as JSON. Effects are returned as data. It requires `--input` and exactly one implementation; `--behavior` may be omitted when the loaded file exposes only one implementation. Aliases of the same implementation do not make it ambiguous. Dependencies must be supplied using `perform` from TypeScript, and external implementations cannot be run by this command. Invalid JSON, invalid input/output, an unknown behavior, a missing implementation or ambiguous implementations exit with status 1.

For all three commands, `--behavior` matches the name passed to `behavior(...)`, not the exported variable name. `check` and `generate` include every specification for that behavior. The file is still loaded as a TypeScript module before selection.

Composition verification also checks forwarded results against the next stage's input contract. If that inclusion cannot be proved, the pipeline remains undetermined even when each stage verifies independently. `reportDocument` returns JSON-compatible values, including string representations of int64 witnesses and counterexamples.

The [Souther comparison and design decisions](docs/souther-comparison.html) records the source revisions, changes and remaining differences.

## Publishing

Versions are managed with [Changesets](https://github.com/changesets/changesets): a change that reaches the published package adds a changeset (`npm run changeset`). Before 1.0, a patch is any change that breaks nothing and a minor is a breaking change. On every push to `main`, the `release.yml` workflow opens or updates the `chore: release` pull request while changesets are pending; merging it publishes `@toiroakr/chisel` to npm, running the type check, tests and build through `prepublishOnly`, and creates the GitHub release.

Configure an npm Trusted Publisher for `@toiroakr/chisel` with:

- Provider: GitHub Actions
- Organization or user: `toiroakr`
- Repository: `chisel`
- Workflow filename: `release.yml`
- Environment name: `release`
- Permission: allow publishing

The workflow authenticates with OIDC and publishes provenance; no npm token secret is required.

## CI native coverage

The required `check` workflow always runs its ordinary Node test matrix. Its
native-coverage planner additionally runs the Linux, macOS (ARM64 and Intel),
and Windows native matrix for source, tests, dependencies, build and CI
changes, unknown changes, and every main or manually dispatched run. A PR
limited to the [explicit document allowlist](.github/scripts/native-plan.mjs),
reviewed notice paths or version-only metadata can omit the
dedicated native jobs; the planner uses the policy from its base commit and
the aggregate check verifies the expected job outcomes. A missing, failed,
or cancelled required job is not a passing check. This optimization does not
replace independent reproducibility, exact-asset execution, licensing or
release-attestation gates.

## Property-based tests

Run `npm exec -- vitest run test/codec.property.test.ts` to check exact integer and rational JSON codecs, optional fields, and state-key interning with fast-check. Failing runs report a seed and shrink path for reproduction.

Additional generated properties in `test/execution.property.test.ts` cover exact arithmetic and rounding, runtime invariants, structural equality, literal generation, and finite-machine execution and counterexample replay. They run as part of the normal test suite.
