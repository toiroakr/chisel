# Behaviors and examples

Declare a decision as data, generate the examples it needs, and prove what it promises. [All guides](../../README.md#guides).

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

The root has the schemas `string`, `rawString`, `jsDate`, `boolean`, `number`, `int`, `literal`, `enum`, `optional`, `object`, `variants`, `array`, `record` and `pipe` (with `check`, `min`, `max`, `minLength`, `maxLength`), the rules `lt`, `lte`, `gt`, `gte`, `eq`, `ne`, `and`, `or`, `not`, `all`, `any` and `length`, the model nodes `model`, `choose`, `bind`, `map`, `fold`, `arithmetic` (numbers and bigints) and `concat`, `behavior`, `protocol`, `given`, `implement`, `performSync`, `perform` and `todo`. A declaration made with it carries what `check`, `verify` and `generate` read, so `@toiroakr/chisel/full` takes it as it takes one written with the methods; the same declaration is run in production and proved in a test. A bundle that runs one decision, with the validation of its input and answer and an `ensures` clause, is about 12.7 KB unminified, 7.0 KB minified and 3.0 KB gzipped, and one that also writes a `protocol` and a `c.given` clause about 16.3 KB, 9.2 KB and 3.8 KB, since a bundle holds only what a declaration calls (`test/lean-size.test.ts` holds both). Decimals, rationals, Temporal values, dependencies and `call`, arithmetic on them, `decode`/`encode` and the state-machine runtime are not in it yet: they stay in the method-based runtime of earlier versions, `@toiroakr/chisel/runtime` (see [one reducer for runtime and exhaustive checking](./machines.md#one-reducer-for-runtime-and-exhaustive-checking)), which does not load decimal.js (`import "@toiroakr/chisel/decimal"` loads it) or run the declaration checks (`import "@toiroakr/chisel/checks"` runs them, and a test suite imports it once so a bad declaration still throws where it is written: a guard comparing a decimal with a value off its grid, a read of a field that may be left out, a `match` that misses a case, an `ensures` clause or a `refine` rule breaking the same laws, a callback in a model, an `ensures` clause named twice). `placeholder()` of a schema with invariants stays at the value of its kind until `/checks` is imported.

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

Chisel emits TypeScript rows for every uncovered input variant, then for every class and border point no row stands in yet (see [Analysis](./analysis.md#analysis)). The rows are written the way hand-written examples are (bare keys where the key is an identifier, trailing commas), so they paste as they are. For a behavior no `spec` wraps yet, the output also carries the `import` line, an implementation whose every case and control is `c.todo(...)`, and a `spec` block to paste after the behavior (a specification with no implementation gets the implementation scaffold too); for one that has a specification, only the rows are printed, ready to go into its `examples(...)` table.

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

`model()` replaces callback bodies when a specification must pass strict checking. Existing `action()` and `Callback.run` remain executable for progressive migration, but their bodies are not certified. See [the complete example](../../examples/verified.spec.ts), which passes `check --strict`.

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

`verify` exits 1 for either a counterexample or an unproved implementation. Text diagnostics use `file: error CHISEL001: description`, suitable for an editor task's problem matcher. `chisel doc CHISEL001` explains a code: what it means, a minimal example that triggers it and the usual fix; `chisel doc --search lean` lists the codes whose title, meaning or fix contains the text, and an unknown code exits 2 naming the known ones. The codes are `CHISEL001` (`verify`: a construction guarantee is refuted or undetermined) and `CHISEL002` (`equivalent`: two implementations are not proved equivalent). The table lives in `src/diagnostics.ts`, which only the CLI imports, and a test fails when a code is printed without an entry. TypeScript provides type errors and completion; [an example VS Code task](../../docs/editor-task.json) runs semantic verification. This repository's `build` runs the verifier on its complete expression example after TypeScript compilation.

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

`check` now enforces feasible pairs of classes as obligations (`measures.pairs`), and retains the older reached counts in `pairs` for display, over the same classes the report lists (including those guard thresholds draw, and leaving excluded classes out), and `check --json` writes the whole report as one document, described by the closed JSON Schema in [`schema/report.schema.json`](../../schema/report.schema.json) (published as `@toiroakr/chisel/report.schema.json`). The arms, rules, and comparisons measures retain their availability and weakening metadata; pairs record each obligation and constructions record each proof; every border point, arm, way, and pair carries a stable `obligationId`; `incompleteness` lists the rows that were not observed (not run for want of a stand-in, or not come back); and `sources` names the spec file each report's `source` refers to. `schemaVersion` is raised only when a field is removed or renamed.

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

A disregarded field draws no classes of its type, no invariant borders and no borders an `ensures` clause draws on it, so `generate` offers no row that only moves it; where a guard or a `match` reads it, it keeps the classes the guard draws or its own classes, since the arms turn on them. Every input case is still owed its row, guards still draw their borders and arms from the whole input, and an invariant that leaves a disregarded field empty is still a model error. Rows keep the whole record, so `c.test` hands production code what it takes. `check` holds the claim: it moves the disregarded fields of an answered row, each element of an array and each entry of a record on its own, through every combination of their other classes and of the invariant border points they would have owed (`IN (> 0)` for an `int().min(0)` at 0), smallest first, runs the model on each and fails the row on the first answer that changes, naming the fields it moved (`approve disregards @submitted.urgent, but its answer changed when @submitted.urgent was true`). A row with more than 255 combinations the input can hold, or more than 4096 candidates before those it cannot hold are left out, is not tried (the limits are the caller's: `c.check(specification, { disregards: { combinations, candidates } })`, or `chisel check --disregard-combinations <n> --disregard-candidates <n>`); it is listed in `incompleteness` as `disregards not checked` and leaves the verdict `undetermined`. `cases.$default` decides every case `cases` leaves out; it is one decision, so its arms and ways are listed once and owed wherever one of its cases can reach them, a `c.todo` there leaves each of its cases pending, and a `$default` beside cases that decide every case is refused. An input case cannot be named `$default`. [`examples/expense-report/`](../../examples/expense-report/) writes three behaviors over one five-state model both ways.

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
