# Commands

The command line, levels of `check`, and JSON. [All guides](../../README.md#guides).

## The command line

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

The [Souther comparison and design decisions](../../docs/souther-comparison.html) records the source revisions, changes and remaining differences.
