# The function-based runtime

The package root is being rebuilt as a small runtime written with functions (`c.string()`, `c.pipe(c.string(), c.minLength(1))`, `c.lte(a, b)`, `c.choose(rule, yes, no)`), so a bundle holds only the functions it calls. `src/lean/` holds it; the method-based library stays behind `@toiroakr/chisel/full`.

## Contract

- A declaration is data the analyses read and code the runtime runs. A function-based schema, rule or model node carries the same fields the analyses already read (`kind`, `shape`, `variants`, `invariants`, `left`/`operator`/`right`, `[EXPRESSION]`, `[TERM]`), and the runtime compiles it into closures when the model is declared. `check`, `verify` and `generate` take a declaration written with either.
- Each builder registers how its rule or node is held or read (`registry` in `src/lean/rule.ts`, kept on the global object under `Symbol.for("chisel.lean")`, since the CLI loads a specification in a module graph of its own). A bundle holds the evaluator of a kind only when it calls the builder of that kind.
- Observation (arms, comparisons, ways, stops, iterations) stays in the interpreter of `/full`; the closures observe nothing. `test/lean-parity.test.ts` and `test/lean.test.ts` hold that the two give the same answers.
- Schemas are typed by their core (`Schema<T>`), not by the method chain; `Chained<S>` adds `refine`/`describe`/`optional` to the method-based ones.

## Progress

- The package root (`.`) is `src/lean/index.ts`: `string`, `rawString`, `jsDate`, `boolean`, `number`, `int`, `literal`, `enum`, `optional`, `object`, `variants`, `array`, `record`, `pipe` with `check`/`min`/`max`/`minLength`/`maxLength`, `lt`…`ne`, `and`/`or`/`not`, `length`, `model`, `choose`, `behavior` with `ensures`, `implement`, `perform`, `performSync`, `todo`. The earlier root is `@toiroakr/chisel/runtime`.
- Declaration checks (a callback in a model, an `ensures` clause named twice, guards, matches) are left to the checks entry, as in the method-based runtime.
- Size of the decision in `test/fixtures/lean/a.ts` (input and result validation, one `ensures` clause, `performSync`): 11,696 bytes unminified, 6,417 minified, 2,758 gzipped, against 54,737 / 29,227 / 10,031 for the same decision written with the method-based root. The target is 6,000 / 3,000 / 1,300.
- Also `all`, `any`, `bind`, `map`, `fold`, `arithmetic` (numbers and bigints) and `concat`; `test/lean-model.test.ts` holds that they answer as the method-based ones do.
- Not yet: decimals, rationals, Temporal, dependencies and `call`, `round`/`divide`, `plus`/`minus`/`between`, `decode`/`encode`, machines.
