# The function-based runtime

The package root is being rebuilt as a small runtime written with functions (`c.string()`, `c.pipe(c.string(), c.minLength(1))`, `c.lte(a, b)`, `c.choose(rule, yes, no)`), so a bundle holds only the functions it calls. `src/lean/` holds it; the method-based library stays behind `@toiroakr/chisel/full`.

## Contract

- A declaration is data the analyses read and code the runtime runs. A function-based schema, rule or model node carries the same fields the analyses already read (`kind`, `shape`, `variants`, `invariants`, `left`/`operator`/`right`, `[EXPRESSION]`, `[TERM]`), and the runtime compiles it into closures when the model is declared. `check`, `verify` and `generate` take a declaration written with either.
- Each builder registers how its rule or node is held or read (`registry` in `src/lean/rule.ts`, kept on the global object under `Symbol.for("chisel.lean")`, since the CLI loads a specification in a module graph of its own). A bundle holds the evaluator of a kind only when it calls the builder of that kind.
- Observation (arms, comparisons, ways, stops, iterations) stays in the interpreter of `/full`; the closures observe nothing. `test/lean-parity.test.ts` and `test/lean.test.ts` hold that the two give the same answers.
- Schemas are typed by their core (`Schema<T>`), not by the method chain; `Chained<S>` adds `refine`/`describe`/`optional` to the method-based ones.

## Progress

- Vertical slice: `string`, `rawString`, `jsDate`, `optional`, `object`, `variants`, `pipe` with `check`/`min`/`max`/`minLength`/`maxLength`, `lt`…`ne`, `and`/`or`/`not`, `length`, `model`, `choose`, `behavior` with `ensures`, `implement`, `performSync`.
- Size of the decision in `test/fixtures/lean/a.ts` (input and result validation, one `ensures` clause, `performSync`): 15,142 bytes unminified, 8,473 minified, 3,456 gzipped, against 54,737 / 29,227 / 10,031 for the same decision written with the method-based root.
