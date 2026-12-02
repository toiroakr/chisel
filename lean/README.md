# ChiselTla

A Lean 4 development proving that `src/tla.ts` translates a chisel machine to TLA+ faithfully.

The model is in `ChiselTla/Core.lean` (the source semantics of `src/rule.ts` and `src/model.ts`, the TLA+ semantics, and the
translation of `Compiler`). `ChiselTla/Agree.lean` proves that, for a rule or expression the translator accepts over a state and
a command that keep what the schemas promise, the translated TLA+ is defined and means what TypeScript computes.

Covered so far: booleans, integers, enum tags, null (the empty set in TLA+, so that it differs from every other value) and records nested to any depth, read through paths (`state.a.b`); `==` and `!=` of values of one kind that is not a record, and the four orders of integers; integer linear terms (`2 * a + b + 3`); `and`, `or`, `not`; `choose`.
Not covered yet: equality of records, sums, arrays, `bind`, `map`, `all`/`any`, effects, the exploration (`Next`), and printing the
syntax trees as the text tla-ts reads (translation validation in `src/tla-validate.ts` covers that).

```sh
cd lean
mise install     # Lean 4.36.0, pinned in mise.toml (or use elan: lean-toolchain pins the same version)
mise exec -- lake build
```
