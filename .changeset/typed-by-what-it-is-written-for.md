---
"@toiroakr/chisel": patch
---

fix: type `choose`, `cond` and `bind` by what they are written for

`c.choose`, `c.cond` and `c.bind` inferred their type from their branches alone, so a branch that was an object or a list holding a place of the input matched nothing and needed a cast or a type argument. Where a type is expected they now read their branches as templates of it:

- a model's result, or the answer of a `model:` function, may be `c.choose(input.total.$gt(input.limit), { shown: input.limit, truncated: true }, { shown: input.total, truncated: false })`, and a `c.cond` likewise;
- a machine's whole update may choose between `{ state }` and `{ effects: [c.effect(…)] }`, or between two states holding terms, through `c.choose` or `c.cond`;
- `c.bind(schema, value, bound => …)` as a machine's next state or update takes the type of the state.

A branch of another type is still refused. Where nothing expects a type (the choice is kept in a `const` first) the type comes from the branches as before, and a branch that is an object holding a place still needs it named: `c.choose<Shown>(…)`.
