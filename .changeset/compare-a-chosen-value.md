---
"@toiroakr/chisel": patch
---

feat: compare a value chosen with `choose` or `cond`

- What `c.choose` and `c.cond` answer takes `$eq` and `$ne`, and `$lt`, `$lte`, `$gt` and `$gte` where its type is ordered: `c.choose(state.lock.$ne("none"), state.lock, state.config).$ne("none")` is the choice between the comparisons of its branches, a rule like any other. It threw a bare `TypeError: ….$ne is not a function` from inside the update.
- A place takes a chosen value on its other side (`state.limit.$gte(chosen)`), which was held as a comparison with the node itself and never held.
- A value the model computes (`c.arithmetic`, `c.concat`, a `c.bind`) compared as it stands, or as a branch of a chosen value, is refused where it is written, naming what computes it and `c.bind`.
- `Chosen<T>`, the type of such a choice, is exported from the full entry and `/runtime`.
