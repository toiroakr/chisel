---
"@toiroakr/chisel": patch
---

feat: compare a model with code that answers a promise, list the inputs and values of a schema, and name the sides of a mismatch

- `compareWithAsync(implementation, { reference, project?, where?, deps?, limit? })` is `compareWith` for code that answers a promise: `reference` and `project` may answer one, `deps` are taken as `perform` takes them, and the inputs are run one at a time, in order. `compareWith` still refuses a promise, and now names `compareWithAsync` (its message said to await in the callback, which answers a promise again).
- `inputsOf(implementation | behavior, { where?, limit? })` lists the inputs `compareWith` runs, in its order, and `valuesOf(schema, { where?, limit?, negativeZero? })` (also from `@toiroakr/chisel/verification`) lists every value of a finite schema, such as the commands of a machine as `checkMachine` and `replayMachine` list them. Both throw where the schema cannot be listed whole. The README named an internal `domainOf` for this; it names `valuesOf` now.
- A mismatch of `compareWith` names what each side answered as `model` and `reference`, since either may be the one held to be right. `expected` (the reference's answer) and `actual` (the model's) are kept.
- `compareWith` no longer ends in `RangeError: Maximum call stack size exceeded` over a schema of more than about 100000 inputs: it compares them when `limit` allows, and otherwise throws the error naming `limit`. A `limit` that is no positive integer is refused by name.
- A model run with the declaration checks loaded (`perform`, `performSync`, and so `compareWith`, `check` and the others that run one) no longer reads its whole expression on every run to check its dependencies and bindings: what was found is kept for the frozen expression and for what the check reads of the behavior. A model of a few hundred conditions ran in 0.31 ms an input and runs in 0.04 ms.
