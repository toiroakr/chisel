---
"@toiroakr/chisel": patch
---

`verify` runs a decision written as a function (`{ kind: "callback", id, run }`, which `implement` takes as a case or as `model` where the input is one object) on every input of its case when they can all be listed, and holds each answer to what `perform` holds it to: the result's schema, the clauses and the protocol. It is `verified` where every input was run, `refuted` with the input it broke a clause or threw on, and `undetermined` where the inputs cannot all be listed, where the function answers a promise, or where the behavior declares a dependency it must call; it was `undetermined` in every case before. A `model` option written as such a function now type-checks without a cast.
