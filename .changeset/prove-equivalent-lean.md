---
"@toiroakr/chisel": patch
---

`proveEquivalent(left, right, schema, options)` in `@toiroakr/chisel/verification` writes the question "do these two model expressions answer alike for every input the schema takes" as a Lean 4 theorem (the schema's invariants become hypotheses) and asks a `lean` the caller has. It answers `proved` only when Lean accepts it and `#print axioms` shows no `sorryAx`, `refuted` only with an input chisel itself ran both models on, and `undetermined` otherwise, with the reason: no `lean` executable, a statement Lean did not prove, or a construct the translation does not cover. Lean is found through `options.lean` or `CHISEL_LEAN` and is never a dependency of the package.
