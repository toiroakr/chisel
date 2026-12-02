---
"@toiroakr/chisel": patch
---

Add `proveProperty` to `@toiroakr/chisel/verification`: a relation between two models (algebraic laws, with an optional condition), an invariant of a `fold` by induction on the list and a bound on every element of a `map` are checked by an optional external Lean 4 without a proof written by the user. The answer is `proved`, `refuted` with an input chisel ran, or `undetermined` (for example when no Lean executable is available).
