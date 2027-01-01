---
"@toiroakr/chisel": patch
---

A machine written with `@toiroakr/chisel/plain` can be proved, translated to TLA+ and mutated: `terms(specification)` from the new entry `@toiroakr/chisel/lift` reads the source of its functions as terms, given by the Vite plugin `source()` from `@toiroakr/chisel/source`, and refuses what it does not read with the file and the line. `mutants(specification)` makes one mistake at a time in that source. The Lean and SMT proofs now read whether a field that may be left out is there (`$hasKey`), and Lean comparisons through such a field. Lean no longer proves a condition to fail on an optional object, list or sum that is left out, nor on a field of another case of a sum: such a condition holds when it runs, and a proof could say otherwise.
