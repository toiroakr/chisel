---
"@toiroakr/chisel": patch
---

`proveEquivalent` and `proveProperty` translate decimals and rationals into Lean as exact fractions (`Rat`), with `quotient`, `divide`, sums and products of them, comparisons with whole numbers and written decimals, and the places of a decimal of a scale as a hypothesis the proof cuts at each written constant. The counterexample search also tries the constants the models write.
