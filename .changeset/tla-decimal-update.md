---
"@toiroakr/chisel": patch
---

The TLA+ translation writes decimals in updates: a decimal constant, a decimal field, and the sum, difference, product or choice of such are counted in units of the scale of the field that stores them, and a result with more places than its field is kept only where its trailing digits are zero. Lean proves the sum, the difference, the product and the storing of a result agree with the exact decimal arithmetic.
