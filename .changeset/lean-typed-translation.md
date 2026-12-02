---
"@toiroakr/chisel": patch
---

`proveEquivalent` and `proveProperty` now translate fields of every kind with a Lean type of its own (booleans, enums, strings, nested objects, optionals, sums, arrays, any depth of place), `length`, `all`/`any`, string relations, `concat` and `construct`, hold integers to the safe range, and report what a proof covers in `scope`.
