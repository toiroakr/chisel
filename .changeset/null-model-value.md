---
"@toiroakr/chisel": patch
---

The TLA+ translation writes null as a TLC model value (`CONSTANT Null`), so a sequence or a record can be compared with null as in TypeScript. The Lean model and its agreement theorems cover it. `prove-machine` has no model value and still refuses that comparison.
