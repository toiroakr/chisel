---
"@toiroakr/chisel": patch
---

`checkMachineTla` and `checkInterleavingsTla` now take a `fold` whose accumulator is an integer or a boolean with invariants (such as `c.int().min(0).max(100)`): the check is written inside the recursive operator on every value it is handed, so a step that leaves the range is an evaluation error and the result is `undetermined`, never `held`.
