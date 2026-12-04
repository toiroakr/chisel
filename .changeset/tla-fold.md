---
"@toiroakr/chisel": patch
---

`checkMachineTla` and `checkInterleavingsTla` now translate a `fold` over an array field of the state or command (integer or boolean accumulator) as a `LET RECURSIVE` operator, compared with TypeScript by translation validation. `proveMachine` still reports it as undetermined, since TLAPS has no recursive operators.
