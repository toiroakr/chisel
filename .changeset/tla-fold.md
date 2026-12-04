---
"@toiroakr/chisel": patch
---

`checkMachineTla` and `checkInterleavingsTla` now translate a `fold` over an array field of the state or command as a `LET RECURSIVE` operator. The accumulator must be an integer or a boolean with no invariant of its own (a bounded accumulator stays undetermined), and `checkMachineTla` compares the translation with TypeScript by translation validation (`checkInterleavingsTla` does not, as for every other expression). `proveMachine` still reports a fold as undetermined, since TLAPS has no recursive operators.
