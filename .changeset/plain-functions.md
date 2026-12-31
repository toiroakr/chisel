---
"@toiroakr/chisel": patch
---

A machine and its laws can be written as ordinary functions of the values, with `===`, `&&` and `?:`, through the new entry `@toiroakr/chisel/plain` (`machine`, `specify`). `checkMachine`, `simulateMachine`, `replayMachine` and `checkInterleavings` run such a machine as any other; what reads a model (`proveMachine`, the TLA+ translation, `mutate`) refuses it. `keep(state, names)` with the type `Whole<State>` writes the next state from scratch, so that a field left out does not compile.
