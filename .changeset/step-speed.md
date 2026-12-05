---
"@toiroakr/chisel": patch
---

`checkMachine` steps a machine 3.6 times faster (a deploy flow of 102,400 states: 3,902 states per second before, 14,219 after), with every answer, counterexample and count unchanged. The update expression, the invariants and the preconditions are compiled into closures once, plain data is compared and keyed without the general path's bookkeeping, and a state that a command left as it was is neither parsed nor keyed again. A model that calls a dependency or walks a list, and a run with an observer, take the general path as before; a bundle that only runs a model carries none of the new code. `npm run bench:machine` prints the states per second so that a later slowdown is visible.
