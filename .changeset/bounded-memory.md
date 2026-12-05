---
"@toiroakr/chisel": patch
---

`checkMachine` keeps a state's key and the way back to it (parent, command, outcome) instead of the state and every step of its run: a state of plain data waits in the queue as its key only (with liveness the state objects are kept), and a counterexample's steps are rebuilt by running its commands again from the start, so every report is unchanged. On a deploy flow of 4 tables of 4 flags the heap in use falls from 1,693 to 153 bytes per state. `maxMemory` (bytes; `chisel model-check --max-memory <MB>`) answers `undetermined` with the states reached once the heap passes it, instead of running out of memory, and `fingerprint: true` (`--fingerprint`) keeps a 128-bit hash per state as TLC does, with `fingerprint: { bits, collisionBound }` in the report saying the answer is probabilistic. The default stays exact.
