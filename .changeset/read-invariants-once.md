---
"@toiroakr/chisel": patch
---

`checkMachine` is much faster on a machine with many commands. The update is read once for each command, so a command that leaves the state as it is, or leads to a state already found, costs a few comparisons, and the invariants are read once for each state. The first 1,500 states of a model with 402 commands took 29 seconds and take 2.
