---
"@toiroakr/chisel": patch
---

`simulateMachine` shrinks the counterexample it finds: it drops commands from the walk, one and then two at a time, and keeps a shorter trace whose replay breaks with the same reason. The report carries `shrunk: { from, to }` (and `exhausted: true` when `shrinkLimit` cut the search off), `shrink: false` keeps the walk as drawn, and `chisel model-check --simulate` prints the lengths. A counterexample of `checkMachine` is not shrunk.
