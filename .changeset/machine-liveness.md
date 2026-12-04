---
"@toiroakr/chisel": patch
---

`specifyMachine(machine, { liveness: [leadsTo(name, premise, conclusion)], fair: ["retry"] })` states that whenever the premise holds, the conclusion holds then or later. `checkMachine` reports a violation as `broken` with a lasso: a run that never reaches the conclusion, made of the commands leading to a state where the premise holds and the conclusion does not, then commands that repeat forever. The counterexample's `loop` marks where the repetition begins. `fair` names commands that a run may not put off forever while they could change the state, with every effect succeeding (weak fairness). A search cut off by a limit that found no lasso is `undetermined`. `leadsTo` is exported from the verification entry. `checkMachineTla` and `simulateMachine` refuse a machine that declares `liveness`; `model-check --engine tla`, `--simulate` and `--out-itf` refuse it while a liveness property is still selected. Without `liveness` nothing changes.
