---
"@toiroakr/chisel": patch
---

`specifyMachine(machine, { liveness: [leadsTo(name, premise, conclusion)], fair: ["retry"] })` states that whenever the premise holds the conclusion holds then or later, and `checkMachine` reports as `broken`, with a lasso (the commands to a state where the premise holds and the conclusion does not, then commands that repeat forever; the counterexample's `loop` is where the repetition begins), a run that never reaches the conclusion. `fair` names the commands a run may not put off forever while they could change the state with every effect succeeding (weak fairness). A search cut off by a limit that found no lasso is `undetermined`. `leadsTo` is exported from the verification entry. `checkMachineTla`, `simulateMachine`, `model-check --engine tla` and `--simulate` refuse a machine that declares `liveness`. Without `liveness` nothing changes.
