---
"@toiroakr/chisel": patch
---

`specifyMachine(machine, { terminal: state => … })` names the states a machine may rest in, and `checkMachine` then reports as `broken`, with the shortest commands to it, a reachable state that is not terminal and in which no command changes the state. Without `terminal` nothing changes. `checkMachineTla`, `simulateMachine`, `model-check --engine tla` and `--simulate` refuse a machine that declares it.
