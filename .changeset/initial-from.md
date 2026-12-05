---
"@toiroakr/chisel": patch
---

A machine can give its start as `initialFrom: { schema, where? }` instead of listing `initial`. `simulateMachine` draws a start from the schema for each run and reports it in the counterexample; `checkMachine`, `checkMachineTla`, `proveMachine` and `toTla` enumerate it within `domainLimit` and otherwise answer `undetermined` naming the number of starts.
