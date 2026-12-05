---
"@toiroakr/chisel": patch
---

A machine can give its start as `initialFrom: { schema, where? }` instead of listing `initial`. `simulateMachine` draws a start from the schema for each run and reports it in the counterexample; `checkMachine`, `checkMachineTla` and `proveMachine` enumerate it within `domainLimit` and otherwise answer `undetermined` naming the number of starts (`toTla` throws that message). `replayMachine`, `checkInterleavings`, the ITF export and the REPL list the starts the same way and refuse a machine past `domainLimit`.
