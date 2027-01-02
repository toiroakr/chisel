---
"@toiroakr/chisel": patch
---

A machine can decide what a command records: declare `event` with a schema and write `{ state, events: [...] }` in the update, and `decideMachine` answers the events beside the state. `specifyMachine` takes laws of them, `events: { "…": ({ before, command, after, events }) => … }`, which `checkMachine` and `simulateMachine` hold at every step. Machines written with `@toiroakr/chisel/plain` take both, `terms` reads them, and `replayMachine` hands them to `answers`.
