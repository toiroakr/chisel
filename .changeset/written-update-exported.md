---
"@toiroakr/chisel": patch
---

feat: export `WrittenUpdate`, the type a machine's `update` answers

A helper that writes one branch of an update (`{ state }` in one, `{ effects }` in another, chosen between with `c.choose`) had no name for what it returns. `WrittenUpdate<State, Command>` is exported from the full entry and `/runtime`, beside `MachineCommand`.
