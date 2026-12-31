---
"@toiroakr/chisel": patch
---

`decideMachine(machine, state, command)` answers the state to write or the reason the machine refuses the command for. A reason may be an expression over the state and the command, `{ refused: c.concat("already ", state.status) }`, and `/runtime` exports the `Rule` type.
