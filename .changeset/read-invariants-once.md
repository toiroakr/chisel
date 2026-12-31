---
"@toiroakr/chisel": patch
---

`checkMachine` no longer reads the invariants again for a command that leaves the state as it is. A machine whose commands are mostly refused in any one state is checked about three times as fast.
