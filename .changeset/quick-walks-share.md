---
"@toiroakr/chisel": patch
---

`checkMachine` works out a part that a law or an update repeats once for each state, so models read from functions with `terms` are checked several times faster. `checkMachineTla` no longer needs a bounded state: where the state schema cannot be listed, TLC checks the states the machine reaches. It also reads optional fields a choice found or leaves out, and gives the checker a much shorter module.
