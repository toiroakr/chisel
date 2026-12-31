---
"@toiroakr/chisel": patch
---

A machine's update can refuse a command and say why, `{ refused: "only an open order is paid" }`, in place of a state. The state stays, and the step `runMachine` and `driveMachine` return carries `refused`, which tells it from a command accepted without changing anything. `replayMachine` holds the code to throwing where the machine refuses, or hands the reason to `answers`.
