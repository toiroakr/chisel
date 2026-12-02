---
"@toiroakr/chisel": patch
---

`checkInterleavingsTla` now follows the commands a command emits: each copy keeps a queue of the commands it still has to run, as `checkInterleavings` does, instead of reporting `undetermined`. A copy that runs past `maxCommands` leaves the result `undetermined`, and an emitted value that is not a command of the machine is `broken`.
