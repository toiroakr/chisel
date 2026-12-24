---
"@toiroakr/chisel": patch
---

Add `checkRecovery` to `@toiroakr/chisel/verification`: run a command again after its process died at any of its writes, any number of times, and report the fewest deaths after which a rerun does not end where the uninterrupted run does. It runs the code itself, with no machine to write.
