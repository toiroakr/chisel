---
"@toiroakr/chisel": patch
---

Add `checkConcurrency` to `@toiroakr/chisel/verification`: run two operations of the real code at the same time, one held between two of its steps while the other runs, and report every end that running them one after the other does not give. It needs no model.
