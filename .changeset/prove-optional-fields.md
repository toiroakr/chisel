---
"@toiroakr/chisel": patch
---

`proveMachine` (and `chisel prove-machine`) now takes a state whose object has a field that may be left out, as `checkMachineTla` does: each state with the field and without it is a record of its own, and a transition may carry the field or leave it out.
