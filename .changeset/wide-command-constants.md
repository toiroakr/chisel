---
"@toiroakr/chisel": patch
---

`checkMachine` now draws, for a command field whose domain is too wide to list, the numbers the machine's invariants, transitions, preconditions and goals compare with, and each one's distance from a number a start state holds. An invariant such as `x != 123456789` over a command field of 0 to 1e9 is broken by the one command that reaches it, where the search used to answer `undetermined` at `maxStates`.
