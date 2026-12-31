---
"@toiroakr/chisel": patch
---

`$eq` and `$ne` are typed on lists, records, objects and sums (`state.lines.$eq([])`, `state.doc.$eq({ is: "none" })`), and refuse a value that holds a place, which was never read. A condition written in a case of a match, a bind or a choice that a law answers is read as the boolean it holds as, where `checkMachine` used to stop with "An invariant answers a boolean".
