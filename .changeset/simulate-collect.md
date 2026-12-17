---
"@toiroakr/chisel": patch
---

`simulateMachine` takes `collect: "reached"`, which lists in each goal's `traces` the trace of every run that entered it (not only the first), and a string `seed`, folded into the 32-bit seed so a model can be named by its own text.
