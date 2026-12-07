---
"@toiroakr/chisel": patch
---

`chisel explain --examples` (and `explainMachine(specification, report, { examples: true })`) shows a concrete case of each invariant and precondition: a state an invariant allows with the commands that reach it, and for each precondition a command it accepts and one it refuses with the state before and after. A precondition no reached state accepts is reported as vacuity.
