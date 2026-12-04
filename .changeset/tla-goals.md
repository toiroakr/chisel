---
"@toiroakr/chisel": patch
---

`checkMachineTla` and `chisel model-check --engine tla` now read `reaches` and `terminal` instead of refusing them. Each goal is one TLC run with the goal negated as an invariant: a counterexample is the shortest path to it (`reached`, with `trace`), and a run that finds none over the whole listed state space is `unreached`. A non-terminal state no command changes is `broken` with the trace to it. Where the translation cannot settle it (a machine with effects, a cut-off search, or for `terminal` a command that emits commands) the answer is `undetermined`, never `held` or `unreached`.
