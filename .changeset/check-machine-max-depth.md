---
"@toiroakr/chisel": patch
---

`checkMachine` takes `maxDepth` (and `chisel model-check --max-depth`): a violation within that many commands is `broken` with the shortest trace, a violation among the successors of the states at that depth is still `broken`, a search with new states left past it is `undetermined` ("No violation within N commands"), and a state space no deeper than the bound is `held`.
