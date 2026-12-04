---
"@toiroakr/chisel": patch
---

`checkMachine` takes `maxDepth` (and `chisel model-check --max-depth`): a violation within that many commands is `broken` with the shortest trace, a search with states left past it is `undetermined` ("No violation within N commands"), and a state space no deeper than the bound is `held`.
