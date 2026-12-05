---
"@toiroakr/chisel": patch
---

`checkMachine` no longer overflows the stack when the starts form hundreds of thousands of groups (`Maximum call stack size exceeded` from a `Math.max` spread over the groups). It keeps only a small summary of each group and searches again the one group a counterexample or a goal's trace comes from, and finds a start's position in `initial` through a table, so a million groups answer in a few seconds. Every answer is unchanged.
