---
"@toiroakr/chisel": patch
---

`checkMachine` takes `stateSpace` (`chisel model-check --state-space`): the report then carries `stateSpace`, which breaks the states reached down by field. For each field it gives the values the field took, how many times it multiplies the states, whether no command writes it, and whether a rule reads it (an invariant, transition, requires, goal, terminal or liveness property, a column, the update of another field or the starts); a field nothing reads gets a line of advice, such as `retries takes 10 values and no rule reads it, so it multiplies the states by 10: leave it out of the state or give it fewer values`. A field is `unread` only where every place that could read it was read; anything unreadable leaves it `unknown` and gives no advice. Off by default, and no answer, counterexample or count changes.
