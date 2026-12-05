---
"@toiroakr/chisel": patch
---

A machine reads a list element by a value of the state: `state.steps.$at(state.i).done.$eq(true)`, where only a constant index (`state.steps[0]`) worked and `state.steps[state.i]` threw `Cannot convert object to primitive value` while the machine was built (it now throws a message naming `$at(index)`). A machine that walks a list by a position in its state is checked to the same answer as the one written with one branch per index. An index outside the list reads as absent, as a constant index does: a comparison holds, and a value written into the next state fails its schema. `checkMachineTla` translates it to a sequence selection guarded by the range, and `proveMachine(specification, { backend: "lean" })` answers `undetermined` naming the construct. A term written with the index operator on a list kept failing, with the clearer message; everything else that did not use `$at` is unchanged.
