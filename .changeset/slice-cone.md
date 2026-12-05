---
"@toiroakr/chisel": patch
---

`checkMachine` takes `slice` (`chisel model-check --slice`), which leaves out of the search the state fields that no checked law can depend on. A field is left out when no invariant, goal or transition reads it, no guard or command choice reads it, and no kept field's update reads it. States that differ only in left-out fields then count as one state, so the search is smaller.

`report.slice` is `{ kept, dropped }`. The answer and the shortest counterexample are the same, and the counterexample is a run of the full machine. A bounded field, or one computed by anything but a copy, a constant or a choice (a counter, say), is kept. Where a law or the update cannot be read, or the machine declares `requires`, `terminal`, liveness, columns, symmetry or interleavings, every field is kept and `slice.reason` says why. `proveMachine`, TLA+ and Lean output are not affected. It is off by default, and without it no answer or count changes.
