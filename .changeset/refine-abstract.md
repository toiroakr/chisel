---
"@toiroakr/chisel": patch
---

`abstracts(name, detailed, coarse, { map })` declares a coarse view of a detailed machine, and `checkRefinement` checks that it is sound: every start maps to a coarse start, every reachable state maps to a coarse state, every step is a stutter or a step of the coarse machine, and every terminal outcome of the coarse machine is reached. `broken` says which obligation failed and carries the shortest detailed trace (and, for an unsound step, the coarse step it breaks; for a missing terminal outcome, the coarse states no detailed state maps to); a cut-off search or a command domain not all enumerated is `undetermined`, never `held`.

`specifyMachine(machine, { assumes: [assumes("approval", abstraction)] })` lets a larger machine hold the coarse machine in a state field instead of the detailed one, searched with the coarse machine's fewer states. `checkMachine` runs the refinement check and reports it in `report.assumes`; a result that held is `held` only if the refinement is `held`, otherwise `undetermined` with the reason (`refinements: false` leaves the check out and the report says `not run`). `chisel model-check` prints it, and `proveMachine`, TLA+, Lean and `checkInterleavings` refuse a specification with `assumes`. A machine without `assumes` answers exactly as before.
