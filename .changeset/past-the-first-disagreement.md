---
"@toiroakr/chisel": patch
---

feat: go on past the first disagreement in `replayMachine` and the first violation in `checkMachine`

- `replayMachine` takes `maxFailures`: it goes on after a disagreement and lists up to that many in `report.failures` (`report.failure` is the first). Nothing is replayed through a step the code disagreed at, and `report.unreplayed` counts the states no agreeing step led to. Without the option the replay ends at the first disagreement and the report is as before.
- `replayMachine` takes `where: ({ state, command }) => boolean`, which leaves out the steps it answers `false` for (a command, or one known disagreement) and the states only they lead to; `report.leftOut` counts them.
- `replayMachine` takes `mayThrow: ({ state, command }) => boolean`, which says where the code may refuse a command the machine runs. A `requires` written only for that made the same specification `broken` for `checkMachine`, which also holds the command to change the state wherever the precondition holds.
- `replayMachine` takes `depth: n`, which replays every sequence of at most `n` commands instead of one shortest way to each state, so code that answers differently after another way to the same state of the model is found.
- `checkMachine` takes `counterexamples: "each law"` or `"each state"` (`chisel model-check --counterexamples each-law|each-state`): the search goes on through the states that broke a law and `report.counterexamples` lists the shortest run that breaks each law, or that reaches each state breaking one, up to `maxCounterexamples` (default 100, `--max-counterexamples`).
- `checkMachine` takes `where: ({ state, command }) => boolean` too: the steps it answers `false` for are left out of the search, `report.leftOut` counts them, and a stuck state is one no command left in changes, so "is this state ever left by `deploy` alone" needs no second machine over fewer commands.
- `checkMachine` takes `faults: false` (`chisel model-check --no-faults`), as `replayMachine` does: each command is run only with every effect succeeding and the process alive, and the report says `faults: false`.
- `runMachineOutcomes` (every way one command can end, each effect succeeding or failing) and its `MachineOutcome` type are exported from `@toiroakr/chisel/verification`, with `ReplayFailure`, `ReplayedStep` and `SearchedStep`.

- `explainMachine` discloses excluded steps and fault outcomes. Held claims limited by these exclusions carry `restricted` evidence, not `exhausted`.
