---
"@toiroakr/chisel": patch
---

`replayMachine(machine, subject, { traces })` replays ITF documents (a Quint `--mbt` counterexample, a `toItf` document, a log) against the subject instead of the machine's own runs. The command of a step is named by `mbt::actionTaken` and `mbt::nondetPicks`, or found from the two states. A trace the machine does not take, or after which the code reads another state, is `failed` naming the step (`failure.trace`); a state or command the machine does not have is `undetermined`.
