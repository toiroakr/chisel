---
"@toiroakr/chisel": patch
---

`replayMachine(machine, subject, { traces })` replays recorded runs (what `fromItf` reads from an ITF document: a Quint `--mbt` counterexample, a log) against the subject instead of the machine's own runs. The command of a step is named by `mbt::actionTaken` and `mbt::nondetPicks`. A trace the machine does not take, or after which the code reads another state, is `failed` (`failure.trace` is the trace, `failure.reason` names the step); a state or command the machine does not have is `undetermined`.
