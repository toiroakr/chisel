---
"@toiroakr/chisel": patch
---

Close two gaps with Quint's tooling. `toItf(trace, { mbt: { command } })` (`chisel model-check --out-itf <file> --mbt`) writes `mbt::actionTaken` and `mbt::nondetPicks` into every state of a counterexample, as `quint run --mbt` does, so a model-based-testing driver can follow it. Each entry of `simulateMachine`'s `reached` now carries `observedIn`, the number of runs that entered the goal, which `chisel model-check --simulate` prints as `entered in N of M runs`.
