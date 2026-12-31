---
"@toiroakr/chisel": patch
---

`simulateMachine` takes `traces: n` (`model-check --simulate --traces n`), which keeps the first `n` runs that broke nothing as inputs for a test, and `draw: "accepted"` (`--draw accepted`), which leaves commands the machine refuses out of the runs. `--out-itf` and `--mbt` now work with `--simulate`.
