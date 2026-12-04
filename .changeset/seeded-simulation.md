---
"@toiroakr/chisel": patch
---

Add `simulateMachine(specification, { runs, steps, seed })` and `chisel model-check <file> --simulate [--seed N] [--runs N] [--steps N]`: a seeded random simulation for machines too large to enumerate. It answers `broken` with a trace or `undetermined`, never `held`, and prints `Use seed=<n> to reproduce`.
