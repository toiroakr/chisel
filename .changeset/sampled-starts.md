---
"@toiroakr/chisel": patch
---

`checkMachine` takes `sampleStarts` and `seed` (`chisel model-check --sample-starts N --seed S`): where the starts of `initialFrom` are too many to list, it draws that many with the draw `simulateMachine` makes and searches each exhaustively. A violation is `broken` with its shortest trace; otherwise the answer is `undetermined`, never `held`, and `report.sample` (starts searched, candidates, seed) and the reason name the sample size, the number of candidates, the states searched and the seed. Without the option nothing changes.
