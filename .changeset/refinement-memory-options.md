---
"@toiroakr/chisel": patch
---

`checkRefinement` keeps far less per state (the key and the way back, not the state and its steps; the trace of a counterexample is rebuilt by running its commands again) and takes `symmetry`, `fingerprint` and `sampleStarts` (with `seed`) as `checkMachine` does. With `symmetry` the map and the update are held to the declared symmetry on a sample of the states explored. `fingerprint` makes a `held` answer probabilistic (`report.fingerprint` gives the collision bound), and `sampleStarts` never answers `held`.
