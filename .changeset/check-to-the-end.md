---
"@toiroakr/chisel": patch
---

`chisel check --to-the-end` (`toTheEnd: true` in `CheckOptions`) lifts the limit on the ways listed, so a decision with more ways than `--feasibility-ways` is measured as written instead of being left in `toBeChangedFirst`, and the report names it in `measuredPastLimit`. It is bounded only by `--timeout`: a run cut by it prints that the measurement is undetermined and exits 1, never satisfied. Without the flag nothing changes, and `--strict` still fails on the unmeasured decision.
