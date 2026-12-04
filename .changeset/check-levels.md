---
"@toiroakr/chisel": patch
---

`chisel check --level light|full` (and `check(specification, { level })`): `light` skips the stages that search or prove (the disregards check, pairs, arms and ways, fold rewrites, construction proofs, stops), names them in `skipped` and never answers `satisfied`, so an editor can get a quick answer and CI keeps the default `full`. Without a level nothing changes. The `e` profile grows by 732 characters.
