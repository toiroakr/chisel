---
"@toiroakr/chisel": patch
---

`chisel explain <file> --lint report.md` (and `lintOverclaims(text, explanation)` in `@toiroakr/chisel/verification`) checks a written report against the explanation: it lists each sentence that says `no bugs`, `bug-free`, `zero bugs`, `correct for all inputs` or `guarantees correctness`, uses a universal word (`always`, `never`, `every`, `all`, `whenever`, …) without saying what the search reached, or names a law whose evidence is only sampled, assumed, refuted or unestablished without saying so, and exits 1 when there is one. With several machines in one file, `--name` picks the one the report is checked against.
