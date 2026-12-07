---
"@toiroakr/chisel": patch
---

`chisel explain <file> --lint report.md` (and `lintOverclaims(text, explanation)` in `@toiroakr/chisel/verification`) checks a written report against the explanation: it lists each sentence that says `no bugs`, uses a universal word without saying what the search reached, or uses one of a law whose evidence is only sampled, assumed, refuted or unestablished, and exits 1 when there is one.
