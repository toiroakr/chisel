---
"@toiroakr/chisel": patch
---

Read a `c.choose` between conditions or booleans as the condition it chooses where a condition is expected: as the condition of another `c.choose`, or an argument of `c.and`, `c.or`, `c.not`, `c.implies`, `c.iff` and `c.ite`. It used to be taken for a rule that nothing satisfies, so the run always took the `no` branch (or, under `c.not`, always the `yes` one) without an error. A branch that is neither a condition nor a boolean is now refused where the model is written. A choose nested so deep that its condition would hold more than 256 comparisons is refused as well, and so is a place of the input as one of its branches (write `.$eq(true)`).
