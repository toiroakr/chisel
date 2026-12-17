---
"@toiroakr/chisel": patch
---

A behavior whose input is one object may write `input: c.object({ ... })` without wrapping it in `c.variants`, and `c.implement` then takes `model: input => ...` in place of `cases`: the function answers the result itself where the behavior declares no effects, and `{ result, effects }` where it does, and `model: c.todo(...)` leaves it to be decided. Values stay the plain object (no discriminant) in `perform`, example rows, generated rows and JSON; the analyses read it as a sum of one case named `input`. A behavior that takes a sum of cases is unchanged. Both the full and the lean entry take it.
