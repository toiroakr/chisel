---
"@toiroakr/chisel": patch
---

A machine update can spread the state (`{ ...state, step: "y" }` keeps every field it does not name), a condition written where a value is expected is read as the boolean it holds as (a `boolean` field takes `state.a.$gte(2)` without `c.choose(…, true, false)`), and a `boolean` field given as it stands to `c.not`, `c.and`, `c.or`, `c.implies`, `c.iff` and `c.choose` is read as the condition that it is true, where it answered wrongly without an error before.
