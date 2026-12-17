---
"@toiroakr/chisel": patch
---

Add `c.is`, a condition written as the values it expects (`c.is({ owner: "application", appId: "other" })`; fields it leaves out may hold anything, a value may be `c.not("absent")` or `c.oneOf([...])`), which stands in the place of a rule in `c.cond` and `c.choose`, and `clause.never(name, condition, answer)`, which says an answer is never given when the condition holds of the input. `c.not` of a string, number or bigint now makes the value to avoid instead of being refused. `c.is` and `c.oneOf` are exported from the full entry and `@toiroakr/chisel/runtime`.
