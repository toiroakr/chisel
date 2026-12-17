---
"@toiroakr/chisel": patch
---

Say an ensures clause in fewer lines. `clause.only(name, answer, c.is({ ... }))` says the answer is given only when the condition holds (the other way round from `clause.never`), `clause.never` and `clause.only` take a `c.oneOf([...])` for several answers, and `c.is` of a list, `c.is([{ ... }, { ... }])`, holds when any of its conditions does, so a rule that needs "either of" stays out of `clause.always`.
