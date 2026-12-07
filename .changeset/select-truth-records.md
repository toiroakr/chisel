---
"@toiroakr/chisel": patch
---

Add `select` to the package root and to `@toiroakr/chisel/runtime`: `select([[when, value], …], otherwise)` answers the value of the first condition that holds, where a value is a boolean, a rule, or a record of them nested to any depth (one record of flags per table, say). It chooses every field the way a chain of `ite` would, folding constants, and throws when the branches name different fields or join a record to a constant. `cond` stays for model expressions, since it cannot tell a record of booleans from a model that builds one.
