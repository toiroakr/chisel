---
"@toiroakr/chisel": patch
---

Add `and`, `or`, `not`, `implies`, `iff` and `ite` to `@toiroakr/chisel/runtime` and `@toiroakr/chisel/full`, and let `and`, `or`, `not` and `choose` of the package root take `true` or `false` as well as a rule. A constant is folded away where the rule is built: `and(true, x)` is `x`, `and(false, x)` is `false`, `or(true, x)` is `true`, and `choose(true, a, b)` is `a`, so a machine that joins conditions in a loop no longer writes its own constant handling. Called with rules alone, the root's `and`, `or` and `not` build the same rules as before.
