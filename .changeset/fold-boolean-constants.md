---
"@toiroakr/chisel": patch
---

Add `and`, `or`, `not`, `implies`, `iff`, `ite` and `cond` to `@toiroakr/chisel/runtime` and `@toiroakr/chisel/full`, and let `and`, `or`, `not` and `choose` of the package root take `true` or `false` as well as a rule; the package root also newly exports `implies`, `iff` and `ite`, which fold constants the same way. A constant is folded away where the rule is built: `and(true, x)` is `x`, `and(false, x)` is `false`, `or(true, x)` is `true`, and `choose(true, a, b)` is `a`, so a machine that joins conditions in a loop no longer writes its own constant handling. `ite` of the runtime and full entries also chooses between two records of booleans field by field (the package root's `ite` takes single conditions only), and `cond` picks the result of the first condition that holds from a list of condition and result pairs. Called with rules alone, the root's `and`, `or` and `not` build the same rules as before.

Add `fields` and `at` to the same entries for a state whose field names are chosen at run time: `fields` builds the object schema from a record of schemas, and `at(state, "table", "here")` reads a field by name as a term that can be compared, without casting the state.

Make a start of an `initialFrom` schema that carries many objects with an invariant of their own much less likely to be refused: each such object is drawn again where it stands, up to a fixed number of times shared by one draw of the start, so a state of forty lawful shapes no longer fails with "drew no start that meets where" in practice. A schema whose invariant no value keeps still ends with that error after its bounded retries, as before.
