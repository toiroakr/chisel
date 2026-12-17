---
"@toiroakr/chisel": patch
---

A machine whose state holds a value shaped like a rule, such as `{ kind: "compare", operator: "==", left: 3, right: 4 }`, no longer fails with `$.saved: Expected an object` when its update writes that value back. The update template reads a copy of a rule as a condition only where the copy holds a term (a comparison with a term on one side, a quantifier over a term, a relation on a term, a connective of rules); a value without one is state data and is kept as written.

A hand-written object with no term in it, such as a comparison of two constants or an empty `and`, cannot be told from state data and is read as data; write the condition with the term operators to have it read as one.
