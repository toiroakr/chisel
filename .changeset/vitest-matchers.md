---
"@toiroakr/chisel": patch
---

Add Vitest matchers `toBeVerified`, `toBeHeld` and `toKillAllMutants` (`@toiroakr/chisel/vitest`) that print the decision, the failing clause and the counterexample one field per line, and the plain functions they are made of (`@toiroakr/chisel/matchers`). Vitest 5 or later is an optional peer dependency.
