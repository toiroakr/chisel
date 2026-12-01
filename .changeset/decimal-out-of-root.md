---
"@toiroakr/chisel": minor
---

Make the package root tree-shake: a bundle of `@toiroakr/chisel` keeps only what it uses. A bundle that runs one model with `performSync` falls from 129,985 to 80,099 bytes unminified (67,949 to 42,530 minified, 21,853 to 14,238 gzipped), and one that never uses a decimal no longer carries decimal.js.

Breaking: decimal.js is no longer loaded by the root. `decimal()`, `round`, `divide`, and decoding a `decimal` field throw `Decimals need decimal.js, which the runtime entry leaves out: import from "@toiroakr/chisel/full" or "@toiroakr/chisel/decimal"` unless `/full`, `/verification`, the `chisel` CLI or `/decimal` has been loaded in the process. Production code that holds decimals through the root alone must add `import "@toiroakr/chisel/decimal"` once.

Breaking: the root no longer runs the checks made when a behavior is declared. `implement`, `behavior` and `refine` do not throw for a guard comparing a decimal with a value off its grid, a read of a field that may be left out, a `match` that misses a case, a dependency used without being declared, an `ensures` clause or a `refine` rule breaking those laws, or a construction missing from `constructs`; and `placeholder()` of a schema with invariants returns the value of its kind instead of one that keeps them. `/full`, `/verification` and the CLI register the checks as before. To keep them where the root is used, import `@toiroakr/chisel/checks` once, for example in a test setup file.
