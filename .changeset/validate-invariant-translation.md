---
"@toiroakr/chisel": patch
---

The translation validation of `checkMachineTla` and `checkInterleavingsTla` now compares each translated invariant with TypeScript, on every reachable state. A translation that reads an invariant as broken where TypeScript holds it, or as held where TypeScript breaks it, is a `mismatch` naming the invariant and the state (`at state 2 TypeScript reads the invariant bounded as TRUE and the translation as FALSE`), where before only `Step` and the two domains were compared and such a fault gave a wrong `held` or `broken`. `validation.status` `validated` now means `Step` and the invariants agree on everything compared.
