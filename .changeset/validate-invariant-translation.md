---
"@toiroakr/chisel": patch
---

The translation validation of `checkMachineTla` and `checkInterleavingsTla` now compares each translated invariant with TypeScript, on the reachable states it walks. A translation that reads an invariant as broken where TypeScript holds it, or as held where TypeScript breaks it, is a `mismatch` naming the invariant and the state (`at state 2 TypeScript reads the invariant bounded as TRUE and the translation as FALSE`), where before only `Step` and the two domains were compared and such a fault gave a wrong `held` or `broken`. The walk stops at `validationLimit` states, and `checkInterleavingsTla` validates only where the commands can be enumerated; the report's `validation.status` says whether every reachable pair was compared (`validated`) or a spread of them (`sampled`).
