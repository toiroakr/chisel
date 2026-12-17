---
"@toiroakr/chisel": patch
---

A behavior may leave out `effects`. `perform` and `performSync` then answer the result itself instead of `{ result, effects }`, a model may answer `{ result }`, an example row writes `expect` as the result, and a conformance subject answers the result. A behavior that writes `effects` is unchanged; `performExecution` and `performExecutionSync` answer `{ result, effects }` for either. Both the full and the lean entry take it.
