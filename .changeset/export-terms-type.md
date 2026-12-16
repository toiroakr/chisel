---
"@toiroakr/chisel": patch
---

Export `SchemaTerms<typeof Schema>`, the type of the terms a `refine` callback is handed for a schema, so a helper that builds a rule from them types its parameter instead of using `any`. `TermOf<T>` (one field) was already exported.
