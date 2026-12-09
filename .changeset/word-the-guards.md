---
"@toiroakr/chisel": patch
---

`chisel diagram` now words the condition on an arrow by the `describe` text of the state or command field and the `labels` of the enum value (`advance [migration 1 ships a script = true]`, `advance [not restricted]`) instead of the raw field name and value, and the function root gains `describe(schema, text)` so a model written against it can describe its fields and the cases of its input, which a decision table then shows as the condition.
