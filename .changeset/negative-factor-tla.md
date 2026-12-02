---
"@toiroakr/chisel": patch
---

Write a negative literal operand of a product in parentheses in the TLA+ translation: `x * -2` is a precedence conflict that tla-ts and TLC refuse, so a model multiplying by a negative constant was reported `undetermined`.
