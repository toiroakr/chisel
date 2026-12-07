---
"@toiroakr/chisel": patch
---

Ship an agent skill, `skills/chisel-explain/SKILL.md`, for explaining what a check guarantees: it starts from `chisel explain`, restates only the claims with their evidence level, asks which bug classes matter and which example cases are right, goes through the changes no law noticed, ends with what was not checked, and lints the written report with `chisel explain --lint`.
