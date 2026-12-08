---
"@toiroakr/chisel": patch
---

Add `diagramTrace` (in `@toiroakr/chisel/verification`) and `chisel model-check --out-sequence`: a counterexample as a Mermaid sequence diagram, with each command an arrow, each effect a participant (a failure or a death marked), the changed state fields as notes and the broken law as the last note, and a refusal above the step limit.
