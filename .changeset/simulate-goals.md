---
"@toiroakr/chisel": patch
---

`simulateMachine` (and `chisel model-check --simulate`) now reads `reaches` and `terminal` instead of throwing on `terminal` and ignoring `reaches`. A goal a walk enters is `reached` in the report's `reached`, with the commands of that walk; one no walk enters is `undetermined`, never `unreached`. A walk into a state that is not terminal and that no command changes is `broken` with its trace, when every command was enumerated. A machine with neither answers as before.
