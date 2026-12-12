---
"@toiroakr/chisel": patch
---

Compare the initial configurations, effect outcomes, transitions, preconditions, goals and terminal predicates in the generated TLA+ with TypeScript before checking a machine. Limited validation now samples across commands as well as states. For enumerable interleavings, check that the scheduler offers both actions for each copy when all actions are enabled.

Report an effectful goal as `unreached` after exhaustive exploration when full validation also rules out a witness hidden between effects. Keep uncertain goals `undetermined`.

Check each effect's failure state before any write, including in interleavings. Preserve the command and its arguments when exporting a TLA+ precondition counterexample as ITF.
