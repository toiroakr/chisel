---
"@toiroakr/chisel": patch
---

`simulateMachine` and `checkMachine` step a transition that chooses among many leaves about 3.6 times faster: the compiled transition asks each guard once per scope of a run and finds the first guard of a `choose` chain once for every chain that shares it, instead of once per leaf. Answers, counterexamples and the step budget are unchanged.
