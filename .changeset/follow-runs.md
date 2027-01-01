---
"@toiroakr/chisel": patch
---

Add `followRuns` to `@toiroakr/chisel/verification`: hold code that goes through many steps in one call, such as a deploy, to drawn runs of a machine. Add the Vitest matchers `toHavePassed`, `toFindNoViolation` and `toReachEveryGoal`, which print where the code differs for `followRuns`, `replayMachine`, `checkRecovery`, `checkConcurrency`, `replayRecording` and `simulateMachine`.
