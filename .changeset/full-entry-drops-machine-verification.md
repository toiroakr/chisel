---
"@toiroakr/chisel": minor
---

`@toiroakr/chisel/full` no longer exports the machine verification tools: `specifyMachine`, `isMachineSpecification`, `checkMachine`, `reach`, `simulateMachine`, `checkInterleavings`, `replayMachine`, `toTla`, `checkMachineTla`, `checkInterleavingsTla` and `proveMachine`, with their types (`MachineSpecification`, `MachineReport`, `MachineTrace`, `Reach`, `SimulationReport`, `InterleavingReport`, `InterleavingStep`, `InterleavingTrace`, `MachineSubject`, `MachineReplayReport`, `ReplayFault`, `ReplayStep`, `TlaModule`, `InductiveProof`). Import them from `@toiroakr/chisel/verification`, which now also exports `replayMachine` and its types. The full entry bundle shrinks from 739,834 to about 625,000 characters.
