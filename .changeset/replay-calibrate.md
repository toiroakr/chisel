---
"@toiroakr/chisel": patch
---

`replayMachine(machine, subject, { traces, calibrate: true })` checks the comparison itself: for each state of each trace that replayed it resets the subject to that state with one value changed (a number by one, a boolean flipped, a string or enum replaced by another value of the machine, a field dropped, only changes that are still a state of the machine) and requires the state read back to differ. A change read back equal is a `report.calibration.gaps` entry with the trace, step and field (`path`), so a subject whose read-back ignores a field is named; a trace that is undetermined is not calibrated and is listed in `calibration.skipped` with the reason, leaving `calibration.status` `undetermined`. `calibrate` needs `traces`; without it nothing changes.
