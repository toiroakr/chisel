---
"@toiroakr/chisel": patch
---

`replayMachine` adds `report.reached` when the machine declares `reaches`: for each goal, `reached` with the `trace` and `step` of the first state the subject was read back to that held it, `unreached` when the replay ran to its end without one, and `undetermined` when the replay failed or stopped early. It never changes `status`, a machine without goals is answered exactly as before, and the change is in the verification entry only (the `e` bundle is unchanged).
