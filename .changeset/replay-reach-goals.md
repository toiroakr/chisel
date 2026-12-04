---
"@toiroakr/chisel": patch
---

`replayMachine` adds `report.reached` when the machine declares `reaches`: for each goal, `reached` with the `trace` and `step` of the first state the subject was read back to that held it (without `traces`, the explored sequences are read: `trace` is omitted and `step` counts the commands in the sequence), `unreached` when the replay ran to its end without one, and `undetermined` when the replay failed or stopped early. It never changes `status`, a machine without goals is answered exactly as before.
