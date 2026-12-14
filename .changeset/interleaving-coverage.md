---
"@toiroakr/chisel": patch
---

Keep distinct interleavings and terminal states when their JSON representations coincide. Include negative zero when enumerating interleaving starts and proof inputs. Preserve the sign in CLI counterexamples for replay. Safety certificates now prove that every translated successful-effect prefix replays from the same start, even for cyclic emissions.
