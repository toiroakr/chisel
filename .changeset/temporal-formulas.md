---
"@toiroakr/chisel": patch
---

`specifyMachine` accepts `always`, `eventually` and `infinitelyOften` beside `leadsTo` in `liveness`, all from `@toiroakr/chisel/verification` and read by `checkMachine` on the settled states, and `strongFair` beside `fair`. A violated `eventually` or `infinitelyOften` is a lasso, an `always` one a finite run, and a lasso that exists only for want of fairness says which `fair` or `strongFair` declaration removes it. `checkMachineTla` and `simulateMachine` refuse every formula with a reason, as they refused `leadsTo`. The commands of the machine check, not the runtime entry, carry the change.
