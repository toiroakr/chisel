---
"@toiroakr/chisel": patch
---

feat: `replayMachine` says what was issued and what was read, compares what a command answers, and can reset straight to each state

- Failure reasons now show each command as issued—its case followed by its fields (`After create, find {"name":""} the machine reaches …`), truncated to 120 characters. Previously, they showed only the case, so a failure of `find ""` read like one of `find "dev"`.
- Where the code answers a state the machine's schema refuses, the step holds it as `read` and the reason writes it before the schema's issues. It was dropped.
- Where the `requires` precondition of a command is false and the machine's update changes the state all the same, a disagreement on the state says so. The update always runs and its resulting state is compared; a throw is additionally permitted where `requires` is false.
- `answers: ({ state, command, next, faults }) => answer` says what a command answers, compared with what the subject's `run` returned, so an exit code or an error code needs no field in the machine's state. `run` may now return a value (`AnsweredStep` is exported from `/verification`).
- `resetTo: "state"` runs each command from a reset straight to the state before it, so `run` is called once for each replay. It never builds up what the code keeps outside its state, which the default replay does; with `maxFailures` it lists disagreements up to the configured limit.

- Reports from direct resets carry `resetTo: "state"`, and verification evidence distinguishes the individual commands from replayed command sequences.
