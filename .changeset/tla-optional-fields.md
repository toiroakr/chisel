---
"@toiroakr/chisel": patch
---

The TLA+ translation takes a machine whose state or command has a field that may be left out, as long as every object holding it has a field that is always there: each state or command with the field and without it is a record of its own, and a transition that leaves the field out or carries the whole state is checked against all of them. Where the field is read while it is absent, or an object has only fields that may be left out (so that its value without them is the empty object, which TLA+ writes as `{{}}` and cannot compare with a record), `checkMachineTla` says so and what to change, instead of refusing the machine up front.
