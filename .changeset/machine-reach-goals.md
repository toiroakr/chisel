---
"@toiroakr/chisel": patch
---

`specifyMachine` takes `reaches: [reach(name, state => …)]`, states the machine must be able to reach, and `checkMachine` reports each as `reached` (with the shortest commands to it), `unreached` (only after an exhaustive search) or `undetermined` (for example a `maxStates` or `maxDepth` cut-off, or a violation that ended the search first). `chisel model-check` prints each goal, exits 1 unless every goal is reached, and selects goals by name with `--only` / `--except`. `checkMachineTla`, `--engine tla` and `--simulate` refuse a machine with goals.
