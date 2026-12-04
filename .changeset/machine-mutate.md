---
"@toiroakr/chisel": patch
---

`checkMachine(specification, { mutate: true })` and `chisel model-check <file> --mutate` change the machine's guards one at a time (a comparison flipped, a whole-number constant moved by one, a conjunct left out, a guard deleted) and classify each change in `report.mutants`: `killed` (a property fails), `equivalent` (the same reachable states and outcomes as the original over the same finite domain), `gap` (it differs and every property still holds, with the shortest commands that show it) or `undetermined` (a limit cut the search; never a gap). `--mutate` is chisel-engine only and exits 1 on a gap. Without it nothing changes.
