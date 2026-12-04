---
"@toiroakr/chisel": patch
---

`chisel doc <code>` explains a diagnostic code (`CHISEL001`, `CHISEL002`): its meaning, a minimal example that triggers it and the usual fix. `chisel doc --search <term>` lists the codes that match, and an unknown code exits 2 naming the known ones. The table of codes is data in `src/diagnostics.ts`, imported by the CLI only, and a test fails when a code is printed without an entry. Diagnostic lines are unchanged.
