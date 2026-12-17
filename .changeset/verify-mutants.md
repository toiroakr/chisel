---
"@toiroakr/chisel": patch
---

`verify` takes `mutants`: changes written by hand to the places of a model named with `mutationSite`, each reported as `killed` (with the input that breaks the answer's schema, a clause or the protocol), `survived` or `undetermined`, over the same inputs the model itself is verified on. `model` keeps a place's name on the copy it makes.
