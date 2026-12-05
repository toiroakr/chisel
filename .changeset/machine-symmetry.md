---
"@toiroakr/chisel": patch
---

`specifyMachine` takes `symmetry`, a declaration of interchangeable names (the keys of an object in the state, a string in the state, a string in a command), and `checkMachine` then explores one state of each orbit: a deploy flow of 3 interchangeable tables went from 896 to 192 states (8,192 to 570 for 4 tables), with the same answer. A counterexample is replayed on the machine's own states and keeps its length. The declaration is checked on a sample of states and commands, not proved, so a `held` answer is conditional on it: a law that tells the items apart on the sample is refused where it is written, naming the item, and an update that does is reported by the check as `undetermined`, naming the command and the permutation. `liveness` and `columns` are refused together with `symmetry`, and `--jobs` is not used with it, since parallel groups of starts would count one orbit twice. A machine without `symmetry` is searched as before.
