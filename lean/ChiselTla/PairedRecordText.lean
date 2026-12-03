import ChiselTla.CompileModule
import ChiselTla.PairedRecord

/-!
# The text `Compiler.paired` writes for a record

`(\A key \in (DOMAIN before \cap DOMAIN after): before[key] = after[key] \/ (rule))`: the collection of each state, the entry at `key` of each, and the rule are
trees in the holes of one line, written and read back as the lines of a module are (`Pattern`). The transition of an array is the line `trPattern` writes; this is the
line of a record, which `toTla` never reaches (TLC cannot enumerate the keys of a record) and `proveMachine` writes into the formulas of its theorems.
-/

namespace ChiselTla

def recPairedPattern : Pattern :=
  [lits "(\\A key \\in (DOMAIN ", .hole, lits " \\cap DOMAIN ", .hole, lits "): ", .hole, lits " = ", .hole, lits " \\/ (", .hole, lits "))"]

/-- The trees in the holes: the record of each state, its entry at `key` in each, the rule (its `before` and `after` are those entries). -/
def compPairedRecord (nm : Names) (path : List String) (r : RuleN) (k : Nat) : Option (List TX × Nat) := do
  if !(path.all fun f => isIdent f || writable f) then none else
  let coll (root : String) : TX := (TX.paren (.var (.root root))).projOf (stepsOf path)
  let at' (c : TX) : TX := c.projOf (.at (.var (.root "key")) .nil)
  let b := coll nm.state
  let a := coll nm.command
  let (rule, k') ← compRule nm [("before", at' b), ("after", at' a)] r k
  some ([b, a, at' b, at' a, rule], k')

theorem recPairedPattern_ok : Pattern.ok recPairedPattern = true := by decide

end ChiselTla
