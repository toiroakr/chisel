import ChiselTla.Compile
import ChiselTla.Module

/-!
# What `toTla` writes

`compModule` writes, as a `Shape` and the trees of its holes, what `toTla` in `src/tla.ts` writes for a machine. The pieces are compiled in the order
`toTla` compiles them, with one counter for the names a quantifier, a `LET`, a comprehension and a record with a field that is no identifier take:
`Step`, the invariants, the transitions, the preconditions, then the states, the commands and the initial states (written into the text before
`Step`, but compiled after it).

The roots a rule reads are the two names of `Names`: `Step` reads the state `s` and the command `c`, an invariant reads the state `state` and no command, a
precondition reads the state before the command, `previous`, and the command `last`, and a transition reads `previous` and `state`, which here are
the two roots of a rule (a transition's `before` is the root `state`, its `after` the root `command`: only the names written for them differ).
-/
namespace ChiselTla

structure MachineN where
  name : String
  maxCommands : Nat
  effectful : Bool
  crashes : Bool
  /-- the field the commands are told apart by, when they are a sum -/
  disc : Option String
  step : ExprN
  invariantRules : List RuleN
  transitions : List RuleN
  /-- each case with the rule its precondition holds -/
  requires : List (String × RuleN)
  states : List Val
  commands : List Val
  initial : List Val

def compRuleList (nm : Names) : List RuleN → Nat → Option (List TX × Nat)
  | [], k => some ([], k)
  | r :: rs, k => do
    let (a, k1) ← compRule nm [] r k
    let (b, k2) ← compRuleList nm rs k1
    some (a :: b, k2)

def Shape.fillsOf (sh : Shape) (states commands initial : List TX) (step : TX) (invs trs reqs : List TX) : Fills :=
  [[], [], [], [], [], states, commands, [step]]
  ++ (if sh.effectful then (outcomesLines sh.crashes).map (fun _ => []) else [])
  ++ [initial, [], [], [], []]
  ++ (if sh.effectful then [[]] else [])
  ++ invs.map (fun t => [t])
  ++ trs.map (fun t => [t])
  ++ reqs.map (fun t => if sh.effectful then [t, t] else [t])
  ++ [[]]

/-- The text of the one `Compiler` writes, as a shape and the trees in its holes. A precondition written by `toTla` for a command schema that is not a sum
has no field to tell the cases apart by (`disc` is none), and the cases are then not told apart: it is outside the fragment. -/
def compModule (m : MachineN) : Option (Shape × Fills) := do
  let (body, k1) ← compExpr ⟨"s", "c"⟩ [] true m.step 0
  let (invs, k2) ← compRuleList ⟨"state", "command"⟩ m.invariantRules k1
  let (trs, k3) ← compRuleList ⟨"previous", "state"⟩ m.transitions k2
  let (reqs, k4) ← compRuleList ⟨"previous", "last"⟩ (m.requires.map (·.2)) k3
  let (sts, k5) ← compVals m.states k4
  let (cmds, k6) ← compVals m.commands k5
  let (ins, _) ← compVals m.initial k6
  if m.commands.isEmpty || m.maxCommands == 0 then none else
  if !(m.requires.isEmpty) && m.disc.isNone then none else
  if !(m.name.toList.all isIdentChar) || m.name.isEmpty then none else
  if !(m.requires.all fun p => writable p.1) then none else
  let access : List Char := match m.disc with
    | none => []
    | some d => (step d .nil).render
  let sh : Shape :=
    { name := m.name
      maxCommands := m.maxCommands
      effectful := m.effectful
      crashes := m.crashes
      disc := access
      tags := m.requires.map (·.1)
      nStates := sts.length
      nCommands := cmds.length
      nInits := ins.length
      nInvs := invs.length
      nTrs := trs.length }
  some (sh, sh.fillsOf sts cmds ins body invs trs reqs)

end ChiselTla
