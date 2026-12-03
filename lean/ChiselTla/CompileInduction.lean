import ChiselTla.CompileInterleave
import ChiselTla.ModuleInduction

/-!
# What `proveMachine` writes

`compInduction` writes, as a shape and the trees of its holes, the module `proveMachine` in `src/tla.ts` writes for a machine. The pieces are compiled in the order it compiles them (one counter for the
names a quantifier, a `LET` and a comprehension take): `Step`, the schema of the state, the schema of the command, the invariants, the transitions, the preconditions, then the initial states.

The schema of the state and that of the command are text, as `CommandOK` is in `CompileInterleave.lean`; unlike the interleavings translation, `proveMachine` writes the schema of an array and of an optional field.
A transition reads the state a step leaves as the local `after`: `r.state` where the machine has effects, `Step(s, c).state` where it has none. The module has no table `Rank`, so a machine whose rules order text is outside the fragment.
-/
namespace ChiselTla

def accessText (f : String) : String := String.ofList (stepsOf [f]).render

/-- `unchangedFormula` of `src/tla.ts`: the state is the same field by field, a field that may be left out being there in both or in neither. -/
partial def unchangedOf (sch : SchemaN) (before after : String) : String :=
  match sch with
  | .object fields _ =>
    let parts := fields.map fun (f, child) =>
      match child with
      | .optional inner =>
        "((" ++ quoted f ++ " \\in DOMAIN " ++ before ++ " <=> " ++ quoted f ++ " \\in DOMAIN " ++ after ++ ") /\\ (" ++ quoted f ++ " \\in DOMAIN " ++ before ++ " => "
          ++ unchangedOf inner (before ++ accessText f) (after ++ accessText f) ++ "))"
      | _ => unchangedOf child (before ++ accessText f) (after ++ accessText f)
    "(" ++ (if parts.isEmpty then "TRUE" else " /\\ ".intercalate parts) ++ ")"
  | _ => before ++ " = " ++ after

structure InductionN where
  effectful : Bool
  crashes : Bool
  /-- the field the commands are told apart by, when they are a sum -/
  disc : Option String
  step : ExprN
  stateSchema : SchemaN
  commandSchema : SchemaN
  invariantRules : List RuleN
  transitions : List RuleN
  /-- each case with the rule its precondition holds -/
  requires : List (String × RuleN)
  initial : List Val

/-- Each transition's tree, where the state a step leaves is `after`. A transition paired by the key of an array is outside: the schema formula of an array of objects is refused. -/
def compTransAfter (nm : Names) (after : TX) : List RuleN → Nat → Option (List TX × Nat)
  | [], k => some ([], k)
  | r :: rs, k => do
    let (a, k1) ← compRule nm [("after", after)] r k
    let (b, k2) ← compTransAfter nm after rs k1
    some (a :: b, k2)

def NShape.fillsOf (sh : NShape) (step : TX) (inits invs : List TX) (trs : List TX) (reqs : List TX) : Fills :=
  [[], [], [step]] ++ (if sh.effectful then (outcomesLines sh.crashes).map (fun _ => []) else [])
  ++ [[], [], inits]
  ++ invs.map (fun t => [t])
  ++ [[], [], []] ++ sh.invNames.map (fun _ => [])
  ++ trs.map (fun t => [t])
  ++ reqs.flatMap (fun t => [[t], [t]])
  ++ [[]]

/-- The text of the one `proveMachine` writes, as a shape and the trees in its holes. -/
def compInduction (m : InductionN) : Option (NShape × Fills) := do
  let nm : Names := ⟨"s", "c"⟩
  let (body, k1) ← compExpr nm [] true m.step 0
  let (sok, u1, k2) ← compSchema nm [] (.var (.root "s")) m.stateSchema k1
  let (cok, u2, k3) ← compSchema nm [] (.var (.root "c")) m.commandSchema k2
  let (invs, k4) ← compRuleList nm m.invariantRules k3
  let after : TX := .proj (if m.effectful then .var (.root "r") else .call) (.dot "state" .nil)
  let (trs, k5) ← compTransAfter nm after m.transitions k4
  let (reqs, k6) ← compRuleList nm (m.requires.map (·.2)) k5
  let (ins, _) ← compVals m.initial k6
  if m.initial.isEmpty then none else
  if !(m.requires.isEmpty) && m.disc.isNone then none else
  if !(m.requires.all fun p => writable p.1) then none else
  if (rankOf ([body] ++ invs ++ trs ++ reqs ++ ins ++ u1 ++ u2)).isSome then none else
  let access : List Char := match m.disc with
    | none => []
    | some d => (step d .nil).render
  let out := if m.effectful then "r" else "Step(s, c)"
  let sh : NShape :=
    { effectful := m.effectful
      crashes := m.crashes
      disc := access
      tags := m.requires.map (·.1)
      stateOK := sok.toList
      commandOK := cok.toList
      unchanged := (unchangedOf m.stateSchema "s" (out ++ ".state")).toList
      nInits := ins.length
      nInvs := invs.length
      nTrs := trs.length }
  some (sh, sh.fillsOf body ins invs trs reqs)

end ChiselTla
