import ChiselTla.Compile
import ChiselTla.Module

/-!
# What `toTla` writes

`compModule` writes, as a `Shape` and the trees of its holes, what `toTla` in `src/tla.ts` writes for a machine. The pieces are compiled in the order
`toTla` compiles them, with one counter for the names a quantifier, a `LET`, a comprehension and a record with a field that is no identifier take:
`Step`, the invariants, the transitions, the goals, the terminal predicate, the preconditions, then the states, the commands and the initial states (written into the text before
`Step`, but compiled after it).

The roots a rule reads are the two names of `Names`: `Step` reads the state `s` and the command `c`, an invariant reads the state `state` and no command, a
precondition reads the state before the command, `previous`, and the command `last`, and a transition reads `previous` and `state`, which here are
the two roots of a rule (a transition's `before` is the root `state`, its `after` the root `command`: only the names written for them differ).
-/
namespace ChiselTla

mutual
  /-- The strings a tree writes as values, and how many places it orders text through `Rank`: what `Compiler` keeps in `strings` and `ranked`. -/
  def TX.scan : TX → List String × Nat
    | .str s => ([s], 0)
    | .proj b ps => let x := b.scan; let y := ps.scan; (x.1 ++ y.1, x.2 + y.2)
    | .len t | .paren t | .not t => t.scan
    | .rank t => let x := t.scan; (x.1, x.2 + 1)
    | .ite c y n => let a := c.scan; let b := y.scan; let d := n.scan; (a.1 ++ b.1 ++ d.1, a.2 + b.2 + d.2)
    | .letIn _ v b => let x := v.scan; let y := b.scan; (x.1 ++ y.1, x.2 + y.2)
    | .quant _ _ o b | .comp _ o b => let x := o.scan; let y := b.scan; (x.1 ++ y.1, x.2 + y.2)
    | .fold _ _ _ o x b => let a := o.scan; let d := x.scan; let e := b.scan; (a.1 ++ d.1 ++ e.1, a.2 + d.2 + e.2)
    | .incl _ o l r => let a := o.scan; let b := l.scan; let d := r.scan; (a.1 ++ b.1 ++ d.1, a.2 + b.2 + d.2)
    | .op _ xs | .tuple xs => xs.scan
    | .record fs | .recCase _ fs => fs.scan
    | _ => ([], 0)

  def TXs.scan : TXs → List String × Nat
    | .nil => ([], 0)
    | .cons h t => let x := h.scan; let y := t.scan; (x.1 ++ y.1, x.2 + y.2)

  def TXFields.scan : TXFields → List String × Nat
    | .nil => ([], 0)
    | .cons _ v t => let x := v.scan; let y := t.scan; (x.1 ++ y.1, x.2 + y.2)

  def TXPosts.scan : TXPosts → List String × Nat
    | .nil => ([], 0)
    | .dot _ r | .key _ r => r.scan
    | .at i r => let x := i.scan; let y := r.scan; (x.1 ++ y.1, x.2 + y.2)
end

/-- The table `Rank` of a module whose trees are `ts`: none where no rule orders text, otherwise every string written, once each, in code point order. -/
def rankOf (ts : List TX) : Option (List String) :=
  let found := ts.foldl (fun (a : List String × Nat) t => let x := t.scan; (a.1 ++ x.1, a.2 + x.2)) ([], 0)
  if found.2 == 0 then none else
    some (found.1.eraseDups.mergeSort fun a b => !(decide (b < a)))

/-- A transition of a machine: one rule over `before` and `after`, or the rule a transition paired by the key `key` of the elements of the array at `path` holds
of each pair (`before` and `after` are the root `local`s of its rule). -/
inductive TransN where
  | plain (r : RuleN)
  | arr (path : List String) (key : String) (r : RuleN)

def TransN.rule : TransN → RuleN
  | .plain r | .arr _ _ r => r

structure MachineN where
  name : String
  maxCommands : Nat
  effectful : Bool
  crashes : Bool
  /-- the field the commands are told apart by, when they are a sum -/
  disc : Option String
  step : ExprN
  invariantRules : List RuleN
  goals : List RuleN
  terminal : Option RuleN
  transitions : List TransN
  /-- each case with the rule its precondition holds -/
  requires : List (String × RuleN)
  states : List Val
  commands : List Val
  initial : List Val

/-- The rules, each compiled in turn with the names `ctx` binds. -/
def compRuleListIn (nm : Names) (ctx : Ctx) : List RuleN → Nat → Option (List TX × Nat)
  | [], k => some ([], k)
  | r :: rs, k => do
    let (a, k1) ← compRule nm ctx r k
    let (b, k2) ← compRuleListIn nm ctx rs k1
    some (a :: b, k2)

def compRuleList (nm : Names) (rs : List RuleN) (k : Nat) : Option (List TX × Nat) := compRuleListIn nm [] rs k

/-- The trees in the holes of the line `Compiler.paired` writes for an array: the collection of each state, the elements at `x`, `y`, `i` and `j`, the key of each, the rule. -/
def compPaired (nm : Names) (path : List String) (key : String) (r : RuleN) (k : Nat) : Option (List TX × Nat) := do
  if !(path.all fun f => isIdent f || writable f) || !(isIdent key || writable key) then none else
  let coll (root : String) : TX := (TX.paren (.var (.root root))).projOf (stepsOf path)
  let at' (c : TX) (v : String) : TX := c.projOf (.at (.var (.root v)) .nil)
  let keyed (e : TX) : TX := e.projOf (stepsOf [key])
  let b := coll nm.state
  let a := coll nm.command
  let (rule, k') ← compRule nm [("before", at' b "i"), ("after", at' a "j")] r k
  some ([b, keyed (at' b "x"), keyed (at' b "y"), a, keyed (at' a "x"), keyed (at' a "y"), b, a,
    keyed (at' b "i"), keyed (at' a "j"), at' b "i", at' a "j", rule], k')

/-- Each transition's trees and the shape of its line. -/
def compTrans (nm : Names) : List TransN → Nat → Option (List (TrKind × List TX) × Nat)
  | [], k => some ([], k)
  | t :: ts, k => do
    let (x, k1) ← match t with
      | .plain r => do let (a, k') ← compRule nm [] r k; some ((TrKind.plain, [a]), k')
      | .arr path key r => do let (a, k') ← compPaired nm path key r k; some ((TrKind.arr, a), k')
    let (y, k2) ← compTrans nm ts k1
    some (x :: y, k2)

def Shape.fillsOf (sh : Shape) (states commands initial : List TX) (step : TX) (invs : List TX) (trs : List (List TX)) (reqs goals : List TX) (terminal : Option TX) : Fills :=
  [[], [], []] ++ (sh.rank.toList.map fun _ => []) ++ [[], [], states, commands, [step]]
  ++ (if sh.effectful then (outcomesLines sh.crashes).map (fun _ => []) else [])
  ++ [initial, [], [], [], []]
  ++ (if sh.effectful then [[]] else [])
  ++ invs.map (fun t => [t])
  ++ trs
  ++ reqs.map (fun t => if sh.effectful then [t, t] else [t])
  ++ goals.map (fun t => [TX.not t])
  ++ (terminal.toList.flatMap fun t => [[t], [], []])
  ++ [[]]

/-- The text of the one `Compiler` writes, as a shape and the trees in its holes. A precondition written by `toTla` for a command schema that is not a sum
has no field to tell the cases apart by (`disc` is none), and the cases are then not told apart: it is outside the fragment. -/
def compModule (m : MachineN) : Option (Shape × Fills) := do
  let (body, k1) ← compExpr ⟨"s", "c"⟩ [] true m.step 0
  let (invs, k2) ← compRuleList ⟨"state", "command"⟩ m.invariantRules k1
  let (trs, k3) ← compTrans ⟨"previous", "state"⟩ m.transitions k2
  let (goals, kg) ← compRuleList ⟨"state", "command"⟩ m.goals k3
  let (terminal, kt) ← compRuleList ⟨"state", "command"⟩ (if m.effectful then [] else m.terminal.toList) kg
  let (reqs, k4) ← compRuleList ⟨"previous", "last"⟩ (m.requires.map (·.2)) kt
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
      rank := rankOf ([body] ++ invs ++ (trs.flatMap (·.2)) ++ goals ++ terminal ++ reqs ++ sts ++ cmds ++ ins)
      nGoals := goals.length
      terminal := !terminal.isEmpty
      nStates := sts.length
      nCommands := cmds.length
      nInits := ins.length
      nInvs := invs.length
      trs := trs.map (·.1) }
  some (sh, sh.fillsOf sts cmds ins body invs (trs.map (·.2)) reqs goals terminal.head?)

end ChiselTla
