import ChiselTla.Module

/-!
# The module `proveMachine` writes

`proveMachine` in `src/tla.ts` writes one TLA+ module, `ChiselInduction`, whose theorems say that a machine keeps its invariants: `Step`, the `Outcomes` of a command with effects, `StateOK` and
`CommandOK` (the schemas of the state and of the command as formulas), `InitState`, an `Inv` for each invariant, and a `THEOREM` for the initial states, the state a step leaves, the commands it emits, each
invariant, each transition and each precondition. As in `Module.lean`, the lines are `Pattern`s and a hole holds a tree of `Syntax.lean`: the body of `Step`, the elements of the set of initial states,
the rule of an invariant, a transition, a precondition. The text outside the holes (`Outcomes`, the theorems, and the schema formulas, which the shape carries as the text `Compiler.schema` writes) is
checked as text against the one `Compiler` writes (`lake exe validate`), and what it means is the business of the prover.

A transition reads the state a step leaves: `r.state` where the machine has effects (`\A r \in Outcomes(s, c)`), `Step(s, c).state` where it has none (`TX.call`).
-/
namespace ChiselTla

/-- What a machine decides about the text of its induction module outside the holes. -/
structure NShape where
  /-- some command has an effect: `Outcomes` is written, and each theorem is about every outcome `r` -/
  effectful : Bool
  crashes : Bool
  /-- how a precondition reads the field the commands are told apart by (`.type`, `["a b"]`) -/
  disc : List Char
  /-- the case each precondition is for -/
  tags : List String
  /-- the text after `StateOK(s) == ` and after `CommandOK(c) == `, as `Compiler.schema` writes them -/
  stateOK : List Char
  commandOK : List Char
  /-- `unchangedFormula` of the state schema, of `s` and of the state a step leaves -/
  unchanged : List Char
  nInits : Nat
  nInvs : Nat
  /-- how many transitions: a state with an array of objects, which pairing by a key needs, is refused by `proveMachine`, so none is paired -/
  nTrs : Nat

/-- Where a theorem reads the state, the commands and the stop a step leaves. -/
def NShape.out (sh : NShape) : String := if sh.effectful then "r" else "Step(s, c)"

def NShape.invNames (sh : NShape) : List String := (List.range sh.nInvs).map fun i => "Inv" ++ String.ofList (nat i)

/-- `StateOK(s) /\ CommandOK(c) /\ Inv0(s) …`, the assumption of every theorem about a step. -/
def NShape.assumption (sh : NShape) : String :=
  " /\\ ".intercalate (["StateOK(s)", "CommandOK(c)"] ++ sh.invNames.map (· ++ "(s)"))

def NShape.defs (sh : NShape) : String :=
  ", ".intercalate (["Step"] ++ (if sh.effectful then ["Outcomes"] else []) ++ ["StateOK", "CommandOK"] ++ sh.invNames)

/-- A theorem about every step: the body, as pattern items, between what the translator writes before and after it. -/
def NShape.about (sh : NShape) (body : Pattern) : Pattern :=
  [lits ("THEOREM \\A s, c: (" ++ sh.assumption ++ ") => " ++ (if sh.effectful then "\\A r \\in Outcomes(s, c): " else ""))] ++ body
  ++ [lits " PROOF BY DEF ", lits (sh.defs ++ "\n")]

def NShape.initialLine (sh : NShape) : Pattern :=
  [lits ("THEOREM \\A s: InitState(s) => (StateOK(s)" ++ "".intercalate (sh.invNames.map fun n => " /\\ " ++ n ++ "(s)") ++ ") PROOF BY DEF InitState, StateOK"
    ++ "".intercalate (sh.invNames.map fun n => ", " ++ n) ++ "\n")]

/-- A transition theorem. -/
def NShape.transitionLine (sh : NShape) : Pattern :=
  sh.about [lits ("(s = " ++ sh.out ++ ".state \\/ ("), .hole, lits "))"]

/-- `c<disc> = "tag"`, the case a precondition is for. -/
def NShape.isTag (sh : NShape) (tag : String) : String := "c" ++ String.ofList sh.disc ++ " = " ++ String.ofList (renderString tag)

/-- The two theorems of a precondition: it allows the change, and it forces it. -/
def NShape.requireLines (sh : NShape) (tag : String) : List Pattern :=
  let un := String.ofList sh.unchanged
  [ sh.about [lits ("(" ++ sh.isTag tag ++ " => (" ++ un ++ " \\/ ("), .hole, lits ")))"],
    sh.about [lits ("(" ++ sh.isTag tag ++ " => (" ++ (if sh.effectful then "r.stopped \\/ " else "") ++ "~("), .hole, lits ") \\/ ~(", lits (un ++ ")))")] ]

/-- The lines of the module, each as a pattern; the last, `====`, has no newline after it. -/
def NShape.lines (sh : NShape) : List Pattern :=
  [ textLine "---- MODULE ChiselInduction ----",
    textLine "EXTENDS Naturals, Integers, Sequences",
    [lits "Step(s, c) == ", .hole, lits "\n"] ]
  ++ (if sh.effectful then (outcomesLines sh.crashes).map textLine else [])
  ++ [ [.lit ("StateOK(s) == ".toList ++ sh.stateOK ++ "\n".toList)],
       [.lit ("CommandOK(c) == ".toList ++ sh.commandOK ++ "\n".toList)],
       setPattern "InitState(s) == s \\in " sh.nInits "" ]
  ++ indexed sh.nInvs (fun i => [.lit ("Inv".toList ++ nat i ++ "(s) == ".toList), .hole, lits "\n"])
  ++ [ sh.initialLine,
       sh.about [lits "StateOK(" , lits (sh.out ++ ".state)")],
       sh.about [lits ("\\A i \\in 1..Len(" ++ sh.out ++ ".commands): CommandOK(" ++ sh.out ++ ".commands[i])")] ]
  ++ sh.invNames.map (fun n => sh.about [lits (n ++ "(" ++ sh.out ++ ".state)")])
  ++ indexed sh.nTrs (fun _ => sh.transitionLine)
  ++ sh.tags.flatMap sh.requireLines
  ++ [ [lits "===="] ]

def readInduction (fuel : Nat) (sh : NShape) (cs : List Char) : Option Fills := readLines fuel sh.lines cs

def renderInduction (sh : NShape) (fills : Fills) : List Char := renderLines sh.lines fills

end ChiselTla
