import ChiselTla.Parse
import ChiselTla.OutcomesTree

/-!
# The module `toTla` writes

`toTla` in `src/tla.ts` writes one TLA+ module for a machine: a header, the sets of states and commands, `Step`, the `Outcomes` of a command with
effects, `Init`, `Next`, and an invariant, a transition and a precondition for each one the machine declares. Most of its lines are the same text
for every machine (`Next`, `TypeOK`, `Budget`, `Plans`); the rest hold a tree of `Syntax.lean` in a hole: the elements of a set, the body of `Step`,
the rule of an invariant, a transition, a precondition, a negated goal or the terminal predicate.

A line is a `Pattern`, text with holes, and a module is the patterns its `Shape` gives (`Shape.lines`) filled with trees (`fills`). The shape is
what the machine decides about the text outside the holes: its name, whether it has effects and crashes, whether a precondition reads the last
command (`last`), the field the commands are told apart by, how many of each there are. `renderModule` writes the lines (each pattern ends in its own newline, except `====`) and
`readModule` reads them back for the same shape, so a text is accepted only if it is exactly what the shape and the trees write.

The text outside the holes has no meaning in this file (`Budget.lean` gives `Budget` its own): `Next`, `Plans` and the rest are checked as text against the one `Compiler`
writes (`lake exe validate`), and what they mean is the business of `Machine.lean`, `Run.lean` and `Interleave.lean`. `Outcomes` is the exception: its lines are the rendering of the
tree `outcomesTree` (`OutcomesTree.lean`), which `validate` reads back with `parseODef` and whose meaning `OutcomesMeaning.lean` proves is `outcomesOf`.
-/
namespace ChiselTla

/-- One piece of a line: text, or a hole for a tree. -/
inductive PItem where
  | lit (s : List Char)
  | hole

abbrev Pattern := List PItem

def Pattern.holes : Pattern → Nat
  | [] => 0
  | .lit _ :: p => Pattern.holes p
  | .hole :: p => Pattern.holes p + 1

/-- Every hole is followed by text that begins with a space, a comma, a brace or a parenthesis (nothing the end of a form can run on into), or, last in
a line, by the newline. -/
def Pattern.ok : Pattern → Bool
  | [] => true
  | .lit _ :: p => Pattern.ok p
  | .hole :: .lit (c :: _) :: p => (c == ' ' || c == ',' || c == '}' || c == ')' || c == '\n') && Pattern.ok p
  | .hole :: _ => false

/-- The line with each hole filled by the next tree. -/
def Pattern.fill : Pattern → List TX → List Char
  | [], _ => []
  | .lit s :: p, ts => s ++ Pattern.fill p ts
  | .hole :: _, [] => []
  | .hole :: p, t :: ts => t.render ++ Pattern.fill p ts

/-- The trees the line holds, and what follows it, where it is the line `p`. -/
def Pattern.read (fuel : Nat) : Pattern → List Char → Option (List TX × List Char)
  | [], cs => some ([], cs)
  | .lit s :: p, cs => do
    let r ← dropLit s cs
    Pattern.read fuel p r
  | .hole :: p, cs => do
    let (t, r) ← pTX fuel cs
    let (ts, r') ← Pattern.read fuel p r
    some (t :: ts, r')

/-- How a transition is written: as `previous = state \/ (rule)`, or, when it pairs the elements of an array by a key (`Compiler.paired`), with the uniqueness
of the key in each state and a quantifier over the pairs. The collection, the elements and the key's access are trees in the holes. -/
inductive TrKind where
  | plain
  | arr
  deriving DecidableEq

/-- What a machine decides about the text outside the holes. -/
structure Shape where
  name : String
  maxCommands : Nat
  /-- some command has an effect: `Outcomes`, `stopped` and `Plans` are written -/
  effectful : Bool
  crashes : Bool
  /-- how a precondition reads the field the commands are told apart by (`.type`, `["a b"]`), empty where they have none -/
  disc : List Char
  /-- the case each precondition is for; `last` is a variable of the module when there is one -/
  tags : List String
  /-- the table `Rank` the module writes when a rule orders text: the strings of the module in code point order -/
  rank : Option (List String)
  nStates : Nat
  nCommands : Nat
  nInits : Nat
  nInvs : Nat
  trs : List TrKind
  nGoals : Nat
  terminal : Bool

def Shape.hasLast (sh : Shape) : Bool := !sh.tags.isEmpty

def nat (n : Nat) : List Char := digitsOf n

/-- `{` then `n` holes separated by `, ` then `}`. -/
def holesSep : Nat → Pattern
  | 0 => []
  | 1 => [.hole]
  | n + 2 => .hole :: .lit ", ".toList :: holesSep (n + 1)

def lits (s : String) : PItem := .lit s.toList

def setPattern (pre : String) (n : Nat) (post : String) : Pattern :=
  [lits (pre ++ "{")] ++ holesSep n ++ [lits ("}" ++ post ++ "\n")]

/-- The lines of `outcomesDefinition` of `src/tla.ts`: the rendering of the tree `outcomesTree` (`OutcomesTree.lean`), whose meaning `eval_outcomesTree`
(`OutcomesMeaning.lean`) proves is `outcomesOf`. -/
def outcomesLines (crashes : Bool) : List String := outcomesText crashes

def plansLine : String :=
  "Plans == \\A c \\in IF pending = <<>> THEN CommandDomain ELSE {Head(pending)}: LET r == Step(state, c) IN \"effects\" \\in DOMAIN r => (\\A e \\in {r.effects[i]: i \\in 1..Len(r.effects)}: e.state \\in StateDomain /\\ (e.hasFailure => e.failure \\in StateDomain)) /\\ \\A j \\in 1..Len(r.commands): r.commands[j] \\in CommandDomain"

/-- `Rank == <<"a", "b">>`, written as `rankLines` of `src/tla.ts` does. -/
def rankLine (table : List String) : String :=
  "Rank == <<" ++ ", ".intercalate (table.map fun t => String.ofList (renderString t)) ++ ">>"

def Shape.variables (sh : Shape) : String :=
  "VARIABLES state, pending, previous, depth" ++ (if sh.effectful then ", stopped" else "") ++ (if sh.hasLast then ", last" else "")

def Shape.lastOf (sh : Shape) (command : String) : String :=
  if sh.hasLast then " /\\ last' = " ++ command else ""

def Shape.nextLines (sh : Shape) : List String :=
  if sh.effectful then
    [ "Next == \\/ (\\E c \\in CommandDomain: \\E r \\in Outcomes(state, c): /\\ pending = <<>> /\\ state' = r.state /\\ pending' = r.commands /\\ previous' = state /\\ depth' = 1 /\\ stopped' = r.stopped" ++ sh.lastOf "c" ++ ")",
      "        \\/ (/\\ Len(pending) > 0 /\\ depth < MaxCommands /\\ \\E r \\in Outcomes(state, Head(pending)): /\\ state' = r.state /\\ pending' = (IF r.died THEN <<>> ELSE Tail(pending) \\o r.commands) /\\ previous' = state /\\ depth' = depth + 1 /\\ stopped' = r.stopped" ++ sh.lastOf "Head(pending)" ++ ")" ]
  else
    [ "Next == \\/ (\\E c \\in CommandDomain: /\\ pending = <<>> /\\ state' = Step(state, c).state /\\ pending' = Step(state, c).commands /\\ previous' = state /\\ depth' = 1" ++ sh.lastOf "c" ++ ")",
      "        \\/ (/\\ Len(pending) > 0 /\\ depth < MaxCommands /\\ state' = Step(state, Head(pending)).state /\\ pending' = Tail(pending) \\o Step(state, Head(pending)).commands /\\ previous' = state /\\ depth' = depth + 1" ++ sh.lastOf "Head(pending)" ++ ")" ]

def textLine (s : String) : Pattern := [lits (s ++ "\n")]

def indexed (n : Nat) (f : Nat → Pattern) : List Pattern := (List.range n).map f

/-- A precondition, as `preconditions` of `toTla` writes it: the rule `P` is `(rule)`. -/
def Shape.reqPattern (sh : Shape) (i : Nat) (tag : String) : Pattern :=
  let pre := "Req".toList ++ nat i ++ " == IF depth = 0 THEN TRUE ELSE IF last".toList ++ sh.disc ++ " = ".toList ++ renderString tag ++ " THEN ".toList
  if sh.effectful then
    [.lit (pre ++ "IF stopped THEN (~(".toList), .hole, lits ") => previous = state) ELSE ((", .hole, lits ") <=> previous # state) ELSE TRUE\n"]
  else
    [.lit (pre ++ "(".toList), .hole, lits ") <=> previous # state ELSE TRUE\n"]

def trPatternWith (pre : String) (i : Nat) : TrKind → Pattern
  | .plain => [.lit (pre.toList ++ nat i ++ " == previous = state \\/ (".toList), .hole, lits ")\n"]
  | .arr =>
    let uniq : Pattern := [lits "(\\A x, y \\in 1..Len(", .hole, lits "): x = y \\/ ", .hole, lits " # ", .hole, lits ")"]
    [.lit (pre.toList ++ nat i ++ " == previous = state \\/ (".toList)] ++ [lits "("] ++ uniq ++ [lits " /\\ "] ++ uniq
    ++ [lits " /\\ \\A i \\in 1..Len(", .hole, lits "): \\A j \\in 1..Len(", .hole, lits "): ", .hole, lits " # ", .hole, lits " \\/ ", .hole, lits " = ", .hole,
        lits " \\/ (", .hole, lits "))", lits ")\n"]

def trPattern (i : Nat) (k : TrKind) : Pattern := trPatternWith "Transition" i k

/-- The hole includes the negation, so the reader evaluates exactly what TLC checks. -/
def Shape.goalLines (sh : Shape) : List Pattern :=
  indexed sh.nGoals fun i => [.lit ("Goal".toList ++ nat i ++ " == ".toList), .hole, lits "\n"]

def Shape.terminalLines (sh : Shape) : List Pattern :=
  if sh.terminal then
    [ [lits "Terminal == ", .hole, lits "\n"],
      textLine "Stuck == pending # <<>> \\/ Terminal \\/ \\E c \\in CommandDomain: Step(state, c).state # state \\/ Step(state, c).commands # <<>>",
      textLine "Quiet == pending # <<>> \\/ \\A c \\in CommandDomain: Step(state, c).commands = <<>>" ]
  else []

/-- The lines of the module, each as a pattern; the last, `====`, has no newline after it. -/
def Shape.lines (sh : Shape) : List Pattern :=
  [ textLine ("---- MODULE " ++ sh.name ++ " ----"),
    textLine "EXTENDS Naturals, Integers, Sequences",
    textLine "CONSTANT Null" ]
  ++ sh.rank.toList.map (fun table => textLine (rankLine table))
  ++ [ textLine sh.variables,
    textLine ("MaxCommands == " ++ toString sh.maxCommands),
    setPattern "StateDomain == " sh.nStates "",
    setPattern "CommandDomain == " sh.nCommands "",
    [lits "Step(s, c) == ", .hole, lits "\n"] ]
  ++ (if sh.effectful then (outcomesLines sh.crashes).map textLine else [])
  ++ [ setPattern "Init == /\\ state \\in " sh.nInits (" /\\ pending = <<>> /\\ previous = state /\\ depth = 0" ++ (if sh.effectful then " /\\ stopped = FALSE" else "") ++ (if sh.hasLast then " /\\ last = <<>>" else "")) ]
  ++ sh.nextLines.map textLine
  ++ [ textLine "TypeOK == /\\ state \\in StateDomain /\\ \\A i \\in 1..Len(pending): pending[i] \\in CommandDomain",
       textLine "Budget == pending = <<>> \\/ depth < MaxCommands" ]
  ++ (if sh.effectful then [textLine plansLine] else [])
  ++ indexed sh.nInvs (fun i => [.lit ("Inv".toList ++ nat i ++ " == ".toList), .hole, lits "\n"])
  ++ sh.trs.zipIdx.map (fun (k, i) => trPattern i k)
  ++ (sh.tags.zipIdx.map fun (t, i) => sh.reqPattern i t)
  ++ sh.goalLines ++ sh.terminalLines
  ++ [ [lits "===="] ]

/-- The trees of the lines, one list for each line, in the order of `Shape.lines`. -/
abbrev Fills := List (List TX)

/-- The text of the lines filled in. -/
def renderLines : List Pattern → Fills → List Char
  | [], _ => []
  | _ :: _, [] => []
  | p :: ps, f :: fs => Pattern.fill p f ++ renderLines ps fs

def readLines (fuel : Nat) : List Pattern → List Char → Option Fills
  | [], [] => some []
  | [], _ :: _ => none
  | p :: ps, cs => do
    let (f, r) ← Pattern.read fuel p cs
    let fs ← readLines fuel ps r
    some (f :: fs)

/-- The trees `cs` is the text of, for the module of `sh`. -/
def readModule (fuel : Nat) (sh : Shape) (cs : List Char) : Option Fills := readLines fuel sh.lines cs

def renderModule (sh : Shape) (fills : Fills) : List Char := renderLines sh.lines fills

end ChiselTla
