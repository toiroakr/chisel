import ChiselTla.Module

/-!
# The module `interleavingsToTla` writes

`interleavingsToTla` in `src/tla.ts` writes one TLA+ module for a machine whose copies of a command run on one shared state: the variables of the
copies, `Copies`, `Step`, `Init`, the local, fault and external actions, the budget, `CommandOK` (the schema of the command as a formula), `QueueOK`, `StateOK`,
`PlanOK`, `WritesKnown`, and an invariant and a transition for each one the machine declares. As in `Module.lean`, the lines are `Pattern`s and a hole holds a tree of `Syntax.lean`:
the tuples of initial commands and external writes, the body of `Step`, the elements of the sets of states, the rule of an invariant and of a transition. The text outside the holes
(`Begin`, `Run`, `Next`, `Budget`, `QueueOK`, `WritesKnown` and `CommandOK`, which the shape carries as the text `Compiler.schema` writes) is checked as text against the one `Compiler` writes (`lake exe validate`), and what it
means is modeled in `Interleave.lean` and `EffectTrace.lean`.
-/
namespace ChiselTla

/-- What a machine decides about the text of its interleavings module outside the holes. -/
structure IShape where
  name : String
  /-- the number of copies -/
  copies : Nat
  faults : Bool
  /-- The number of writes when an environment tuple is present. -/
  external : Option Nat
  maxCommands : Nat
  rank : Option (List String)
  /-- the fields of the state schema (`Keys`), in the order the schema declares them -/
  keys : List String
  /-- the text after `CommandOK(c) == `: the schema of the command, as `Compiler.schema` writes it -/
  commandOK : List Char
  nStates : Nat
  nInits : Nat
  nInvs : Nat
  trs : List TrKind

def IShape.variables : List String :=
  ["state", "previous", "version", "status", "pc", "snap", "plan", "readVersion", "queue", "emits", "started"]

/-- `UNCHANGED <<…>>` of the variables that are not in `changed`, as `keep` of `interleavingsToTla`. -/
def ikeep (changed : List String) : String :=
  "UNCHANGED <<" ++ ", ".intercalate (IShape.variables.filter fun v => !(changed.contains v)) ++ ">>"

def iset1 (v e : String) : String := v ++ "' = [" ++ v ++ " EXCEPT ![p] = " ++ e ++ "]"

def faultLines : List String :=
  let crash := iset1 "status" "\"crashed\"" ++ " /\\ " ++ iset1 "queue" "<<>>" ++ " /\\ " ++ iset1 "emits" "<<>>"
  let keep := ikeep ["status", "queue", "emits", "previous", "state", "version"]
  [ "Crash(p) == /\\ status[p] = \"running\" /\\ " ++ crash ++ " /\\ " ++ ikeep ["status", "queue", "emits"],
    "Fail(p) == /\\ status[p] = \"running\"",
    "           /\\ LET e == plan[p][pc[p] + 1] IN",
    "              /\\ ~(e.ifUnchanged /\\ version # readVersion[p])",
    "              /\\ Settle(p, queue[p]) /\\ " ++ iset1 "emits" "<<>>",
    "              /\\ (IF e.hasFailure THEN (/\\ previous' = state /\\ state' = e.failure /\\ version' = version + 1) ELSE UNCHANGED <<previous, state, version>>)",
    "              /\\ " ++ keep,
    "WriteCrash(p) == /\\ status[p] = \"running\" /\\ pc[p] + 1 = Len(plan[p])",
    "                 /\\ LET e == plan[p][pc[p] + 1] IN",
    "                    /\\ ~(e.ifUnchanged /\\ version # readVersion[p])",
    "                    /\\ previous' = state /\\ state' = Patched(p, e) /\\ version' = (IF Wrote(p, e) THEN version + 1 ELSE version)",
    "                    /\\ " ++ crash ++ " /\\ " ++ keep ]

def IShape.scheduleLines (sh : IShape) : List String :=
  let n := toString sh.copies
  let copies := "\\E p \\in 1.." ++ n ++ ": Begin(p) \\/ Run(p)" ++
    (if sh.faults then " \\/ Crash(p) \\/ Fail(p) \\/ WriteCrash(p)" else "")
  let next := match sh.external with
    | none => ["Next == " ++ copies]
    | some k =>
      [ "External(i) == /\\ state = Changes[i][1]",
        "               /\\ previous' = state /\\ state' = Changes[i][2]",
        "               /\\ version' = 1 /\\ readVersion' = All(0)",
        "               /\\ " ++ ikeep ["previous", "state", "version", "readVersion"],
        "Next == (" ++ copies ++ ") \\/ (\\E i \\in 1.." ++ toString k ++ ": External(i))" ]
  next ++ ["Budget == \\A p \\in 1.." ++ n ++ ": ~(status[p] = \"idle\" /\\ started[p] >= " ++ toString sh.maxCommands ++ ")"]

/-- The lines between `Init` and `CommandOK`, as `interleavingsToTla` writes them. -/
def IShape.actionLines (sh : IShape) : List String :=
  let n := toString sh.copies
  [ "        /\\ status = All(\"idle\") /\\ pc = All(0) /\\ snap = All(state) /\\ plan = All(<<>>) /\\ readVersion = All(0)",
    "        /\\ queue = [p \\in 1..".append (n ++ " |-> <<Copies[p]>>] /\\ emits = All(<<>>) /\\ started = All(0)"),
    "Seen(p) == IF pc[p] = 0 THEN snap[p] ELSE plan[p][pc[p]].state",
    "Keys == {".append (", ".intercalate (sh.keys.map fun k => String.ofList (renderString k)) ++ "}"),
    "Changed(p, e, k) == IF e.hasWrites THEN (\\E i \\in 1..Len(e.writes): e.writes[i] = k) ELSE (IF k \\in DOMAIN e.state THEN (IF k \\in DOMAIN Seen(p) THEN e.state[k] # Seen(p)[k] ELSE TRUE) ELSE k \\in DOMAIN Seen(p))",
    "Patched(p, e) == [k \\in {j \\in Keys: IF Changed(p, e, j) THEN j \\in DOMAIN e.state ELSE j \\in DOMAIN state} |-> IF Changed(p, e, k) THEN e.state[k] ELSE state[k]]",
    "Wrote(p, e) == \\E k \\in Keys: Changed(p, e, k)",
    "Pend(p) == queue[p] \\o emits[p]",
    "Settle(p, q) == status' = [status EXCEPT ![p] = IF q = <<>> THEN \"finished\" ELSE \"idle\"] /\\ queue' = [queue EXCEPT ![p] = q]",
    "Begin(p) == /\\ status[p] = \"idle\"",
    "            /\\ LET r == Step(state, Head(queue[p])) IN LET q == Tail(queue[p]) \\o r.commands IN",
    "               /\\ started' = [started EXCEPT ![p] = started[p] + 1]",
    "               /\\ IF \"effects\" \\in DOMAIN r THEN",
    "                    (IF Len(r.effects) = 0 THEN (/\\ Settle(p, q) /\\ " ++ ikeep ["status", "queue", "started"] ++ ")",
    "                     ELSE (/\\ " ++ iset1 "status" "\"running\"" ++ " /\\ " ++ iset1 "snap" "state" ++ " /\\ " ++ iset1 "plan" "r.effects" ++ " /\\ " ++ iset1 "pc" "0"
      ++ " /\\ " ++ iset1 "readVersion" "version" ++ " /\\ " ++ iset1 "queue" "Tail(queue[p])" ++ " /\\ " ++ iset1 "emits" "r.commands" ++ " /\\ "
      ++ ikeep ["status", "snap", "plan", "pc", "readVersion", "queue", "emits", "started"] ++ "))",
    "                  ELSE (/\\ previous' = state /\\ state' = r.state /\\ version' = (IF r.state # state THEN version + 1 ELSE version) /\\ Settle(p, q) /\\ "
      ++ ikeep ["previous", "state", "version", "status", "queue", "started"] ++ ")",
    "Run(p) == /\\ status[p] = \"running\"",
    "          /\\ LET e == plan[p][pc[p] + 1] IN",
    "             IF e.ifUnchanged /\\ version # readVersion[p] THEN (/\\ " ++ iset1 "status" "\"refused\"" ++ " /\\ " ++ iset1 "queue" "<<>>" ++ " /\\ " ++ iset1 "emits" "<<>>"
      ++ " /\\ " ++ ikeep ["status", "queue", "emits"] ++ ")",
    "             ELSE (/\\ previous' = state /\\ state' = Patched(p, e) /\\ version' = (IF Wrote(p, e) THEN version + 1 ELSE version)",
    "                   /\\ " ++ iset1 "pc" "pc[p] + 1",
    "                   /\\ (IF pc[p] + 1 = Len(plan[p]) THEN (/\\ Settle(p, Pend(p)) /\\ " ++ iset1 "emits" "<<>>" ++ ")",
    "                      ELSE (UNCHANGED <<status, queue, emits>>))",
    "                   /\\ " ++ ikeep ["previous", "state", "version", "pc", "status", "queue", "emits"] ++ ")" ]
  ++ (if sh.faults then faultLines else [])

/-- The text after `PlanOK`'s set: `QueueOK`, then `StateOK` and `PlanOK` (set patterns), then `WritesKnown`. -/
def IShape.queueLine (sh : IShape) : String :=
  "QueueOK == \\A p \\in 1..".append (toString sh.copies ++ ": \\A i \\in 1..Len(Pend(p)): CommandOK(Pend(p)[i])")

/-- The lines of the module, each as a pattern; the last, `====`, has no newline after it. -/
def IShape.lines (sh : IShape) : List Pattern :=
  let n := toString sh.copies
  [ textLine ("---- MODULE " ++ sh.name ++ " ----"),
    textLine "EXTENDS Naturals, Integers, Sequences",
    textLine "CONSTANT Null",
    textLine ("VARIABLES " ++ ", ".intercalate IShape.variables),
    [lits "Copies == ", .hole, lits "\n"] ]
  ++ sh.rank.toList.map (fun table => textLine (rankLine table))
  ++ [ [lits "Step(s, c) == ", .hole, lits "\n"],
    textLine ("All(x) == [p \\in 1.." ++ n ++ " |-> x]"),
    setPattern "Init == /\\ state \\in " sh.nInits " /\\ previous = state /\\ version = 0" ]
  ++ (sh.actionLines.map textLine)
  ++ sh.external.toList.map (fun _ => [lits "Changes == ", .hole, lits "\n"])
  ++ (sh.scheduleLines.map textLine)
  ++ [ [.lit ("CommandOK(c) == ".toList ++ sh.commandOK ++ "\n".toList)],
    textLine sh.queueLine,
    setPattern "StateOK == state \\in " sh.nStates "",
    setPattern ("PlanOK == \\A p \\in 1.." ++ n ++ ": \\A i \\in 1..Len(plan[p]): LET e == plan[p][i] IN LET states == ") sh.nStates " IN e.state \\in states /\\ (e.hasFailure => e.failure \\in states)",
    textLine ("WritesKnown == \\A p \\in 1.." ++ n ++ ": \\A i \\in 1..Len(plan[p]): \\A j \\in 1..Len(plan[p][i].writes): plan[p][i].writes[j] \\in Keys") ]
  ++ indexed sh.nInvs (fun i => [.lit ("Inv".toList ++ nat i ++ " == ".toList), .hole, lits "\n"])
  ++ sh.trs.zipIdx.map (fun (k, i) => trPatternWith "Trans" i k)
  ++ [ [lits "===="] ]

def readInterleave (fuel : Nat) (sh : IShape) (cs : List Char) : Option Fills := readLines fuel sh.lines cs

def renderInterleave (sh : IShape) (fills : Fills) : List Char := renderLines sh.lines fills

end ChiselTla
