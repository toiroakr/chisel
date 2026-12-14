import ChiselTla.Json
import ChiselTla.Compile
import ChiselTla.CompileModule
import ChiselTla.CompileInterleave
import ChiselTla.CompileInduction
import ChiselTla.RoundTrip
import ChiselTla.RoundTripModule
import ChiselTla.OutcomesTree
import ChiselTla.PairedRecordText

/-!
# Is the text the translator writes the text of the tree it means?

`conformance/generate.ts` runs the real `Compiler` of `src/tla.ts` on rules and model expressions and writes, for each, the rule or expression
as JSON and the text the translator wrote. This program writes the same text from the same JSON (`compRule`, `compExpr`, `TX.render`) and
compares the two character by character. Where they agree, the text is the text of a tree whose meaning `TX.eval` gives.

    lake exe validate pairs.json [minimum]

A pair whose form the fragment of `Syntax.lean` does not hold (a value that is not an integer, a boolean, a string or `Null`; a relation
other than `hasKey` and `includes`) is counted as outside it, and not checked. With `minimum`, fewer checked pairs than that is a failure,
so that a generator that stopped writing pairs the fragment holds cannot pass for a run that found nothing to differ.
-/
open Lean (Json)
open ChiselTla

namespace ChiselTla.Json

/-- An operand counted in units: a constant (its places and units), a position or a length with its scale, or a linear form. -/
def units (j : Json) : Dec UnitsN := do
  match ← str (← field j "t") with
  | "const" => pure (.const (← (← field j "places").getNat?) (← int (← field j "units")))
  | "term" => pure (.term (← term (← field j "term")) (← (← field j "scale").getNat?))
  | "linear" =>
    let parts ← (← arr (← field j "parts")).toList.mapM fun e => do
      pure (← int (← field e "c"), ← term (← field e "term"), ← (← field e "scale").getNat?)
    pure (.linear parts (← (← field j "places").getNat?) (← int (← field j "units")))
  | t => throw s!"unknown operand {t}"

mutual
  partial def ruleN (j : Json) : Dec RuleN := do
    match ← str (← field j "t") with
    | "cmp" => pure (.cmp (← op (← str (← field j "op"))) (← term (← field j "l")) (← term (← field j "r"))
      (← bool (← field j "ints")))
    | "dec" => pure (.dec (← op (← str (← field j "op"))) (← units (← field j "l")) (← units (← field j "r")))
    | "rank" => pure (.rank (← op (← str (← field j "op"))) (← term (← field j "l")) (← term (← field j "r")))
    | "order" => pure (.order (← op (← str (← field j "op"))) (← term (← field j "l")) (← term (← field j "r")))
    | "hasKey" => pure (.hasKey (← term (← field j "subject")) (← term (← field j "other")))
    | "includes" => pure (.includes (← term (← field j "subject")) (← term (← field j "other")))
    | "not" => pure (.not (← ruleN (← field j "r")))
    | "and" => pure (.and (← rulesN (← field j "rs")))
    | "or" => pure (.or (← rulesN (← field j "rs")))
    | "all" => pure (.all (← term (← field j "of")) (← str (← field j "name")) (← ruleN (← field j "each")))
    | "any" => pure (.any (← term (← field j "of")) (← str (← field j "name")) (← ruleN (← field j "each")))
    | t => throw s!"unknown rule {t}"

  partial def rulesN (j : Json) : Dec RuleNs := do
    let items ← (← arr j).toList.mapM ruleN
    pure (items.foldr RuleNs.cons RuleNs.nil)
end

mutual
  partial def exprN (j : Json) : Dec ExprN := do
    match ← str (← field j "t") with
    | "term" => pure (.term (← term (← field j "term")))
    | "choose" => pure (.choose (← ruleN (← field j "c")) (← exprN (← field j "yes")) (← exprN (← field j "no")))
    | "bind" => pure (.bind (← str (← field j "name")) (← term (← field j "value")) (← exprN (← field j "body")))
    | "map" => pure (.map (← term (← field j "of")) (← str (← field j "name")) (← exprN (← field j "body")))
    | "fold" => pure (.fold (← term (← field j "of")) (← exprN (← field j "init")) (← str (← field j "acc")) (← str (← field j "name")) (← exprN (← field j "body")))
    | "arith" => pure (.arith (← arith (← str (← field j "op"))) (← exprN (← field j "l")) (← exprN (← field j "r")))
    | "rec" => pure (.record (← bool (← field j "effect")) (← exprFields (← field j "fields")))
    | "list" => pure (.list (← exprItems (← field j "items")))
    | t => throw s!"unknown expression {t}"

  partial def exprFields (j : Json) : Dec ExprFields := do
    let items ← (← arr j).toList.mapM fun e => do
      let pair ← arr e
      let some k := pair[0]? | throw "a field has no name"
      let some v := pair[1]? | throw "a field has no value"
      pure (← str k, ← exprN v)
    pure (items.foldr (fun (k, v) t => ExprFields.cons k v t) ExprFields.nil)

  partial def exprItems (j : Json) : Dec ExprNs := do
    let items ← (← arr j).toList.mapM exprN
    pure (items.foldr ExprNs.cons ExprNs.nil)
end

def rules (j : Json) : Dec (List RuleN) := do (← arr j).toList.mapM ruleN

/-- A transition: a rule, or `{ t: "paired", path, key, rule }` for one paired by the key of the elements of an array. -/
def transN (j : Json) : Dec TransN := do
  match j.getObjVal? "t" with
  | .ok (.str "paired") =>
    let path ← (← arr (← field j "path")).toList.mapM str
    pure (.arr path (← str (← field j "key")) (← ruleN (← field j "rule")))
  | _ => pure (.plain (← ruleN j))

def trans (j : Json) : Dec (List TransN) := do (← arr j).toList.mapM transN

def vals (j : Json) : Dec (List Val) := do (← arr j).toList.mapM val

def machineN (j : Json) : Dec MachineN := do
  let disc ← match (← field j "disc") with
    | .null => pure none
    | d => pure (some (← str d))
  let requires ← (← arr (← field j "requires")).toList.mapM fun e => do
    let pair ← arr e
    let some k := pair[0]? | throw "a precondition has no case"
    let some r := pair[1]? | throw "a precondition has no rule"
    pure (← str k, ← ruleN r)
  let terminal ← match (← field j "terminal") with
    | .null => pure none
    | r => pure (some (← ruleN r))
  pure { name := ← str (← field j "name"), maxCommands := (← (← field j "maxCommands").getNat?), effectful := ← bool (← field j "effectful"),
         crashes := ← bool (← field j "crashes"), disc := disc, step := ← exprN (← field j "step"),
         invariantRules := ← rules (← field j "invariants"), transitions := ← trans (← field j "transitions"), requires := requires,
         goals := ← rules (← field j "goals"), terminal := terminal,
         states := ← vals (← field j "states"), commands := ← vals (← field j "commands"), initial := ← vals (← field j "initial") }


/-- A schema of a command: `{ t: "int" | "int64" | "decimal" | "boolean" | "string" | "enum" | "literal" | "object" | "variants", invs, … }`. -/
partial def schemaN (j : Json) : Dec SchemaN := do
  let invs ← rules (← field j "invs")
  let nested (f : Json) : Dec (List (String × SchemaN)) := do
    (← arr f).toList.mapM fun e => do
      let pair ← arr e
      let some k := pair[0]? | throw "a field has no name"
      let some v := pair[1]? | throw "a field has no schema"
      pure (← str k, ← schemaN v)
  match ← str (← field j "t") with
  | "int" => pure (.leaf .integer invs)
  | "int64" => pure (.leaf .int64 invs)
  | "decimal" => pure (.leaf .decimal invs)
  | "boolean" => pure (.leaf .boolean invs)
  | "string" => pure (.leaf .string invs)
  | "enum" => pure (.leaf (.enum (← strings (← field j "values"))) invs)
  | "literal" => pure (.leaf (.literal (← val (← field j "v"))) invs)
  | "object" => pure (.object (← nested (← field j "fields")) invs)
  | "optional" => pure (.optional (← schemaN (← field j "inner")))
  | "array" =>
    let upper ← match (← field j "upper") with
      | .null => pure none
      | n => pure (some (← n.getNat?))
    pure (.array (← schemaN (← field j "element")) (← (← field j "lower").getNat?) upper invs)
  | "variants" =>
    let cases ← (← arr (← field j "cases")).toList.mapM fun e => do
      let pair ← arr e
      let some k := pair[0]? | throw "a case has no name"
      let some v := pair[1]? | throw "a case has no fields"
      pure (← str k, ← nested v)
    pure (.variants (← str (← field j "disc")) cases invs)
  | t => throw s!"unknown schema {t}"

def interleaveN (j : Json) : Dec InterleaveN := do
  let external ← (← arr (← field j "external")).toList.mapM fun e => do
    pure (← val (← field e "before"), ← val (← field e "after"))
  pure { name := ← str (← field j "name"), maxCommands := (← (← field j "maxCommands").getNat?), step := ← exprN (← field j "step"),
         invariantRules := ← rules (← field j "invariants"), transitions := ← trans (← field j "transitions"), schema := ← schemaN (← field j "schema"),
         states := ← vals (← field j "states"), initial := ← vals (← field j "initial"), commands := ← vals (← field j "commands"),
         faults := ← bool (← field j "faults"), external := external,
         keys := ← (← arr (← field j "keys")).toList.mapM str }

def inductionN (j : Json) : Dec InductionN := do
  let disc ← match (← field j "disc") with
    | .null => pure none
    | d => pure (some (← str d))
  let requires ← (← arr (← field j "requires")).toList.mapM fun e => do
    let pair ← arr e
    let some k := pair[0]? | throw "a precondition has no case"
    let some r := pair[1]? | throw "a precondition has no rule"
    pure (← str k, ← ruleN r)
  pure { effectful := ← bool (← field j "effectful"), crashes := ← bool (← field j "crashes"), disc := disc, step := ← exprN (← field j "step"),
         stateSchema := ← schemaN (← field j "state"), commandSchema := ← schemaN (← field j "command"),
         invariantRules := ← rules (← field j "invariants"), transitions := ← rules (← field j "transitions"), requires := requires,
         initial := ← vals (← field j "initial") }

end ChiselTla.Json

def pairVersion : Nat := 6

inductive Outcome where
  | agree
  | outside
  | differ (written : String)
  /-- The text agrees, but the tree has no one reading (`TX.wf`) or reading its text does not give the tree back. -/
  | unread (written : String)
  | ambiguous (written : String)
  /-- The text agrees, but the lines of `Outcomes(s, c)` are not read as the tree `outcomesTree` (`OutcomesTree.lean`) whose meaning is proved. -/
  | outcomes (written : String)

/-- Whether the trees fill the lines of the shape: as many holes as trees, in each line. -/
def fits (sh : Shape) (fills : Fills) : Bool :=
  sh.lines.length == fills.length && (sh.lines.zip fills).all fun (p, f) => f.length == Pattern.holes p

/-- The lines of the definition `Outcomes(s, c) ==` of a module: it and the indented lines after it. -/
def outcomesBlock (text : String) : List (List Char) :=
  let lines := text.splitOn "\n"
  match lines.dropWhile (fun l => !l.startsWith "Outcomes(s, c) ==") with
  | [] => []
  | first :: rest => (first :: rest.takeWhile (fun l => l.startsWith " ")).map String.toList

/-- Whether the `Outcomes` of a module the translator wrote is read as the tree `outcomesTree crashes`: written iff the machine has effects. -/
def outcomesRead (effectful crashes : Bool) (text : String) : Bool :=
  if effectful then parseODef 4 (outcomesBlock text) == some (outcomesTree crashes) else (outcomesBlock text).isEmpty

/-- Compare each parsed goal invariant (including its negation) and terminal predicate
with the positive answers of TypeScript on the full state domain of this fixture. -/
def checkPredicates (j : Json) (sh : Shape) (read : Fills) (states : List Val) : Except String Unit := do
  let answers ← Json.arr (← Json.field j "answers")
  let count := sh.nGoals + (if sh.terminal then 1 else 0)
  if answers.size != count then throw "wrong number of predicate tables"
  if count == 0 then return
  if states.isEmpty then throw "no states for checking the predicates"
  -- The last lines are the goals, optional Terminal/Stuck/Quiet, then ====.
  let first := read.length - (sh.nGoals + sh.terminalLines.length + 1)
  let rank := sh.rank.toList.map fun table => (VName.root "Rank", TVal.seq (table.map TVal.str))
  for (row, i) in answers.toList.zipIdx do
    let some [tree] := read[first + i]? | throw s!"missing predicate {i}"
    let expected ← Json.arr row
    let name := if i < sh.nGoals then s!"Goal{i}" else "Terminal"
    if expected.size != states.length then throw s!"{name} has an incomplete state table"
    for (state, k) in states.zipIdx do
      let yes ← Json.bool expected[k]!
      let want := if i < sh.nGoals then !yes else yes
      let actual := tbool (tree.eval ((.root "state", state.enc) :: rank))
      if actual != some want then
        throw s!"{name} at state {k} evaluated to {repr actual}, expected {want}"

/-- The text of the module the translator wrote, against the text written from the shape and the trees it is compiled to. -/
def checkModule (j : Json) (text : String) : Except String Outcome := do
  let machine ← Json.machineN (← Json.field j "ast")
  match compModule machine with
  | none => pure .outside
  | some (sh, fills) =>
    let written := String.ofList (renderModule sh fills)
    if written != text then pure (.differ written)
    else if !(fits sh fills) || !(fills.all fun f => f.all TX.wf) then pure (.ambiguous written)
    else if !(outcomesRead machine.effectful machine.crashes text) then pure (.outcomes written)
    else match readModule (8 * written.length + 8) sh text.toList with
      | some read =>
        if read != fills then return .unread written
        checkPredicates j sh read machine.states
        pure .agree
      | none => pure (.unread written)


/-- The text of the interleavings module the translator wrote, against the text written from the shape and the trees it is compiled to. -/
def checkInterleave (j : Json) (text : String) : Except String Outcome := do
  let machine ← Json.interleaveN (← Json.field j "ast")
  match compInterleave machine with
  | none => throw "expected interleaving fixture to be in the supported fragment"
  | some (sh, fills) =>
    let written := String.ofList (renderInterleave sh fills)
    if written != text then pure (.differ written)
    else if !(sh.lines.length == fills.length && (sh.lines.zip fills).all fun (p, f) => f.length == Pattern.holes p) || !(fills.all fun f => f.all TX.wf) then pure (.ambiguous written)
    else if readInterleave (8 * written.length + 8) sh written.toList == some fills then pure .agree
    else pure (.unread written)

/-- The text of the induction module the translator wrote, against the text written from the shape and the trees it is compiled to. -/
def checkInduction (j : Json) (text : String) : Except String Outcome := do
  let machine ← Json.inductionN (← Json.field j "ast")
  match compInduction machine with
  | none => pure .outside
  | some (sh, fills) =>
    let written := String.ofList (renderInduction sh fills)
    if written != text then pure (.differ written)
    else if !(sh.lines.length == fills.length && (sh.lines.zip fills).all fun (p, f) => f.length == Pattern.holes p) || !(fills.all fun f => f.all TX.wf) then pure (.ambiguous written)
    else if !(outcomesRead machine.effectful machine.crashes text) then pure (.outcomes written)
    else if readInduction (8 * written.length + 8) sh written.toList == some fills then pure .agree
    else pure (.unread written)

/-- The line `Compiler.paired` wrote for a record, against the line written from the collection, the entries and the rule. -/
def checkPairedRecord (j : Json) (nm : Names) (start : Nat) (text : String) : Except String Outcome := do
  let ast ← Json.field j "ast"
  let path ← (← Json.arr (← Json.field ast "path")).toList.mapM Json.str
  let rule ← Json.ruleN (← Json.field ast "rule")
  match compPairedRecord nm path rule start with
  | none => pure .outside
  | some (fills, _) =>
    let written := String.ofList (recPairedPattern.fill fills)
    if written != text then pure (.differ written)
    else if fills.length != Pattern.holes recPairedPattern || !(fills.all TX.wf) then pure (.ambiguous written)
    else match recPairedPattern.read (8 * written.length + 8) written.toList with
      | some (read, []) => if read == fills then pure .agree else pure (.unread written)
      | _ => pure (.unread written)

/-- The text the translator wrote for one pair, against the text written from the tree. -/
def checkPair (j : Json) : Except String Outcome := do
  let nm : Names := ⟨← Json.str (← Json.field (← Json.field j "names") "state"), ← Json.str (← Json.field (← Json.field j "names") "command")⟩
  let text ← Json.str (← Json.field j "text")
  let start ← match (← Json.field j "next") with
    | .null => pure 0
    | n => n.getNat?
  let compiled ← match ← Json.str (← Json.field j "kind") with
    | "rule" => pure ((compRule nm [] (← Json.ruleN (← Json.field j "ast")) start).map (·.1))
    | "expr" => pure ((compExpr nm [] false (← Json.exprN (← Json.field j "ast")) start).map (·.1))
    | "module" => return ← checkModule j text
    | "interleave" => return ← checkInterleave j text
    | "induction" => return ← checkInduction j text
    | "pairedRecord" => return ← checkPairedRecord j nm start text
    | k => throw s!"unknown kind {k}"
  match compiled with
  | none => pure .outside
  | some t =>
    let written := String.ofList t.render
    if written != text then pure (.differ written)
    else if !t.wf then pure (.ambiguous written)
    else if TX.parse t.render == some t then pure .agree
    else pure (.unread written)

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | do IO.eprintln "usage: validate pairs.json [minimum [minimum modules [minimum interleavings [minimum inductions]]]]"; pure 2
  let parsed : Option (Nat × Nat × Nat × Nat) := match rest with
    | [] => some (0, 0, 0, 0)
    | [m] => m.toNat?.map (·, 0, 0, 0)
    | [m, n] => m.toNat?.bind fun a => n.toNat?.map fun b => (a, b, 0, 0)
    | [m, n, o] => m.toNat?.bind fun a => n.toNat?.bind fun b => o.toNat?.map fun c => (a, b, c, 0)
    | [m, n, o, q] => m.toNat?.bind fun a => n.toNat?.bind fun b => o.toNat?.bind fun c => q.toNat?.map fun d => (a, b, c, d)
    | _ => none
  let some (minimum, minimumModules, minimumInterleavings, minimumInductions) := parsed
    | do IO.eprintln "usage: validate pairs.json [minimum [minimum modules [minimum interleavings [minimum inductions]]]], where each minimum is a natural number"; pure 2
  let text ← IO.FS.readFile path
  let json ← match Json.parse text with
    | .ok j => pure j
    | .error e => do IO.eprintln s!"cannot read {path}: {e}"; return 2
  match json.getObjValAs? Nat "version" with
  | .ok v =>
    if v != pairVersion then
      IO.eprintln s!"{path} is version {v} of the pair format; this program reads version {pairVersion}"
      return 2
  | .error e =>
    IO.eprintln s!"{path} has no version that is a natural number ({e}): write it with conformance/generate.ts, which writes version {pairVersion}"
    return 2
  let pairs ← match json.getObjVal? "pairs" >>= Json.getArr? with
    | .ok a => pure a
    | .error e => do IO.eprintln s!"{path} holds no array of pairs: {e}"; return 2
  let mut agree := 0
  let mut modules := 0
  let mut interleavings := 0
  let mut modes : List (Bool × Bool) := []
  let mut inductions := 0
  let mut pairedRecords := 0
  let mut outside := 0
  let mut differ := 0
  let mut unread := 0
  let mut undecodable := 0
  -- how many of the pairs written alike hold each form of the fragment that is not the plain comparison, so that a generator that stops writing one cannot pass
  let forms := ["dec", "rank", "order", "hasKey", "includes"]
  let mut formCounts : List Nat := forms.map fun _ => 0
  let mut rankModules := 0
  let mut goalModules := 0
  -- modules whose `Outcomes` lines were read as `outcomesTree`, without and with `crashes`
  let mut outcomesPlain := 0
  let mut outcomesCrashing := 0
  for (p, i) in pairs.toList.zipIdx do
    match checkPair p with
    | .ok .agree =>
      agree := agree + 1
      let ast := (p.getObjValD "ast").compress
      formCounts := (forms.zip formCounts).map fun (f, n) => if (ast.splitOn s!"\"t\":\"{f}\"").length > 1 then n + 1 else n
      let moduleText := (p.getObjValD "text").getStr?.toOption.getD ""
      if p.getObjValD "kind" == Lean.Json.str "module" && (moduleText.splitOn "\nRank == ").length > 1 then rankModules := rankModules + 1
      if (p.getObjValD "kind" == Lean.Json.str "module" || p.getObjValD "kind" == Lean.Json.str "induction") && (outcomesBlock moduleText).length > 0 then
        if (ast.splitOn "\"crashes\":true").length > 1 then outcomesCrashing := outcomesCrashing + 1 else outcomesPlain := outcomesPlain + 1
      if p.getObjValD "kind" == Lean.Json.str "module" then
        modules := modules + 1
        if (moduleText.splitOn "\nGoal0 == ~(").length > 1 && (moduleText.splitOn "\nTerminal == ").length > 1 then
          goalModules := goalModules + 1
      if p.getObjValD "kind" == Lean.Json.str "interleave" then
        interleavings := interleavings + 1
        let spec := p.getObjValD "ast"
        let mode := (spec.getObjValD "faults" == .bool true, spec.getObjValD "external" != .arr #[])
        unless modes.contains mode do modes := mode :: modes
      if p.getObjValD "kind" == Lean.Json.str "induction" then inductions := inductions + 1
      if p.getObjValD "kind" == Lean.Json.str "pairedRecord" then pairedRecords := pairedRecords + 1
    | .ok .outside =>
      outside := outside + 1
      -- a pair whose tree holds one of the forms that are not the plain comparison and still has no text here shows what the fragment does not reach
      let ast := (p.getObjValD "ast").compress
      if outside ≤ 4000 && (["dec", "rank", "order", "hasKey", "includes"].any fun f => (ast.splitOn s!"\"t\":\"{f}\"").length > 1) && p.getObjValD "kind" != Lean.Json.str "module" && p.getObjValD "kind" != Lean.Json.str "interleave" && p.getObjValD "kind" != Lean.Json.str "induction" then
        IO.println s!"pair {i}: outside the fragment: {(p.getObjValD "text").compress}"
      if p.getObjValD "kind" == Lean.Json.str "module" || p.getObjValD "kind" == Lean.Json.str "interleave" || p.getObjValD "kind" == Lean.Json.str "induction" then IO.println s!"pair {i}: module {(p.getObjValD "label").compress} is outside the fragment"
    | .ok (.differ written) =>
      differ := differ + 1
      if differ ≤ 10 then
        if p.getObjValD "kind" == Lean.Json.str "module" || p.getObjValD "kind" == Lean.Json.str "interleave" || p.getObjValD "kind" == Lean.Json.str "induction" then
          let theirs := ((p.getObjValD "text").getStr?.toOption.getD "").splitOn "\n"
          let ours := written.splitOn "\n"
          let first := (theirs.zip ours).find? fun (a, b) => a != b
          IO.println s!"pair {i}: module {(p.getObjValD "label").compress}: the translator wrote {(first.map (·.1)).getD "(a different number of lines)"}, the tree writes {(first.map (·.2)).getD ""}"
        else
        IO.println s!"pair {i}: the translator wrote {(p.getObjValD "text").compress}, the tree writes {written.quote}: {(p.getObjValD "ast").compress}"
    | .ok (.ambiguous written) =>
      unread := unread + 1
      if unread ≤ 10 then IO.println s!"pair {i}: the tree written as {written.quote} has no one reading (TX.wf is false)"
    | .ok (.outcomes written) =>
      unread := unread + 1
      if unread ≤ 10 then IO.println s!"pair {i}: the lines of Outcomes(s, c) in {written.quote} are not read as the tree outcomesTree"
    | .ok (.unread written) =>
      unread := unread + 1
      if unread ≤ 10 then IO.println s!"pair {i}: reading {written.quote} does not give back the tree it was written from"
    | .error e =>
      undecodable := undecodable + 1
      if undecodable ≤ 10 then IO.println s!"pair {i}: cannot read it: {e}"
  IO.println s!"{pairs.size} pairs: {agree} written alike and read back ({modules} of them whole modules, {interleavings} whole interleavings modules, {inductions} whole induction modules, {pairedRecords} lines paired over a record), {differ} differ, {unread} not read back, {outside} outside the fragment, {undecodable} unreadable"
  IO.println s!"forms written alike and read back: {", ".intercalate ((forms.zip formCounts).map fun (f, n) => s!"{f} {n}")}; {rankModules} modules with a Rank table"
  IO.println s!"Outcomes lines read as the tree outcomesTree: {outcomesPlain} modules without crashes, {outcomesCrashing} with crashes"
  if differ > 0 || unread > 0 || undecodable > 0 then return 1
  if goalModules == 0 then
    IO.eprintln "no checked module exercises both a negated goal and the terminal predicate"
    return 1
  if outcomesPlain == 0 || outcomesCrashing == 0 then
    IO.eprintln "no checked module with effects had its Outcomes lines read as the tree, without crashes and with them"
    return 1
  if formCounts.any (· == 0) || rankModules == 0 then
    IO.eprintln "a form of the fragment (decimal units, text order, boolean order, hasKey, includes, a Rank table) was written by no checked pair"
    return 1
  if agree < minimum then
    IO.eprintln s!"only {agree} pairs checked, fewer than the {minimum} required"
    return 1
  if modules < minimumModules then
    IO.eprintln s!"only {modules} modules checked, fewer than the {minimumModules} required"
    return 1
  if interleavings < minimumInterleavings then
    IO.eprintln s!"only {interleavings} interleavings modules checked, fewer than the {minimumInterleavings} required"
    return 1
  if minimumInterleavings > 0 && modes.length < 4 then
    IO.eprintln s!"only {modes.length} of 4 interleaving modes checked (faults and external writes independently enabled or disabled)"
    return 1
  if inductions < minimumInductions then
    IO.eprintln s!"only {inductions} induction modules checked, fewer than the {minimumInductions} required"
    return 1
  if pairedRecords < 3 then
    IO.eprintln s!"only {pairedRecords} lines paired over a record checked, fewer than the 3 required"
    return 1
  return 0
