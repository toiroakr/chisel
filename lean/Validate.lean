import ChiselTla.Json
import ChiselTla.Compile
import ChiselTla.RoundTrip

/-!
# Is the text the translator writes the text of the tree it means?

`conformance/generate.ts` runs the real `Compiler` of `src/tla.ts` on rules and model expressions and writes, for each, the rule or expression
as JSON and the text the translator wrote. This program writes the same text from the same JSON (`compRule`, `compExpr`, `TX.render`) and
compares the two character by character. Where they agree, the text is the text of a tree whose meaning `TX.eval` gives.

    lake exe validate pairs.json [minimum]

A pair whose form the fragment of `Syntax.lean` does not hold (a value that is not an integer, a boolean, a string or `Null`; an order of
text, of booleans or of decimals; a relation) is counted as outside it, and not checked. With `minimum`, fewer checked pairs than that is a failure,
so that a generator that stopped writing pairs the fragment holds cannot pass for a run that found nothing to differ.
-/
open Lean (Json)
open ChiselTla

namespace ChiselTla.Json

mutual
  partial def ruleN (j : Json) : Dec RuleN := do
    match ← str (← field j "t") with
    | "cmp" => pure (.cmp (← op (← str (← field j "op"))) (← term (← field j "l")) (← term (← field j "r")))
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

partial def exprN (j : Json) : Dec ExprN := do
  match ← str (← field j "t") with
  | "term" => pure (.term (← term (← field j "term")))
  | "choose" => pure (.choose (← ruleN (← field j "c")) (← exprN (← field j "yes")) (← exprN (← field j "no")))
  | "bind" => pure (.bind (← str (← field j "name")) (← term (← field j "value")) (← exprN (← field j "body")))
  | "map" => pure (.map (← term (← field j "of")) (← str (← field j "name")) (← exprN (← field j "body")))
  | "arith" => pure (.arith (← arith (← str (← field j "op"))) (← exprN (← field j "l")) (← exprN (← field j "r")))
  | t => throw s!"unknown expression {t}"

end ChiselTla.Json

def pairVersion : Nat := 1

inductive Outcome where
  | agree
  | outside
  | differ (written : String)
  /-- The text agrees, but the tree has no one reading (`TX.wf`) or reading its text does not give the tree back. -/
  | unread (written : String)
  | ambiguous (written : String)

/-- The text the translator wrote for one pair, against the text written from the tree. -/
def checkPair (j : Json) : Except String Outcome := do
  let nm : Names := ⟨← Json.str (← Json.field (← Json.field j "names") "state"), ← Json.str (← Json.field (← Json.field j "names") "command")⟩
  let text ← Json.str (← Json.field j "text")
  let start ← match (← Json.field j "next") with
    | .null => pure 0
    | n => n.getNat?
  let compiled ← match ← Json.str (← Json.field j "kind") with
    | "rule" => pure ((compRule nm [] (← Json.ruleN (← Json.field j "ast")) start).map (·.1))
    | "expr" => pure ((compExpr nm [] (← Json.exprN (← Json.field j "ast")) start).map (·.1))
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
  let path :: rest := args | do IO.eprintln "usage: validate pairs.json [minimum]"; pure 2
  let some minimum := match rest with | [] => some 0 | [m] => m.toNat? | _ => none
    | do IO.eprintln "usage: validate pairs.json [minimum], where minimum is a natural number"; pure 2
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
  let mut outside := 0
  let mut differ := 0
  let mut unread := 0
  let mut undecodable := 0
  for (p, i) in pairs.toList.zipIdx do
    match checkPair p with
    | .ok .agree => agree := agree + 1
    | .ok .outside => outside := outside + 1
    | .ok (.differ written) =>
      differ := differ + 1
      if differ ≤ 10 then
        IO.println s!"pair {i}: the translator wrote {(p.getObjValD "text").compress}, the tree writes {written.quote}: {(p.getObjValD "ast").compress}"
    | .ok (.ambiguous written) =>
      unread := unread + 1
      if unread ≤ 10 then IO.println s!"pair {i}: the tree written as {written.quote} has no one reading (TX.wf is false)"
    | .ok (.unread written) =>
      unread := unread + 1
      if unread ≤ 10 then IO.println s!"pair {i}: reading {written.quote} does not give back the tree it was written from"
    | .error e =>
      undecodable := undecodable + 1
      if undecodable ≤ 10 then IO.println s!"pair {i}: cannot read it: {e}"
  IO.println s!"{pairs.size} pairs: {agree} written alike and read back, {differ} differ, {unread} not read back, {outside} outside the fragment, {undecodable} unreadable"
  if differ > 0 || unread > 0 || undecodable > 0 then return 1
  if agree < minimum then
    IO.eprintln s!"only {agree} pairs checked, fewer than the {minimum} required"
    return 1
  return 0
