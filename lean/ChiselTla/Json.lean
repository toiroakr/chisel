import Lean.Data.Json
import ChiselTla.Core

/-!
# Reading the test vectors

`conformance/generate.ts` evaluates rules with the real `holds` of `src/rule.ts` and writes each rule, the state and the command
it was evaluated against, and the answer, as JSON. The decoders below turn that JSON into the values of this development, so
that `Conformance.lean` can ask whether `Rule.ts` computes the same answer.
-/
namespace ChiselTla.Json

open Lean (Json)

abbrev Dec (α : Type) := Except String α

def field (j : Json) (k : String) : Dec Json := j.getObjVal? k

def str (j : Json) : Dec String := j.getStr?
def int (j : Json) : Dec Int := j.getInt?
def bool (j : Json) : Dec Bool := j.getBool?
def arr (j : Json) : Dec (Array Json) := j.getArr?
def strings (j : Json) : Dec (List String) := do (← arr j).toList.mapM str

mutual
  partial def val (j : Json) : Dec Val := do
    match j with
    | .null => pure .null
    | _ =>
      match ← str (← field j "t") with
      | "bool" => pure (.bool (← bool (← field j "v")))
      | "int" => pure (.int (← int (← field j "v")))
      | "tag" => pure (.tag (← str (← field j "v")))
      | "arr" => pure (.arr (← (← arr (← field j "v")).toList.mapM val))
      | "obj" => pure (.obj (← (← arr (← field j "v")).toList.mapM entry))
      | t => throw s!"unknown value tag {t}"

  partial def entry (j : Json) : Dec (String × Val) := do
    let a ← arr j
    if h : a.size = 2 then pure (← str a[0], ← val a[1]) else throw "an entry is a pair"
end

def pos (j : Json) : Dec Pos := do
  let root ← match ← str (← field j "root") with
    | "state" => pure Root.state
    | "command" => pure Root.command
    | "local" => pure (Root.local (← str (← field j "name")))
    | r => throw s!"unknown root {r}"
  let path ← (← arr (← field j "path")).toList.mapM str
  pure ⟨root, path⟩

def part (j : Json) : Dec Part := do
  pure ⟨← int (← field j "c"), ← pos (← field j "pos")⟩

def term (j : Json) : Dec Term := do
  match ← str (← field j "t") with
  | "lit" => pure (.lit (← val (← field j "v")))
  | "pos" => pure (.pos (← pos j))
  | "length" => pure (.length (← pos (← field j "pos")))
  | "linear" => pure (.linear (← (← arr (← field j "parts")).toList.mapM part) (← int (← field j "k")))
  | t => throw s!"unknown term {t}"

def op (s : String) : Dec Op :=
  match s with
  | "==" => pure .eq
  | "!=" => pure .ne
  | "<" => pure .lt
  | "<=" => pure .le
  | ">" => pure .gt
  | ">=" => pure .ge
  | o => throw s!"unknown operator {o}"

partial def rule (j : Json) : Dec Rule := do
  match ← str (← field j "t") with
  | "cmp" => pure (.cmp (← op (← str (← field j "op"))) (← term (← field j "l")) (← term (← field j "r")))
  | "not" => pure (.not (← rule (← field j "r")))
  | "and" => pure (.and (← rule (← field j "a")) (← rule (← field j "b")))
  | "or" => pure (.or (← rule (← field j "a")) (← rule (← field j "b")))
  | "all" => pure (.all (← term (← field j "of")) (← str (← field j "name")) (← rule (← field j "each")))
  | "any" => pure (.any (← term (← field j "of")) (← str (← field j "name")) (← rule (← field j "each")))
  | t => throw s!"unknown rule {t}"

def arith (s : String) : Dec Arith :=
  match s with
  | "add" => pure .add
  | "sub" => pure .sub
  | "mul" => pure .mul
  | o => throw s!"unknown arithmetic {o}"

/-- `{ t: "rec", fields: [[name, expr], …] }`: an object whose fields are expressions, the first field first (`Expr.recCons` outermost). `effect`, which the
text validator reads, is false here: an effect record has the fields `Compiler.value` adds to it, which the model has no form for. -/
partial def expr (j : Json) : Dec Expr := do
  match ← str (← field j "t") with
  | "term" => pure (.term (← term (← field j "term")))
  | "choose" => pure (.choose (← rule (← field j "c")) (← expr (← field j "yes")) (← expr (← field j "no")))
  | "bind" => pure (.bind (← str (← field j "name")) (← term (← field j "value")) (← expr (← field j "body")))
  | "map" => pure (.map (← term (← field j "of")) (← str (← field j "name")) (← expr (← field j "body")))
  | "fold" => pure (.fold (← term (← field j "of")) (← expr (← field j "init")) (← str (← field j "acc")) (← str (← field j "name")) (← expr (← field j "body")))
  | "arith" => pure (.arith (← arith (← str (← field j "op"))) (← expr (← field j "l")) (← expr (← field j "r")))
  | "rec" =>
    if (← bool (← field j "effect")) then throw "an effect record has no form in the model"
    let items ← (← arr (← field j "fields")).toList.mapM fun e => do
      let pair ← arr e
      unless pair.size = 2 do throw "a field is not a pair of a name and a value"
      pure (← str pair[0]!, ← expr pair[1]!)
    pure (items.foldr (fun (k, v) rest => Expr.recCons k v rest) Expr.emptyRec)
  | t => throw s!"unknown expression {t}"

/-- The fields of a value that is a record. -/
def fields (v : Val) : Dec (List (String × Val)) :=
  match v with
  | .obj fs => pure fs
  | _ => throw "a state and a command are records"

end ChiselTla.Json
