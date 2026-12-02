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

/-- The fields of a value that is a record. -/
def fields (v : Val) : Dec (List (String × Val)) :=
  match v with
  | .obj fs => pure fs
  | _ => throw "a state and a command are records"

end ChiselTla.Json
