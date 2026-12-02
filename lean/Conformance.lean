import ChiselTla.Json

/-!
# Does the model compute what chisel computes?

The proofs of this development are about the semantics written in `ChiselTla/Core.lean`. This program checks that those semantics
are the ones `src/rule.ts` has: it reads vectors made by `conformance/generate.ts`, each a rule, a state, a command and the answer
the real `holds` gave, and evaluates the rule with `Rule.ts`.

    lake exe conformance vectors.json
-/
open Lean (Json)
open ChiselTla

def checkVector (j : Json) : Except String (Bool × Bool) := do
  let r ← Json.rule (← Json.field j "rule")
  let st ← Json.fields (← Json.val (← Json.field j "state"))
  let cmd ← Json.fields (← Json.val (← Json.field j "command"))
  let expected ← Json.bool (← Json.field j "expected")
  let env : Env := { state := st, command := cmd }
  pure (r.ts env, expected)

def main (args : List String) : IO UInt32 := do
  let [path] := args | do IO.eprintln "usage: conformance vectors.json"; pure 2
  let text ← IO.FS.readFile path
  let json ← match Json.parse text with
    | .ok j => pure j
    | .error e => do IO.eprintln s!"cannot read {path}: {e}"; pure Json.null
  let vectors ← match json.getArr? with
    | .ok a => pure a
    | .error e => do IO.eprintln s!"{path} is not an array: {e}"; pure #[]
  let mut bad := 0
  let mut undecodable := 0
  for (v, i) in vectors.toList.zipIdx do
    match checkVector v with
    | .ok (got, expected) =>
      if got != expected then
        bad := bad + 1
        if bad ≤ 10 then
          IO.println s!"vector {i}: the model says {got}, chisel says {expected}: {v.compress}"
    | .error e =>
      undecodable := undecodable + 1
      if undecodable ≤ 5 then IO.println s!"vector {i} cannot be read: {e}"
  IO.println s!"{vectors.size} vectors, {bad} differ, {undecodable} cannot be read"
  pure (if bad == 0 && undecodable == 0 && vectors.size > 0 then 0 else 1)
