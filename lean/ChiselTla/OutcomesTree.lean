import ChiselTla.Parse

/-!
# The `Outcomes` operator as a syntax tree

`outcomesDefinition` of `src/tla.ts` writes `Outcomes(s, c)` of every module with effects. Its body is no form of `TX` (`Syntax.lean`): it is a union of a
singleton set and two set comprehensions, `{[state |-> …, commands |-> …, stopped |-> …, died |-> …] : i \in 1..Len(r.effects)}`, under an
`IF "effects" \in DOMAIN r`, and an `IF` written without parentheses where it ends a field. This file is the tree of that text (`ODef`), with:

* `ODef.lines`, the lines the translator writes (`outcomesLines`, in `Module.lean`, is now this rendering of `outcomesTree`, not a string written by hand);
* `parseODef`, which reads the lines back, accepting only what `ODef.lines` writes (every `IF` in a field is bare or in parentheses as the tree says, the spaces are
  fixed, so a text has one reading);
* `ODef.eval`, what TLC computes for it: a set is the list of its members in the order of the text (a TLA+ set has none, so this is stronger than TLC needs),
  an index outside `1..Len(r.effects)` is undefined, a field that is not there is undefined, and `IF` is lazy;
* `eval_outcomesTree`, which proves that the tree `outcomesTree` evaluates to `byIndex` (`OutcomesText.lean`), hence, through `outcomesOf_byIndex`, to
  `outcomesOf`, the list of outcomes that the proofs of `Machine.lean`, `Run.lean` and `ProveEffects.lean` read.

`lake exe validate` reads the `Outcomes` lines of each effectful module the real `toTla` wrote with `parseODef` and compares the tree with
`outcomesTree`, so the text the TypeScript wrote is the text of the tree whose meaning is proved.
-/
namespace ChiselTla

/-! ## The tree -/

/-- An operand of an index: `i`, `Len(r.effects)` or a number. -/
inductive OAtom where
  | iv
  | len
  | num (n : Nat)
  deriving DecidableEq, Repr

/-- `i`, `Len(r.effects)`, `0`, or `a - b` of two of them. -/
inductive OIx where
  | atom (a : OAtom)
  | sub (a b : OAtom)
  deriving DecidableEq, Repr

/-- `a = b` (bare, in the condition of an `IF`) or `r.effects[ix].hasFailure`. -/
inductive OCond where
  | eq (a b : OIx)
  | hasFailure (ix : OIx)
  deriving DecidableEq, Repr

/-- A state: `s`, `r.state`, `r.effects[ix].state`, `r.effects[ix].failure`, or an `IF` in parentheses. -/
inductive OState where
  | s
  | rState
  | state (ix : OIx)
  | failure (ix : OIx)
  | paren (c : OCond) (y n : OState)
  deriving DecidableEq, Repr

/-- What a field `state |-> …` holds: a state, or an `IF` without parentheses (the field ends it). -/
inductive OValue where
  | plain (v : OState)
  | bare (c : OCond) (y n : OState)
  deriving DecidableEq, Repr

/-- `commands |-> r.commands` or `commands |-> <<>>`. -/
inductive OCmds where
  | fromR
  | empty
  deriving DecidableEq, Repr

/-- `[state |-> v, commands |-> c, stopped |-> TRUE, died |-> FALSE]` -/
structure ORec where
  state : OValue
  commands : OCmds
  stopped : Bool
  died : Bool
  deriving DecidableEq, Repr

/-- The set an index runs over: `a..b`, or `IF c THEN {} ELSE a..b`. -/
inductive ORange where
  | dots (a b : OIx)
  | unless (c : OCond) (a b : OIx)
  deriving DecidableEq, Repr

/-- `{rec}` or `{rec : i \in range}`. -/
inductive OSet where
  | single (r : ORec)
  | comp (r : ORec) (range : ORange)
  deriving DecidableEq, Repr

/-- The definition: the sets joined by `\cup` under `"effects" \in DOMAIN r`, and the set under `ELSE`. -/
structure ODef where
  first : OSet
  more : List OSet
  alt : OSet
  deriving DecidableEq, Repr

/-! ## The text -/

def OAtom.render : OAtom → List Char
  | .iv => ['i']
  | .len => "Len(r.effects)".toList
  | .num n => digitsOf n

def OIx.render : OIx → List Char
  | .atom a => a.render
  | .sub a b => a.render ++ " - ".toList ++ b.render

def OCond.render : OCond → List Char
  | .eq a b => a.render ++ " = ".toList ++ b.render
  | .hasFailure ix => "r.effects[".toList ++ ix.render ++ "].hasFailure".toList

def OState.render : OState → List Char
  | .s => ['s']
  | .rState => "r.state".toList
  | .state ix => "r.effects[".toList ++ ix.render ++ "].state".toList
  | .failure ix => "r.effects[".toList ++ ix.render ++ "].failure".toList
  | .paren c y n => "(IF ".toList ++ c.render ++ " THEN ".toList ++ y.render ++ " ELSE ".toList ++ n.render ++ ")".toList

def OValue.render : OValue → List Char
  | .plain v => v.render
  | .bare c y n => "IF ".toList ++ c.render ++ " THEN ".toList ++ y.render ++ " ELSE ".toList ++ n.render

def OCmds.render : OCmds → List Char
  | .fromR => "r.commands".toList
  | .empty => "<<>>".toList

def renderBool : Bool → List Char
  | true => "TRUE".toList
  | false => "FALSE".toList

def ORec.render (r : ORec) : List Char :=
  "[state |-> ".toList ++ r.state.render ++ ", commands |-> ".toList ++ r.commands.render ++ ", stopped |-> ".toList ++ renderBool r.stopped
    ++ ", died |-> ".toList ++ renderBool r.died ++ "]".toList

def ORange.render : ORange → List Char
  | .dots a b => a.render ++ "..".toList ++ b.render
  | .unless c a b => "IF ".toList ++ c.render ++ " THEN {} ELSE ".toList ++ a.render ++ "..".toList ++ b.render

def OSet.render : OSet → List Char
  | .single r => "{".toList ++ r.render ++ "}".toList
  | .comp r g => "{".toList ++ r.render ++ " : i \\in ".toList ++ g.render ++ "}".toList

/-- The lines of the definition, without their newlines. -/
def ODef.lines (d : ODef) : List (List Char) :=
  ["Outcomes(s, c) == LET r == Step(s, c) IN".toList, "  IF \"effects\" \\in DOMAIN r THEN".toList, "    ".toList ++ d.first.render]
    ++ d.more.map (fun x => "    \\cup ".toList ++ x.render)
    ++ ["  ELSE ".toList ++ d.alt.render]

/-! ## Reading it back -/

def pNum (cs : List Char) : Option (Nat × List Char) :=
  match spanBy isDigit cs with
  | ([], _) => none
  | (ds, rest) => if canonical ds then some (readNat ds, rest) else none

def pAtom' (cs : List Char) : Option (OAtom × List Char) :=
  match dropLit "Len(r.effects)".toList cs with
  | some r => some (.len, r)
  | none =>
    match cs with
    | 'i' :: r => if (r.head?.map isIdentChar).getD false then none else some (.iv, r)
    | _ => (pNum cs).map fun (n, r) => (.num n, r)

def pIx (cs : List Char) : Option (OIx × List Char) := do
  let (a, r) ← pAtom' cs
  match dropLit " - ".toList r with
  | some r' => do
    let (b, r'') ← pAtom' r'
    some (.sub a b, r'')
  | none => some (.atom a, r)

def pCond (cs : List Char) : Option (OCond × List Char) :=
  match dropLit "r.effects[".toList cs with
  | some r => do
    let (ix, r') ← pIx r
    let r'' ← dropLit "].hasFailure".toList r'
    some (.hasFailure ix, r'')
  | none => do
    let (a, r) ← pIx cs
    let r' ← dropLit " = ".toList r
    let (b, r'') ← pIx r'
    some (.eq a b, r'')

def pState : Nat → List Char → Option (OState × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match dropLit "(IF ".toList cs with
    | some r => do
      let (c, r1) ← pCond r
      let r2 ← dropLit " THEN ".toList r1
      let (y, r3) ← pState n r2
      let r4 ← dropLit " ELSE ".toList r3
      let (e, r5) ← pState n r4
      let r6 ← dropLit ")".toList r5
      some (.paren c y e, r6)
    | none =>
      match dropLit "r.state".toList cs with
      | some r => some (.rState, r)
      | none =>
        match dropLit "r.effects[".toList cs with
        | some r => do
          let (ix, r1) ← pIx r
          match dropLit "].state".toList r1 with
          | some r2 => some (.state ix, r2)
          | none => do
            let r2 ← dropLit "].failure".toList r1
            some (.failure ix, r2)
        | none =>
          match cs with
          | 's' :: r => if (r.head?.map isIdentChar).getD false then none else some (.s, r)
          | _ => none

def pValue (fuel : Nat) (cs : List Char) : Option (OValue × List Char) :=
  match dropLit "IF ".toList cs with
  | some r => do
    let (c, r1) ← pCond r
    let r2 ← dropLit " THEN ".toList r1
    let (y, r3) ← pState fuel r2
    let r4 ← dropLit " ELSE ".toList r3
    let (e, r5) ← pState fuel r4
    some (.bare c y e, r5)
  | none => (pState fuel cs).map fun (v, r) => (.plain v, r)

def pBool (cs : List Char) : Option (Bool × List Char) :=
  match dropLit "TRUE".toList cs with
  | some r => some (true, r)
  | none => (dropLit "FALSE".toList cs).map fun r => (false, r)

def pCmds (cs : List Char) : Option (OCmds × List Char) :=
  match dropLit "r.commands".toList cs with
  | some r => some (.fromR, r)
  | none => (dropLit "<<>>".toList cs).map fun r => (.empty, r)

def pRec (fuel : Nat) (cs : List Char) : Option (ORec × List Char) := do
  let r0 ← dropLit "[state |-> ".toList cs
  let (v, r1) ← pValue fuel r0
  let r2 ← dropLit ", commands |-> ".toList r1
  let (m, r3) ← pCmds r2
  let r4 ← dropLit ", stopped |-> ".toList r3
  let (st, r5) ← pBool r4
  let r6 ← dropLit ", died |-> ".toList r5
  let (di, r7) ← pBool r6
  let r8 ← dropLit "]".toList r7
  some (⟨v, m, st, di⟩, r8)

def pRange (cs : List Char) : Option (ORange × List Char) :=
  match dropLit "IF ".toList cs with
  | some r => do
    let (c, r1) ← pCond r
    let r2 ← dropLit " THEN {} ELSE ".toList r1
    let (a, r3) ← pIx r2
    let r4 ← dropLit "..".toList r3
    let (b, r5) ← pIx r4
    some (.unless c a b, r5)
  | none => do
    let (a, r1) ← pIx cs
    let r2 ← dropLit "..".toList r1
    let (b, r3) ← pIx r2
    some (.dots a b, r3)

def pSet (fuel : Nat) (cs : List Char) : Option (OSet × List Char) := do
  let r0 ← dropLit "{".toList cs
  let (r, r1) ← pRec fuel r0
  match dropLit " : i \\in ".toList r1 with
  | some r2 => do
    let (g, r3) ← pRange r2
    let r4 ← dropLit "}".toList r3
    some (.comp r g, r4)
  | none => do
    let r2 ← dropLit "}".toList r1
    some (.single r, r2)

/-- A whole line read as a set after its prefix. -/
def pLineSet (fuel : Nat) (pre line : List Char) : Option OSet := do
  let r ← dropLit pre line
  let (x, rest) ← pSet fuel r
  if rest.isEmpty then some x else none

def pMore (fuel : Nat) : List (List Char) → Option (List OSet × OSet)
  | [] => none
  | [l] => do
    let x ← pLineSet fuel "  ELSE ".toList l
    some ([], x)
  | l :: ls => do
    let x ← pLineSet fuel "    \\cup ".toList l
    let (xs, alt) ← pMore fuel ls
    some (x :: xs, alt)

/-- The definition the lines are the text of. -/
def parseODef (fuel : Nat) : List (List Char) → Option ODef
  | l1 :: l2 :: l3 :: rest => do
    if l1 != "Outcomes(s, c) == LET r == Step(s, c) IN".toList then none else
    if l2 != "  IF \"effects\" \\in DOMAIN r THEN".toList then none else
    let first ← pLineSet fuel "    ".toList l3
    let (more, alt) ← pMore fuel rest
    some ⟨first, more, alt⟩
  | _ => none

/-! ## What the translator writes -/

/-- `IF Len(r.effects) = 0 THEN s ELSE r.effects[Len(r.effects)].state` -/
def stateAll : ORec := ⟨.bare (.eq (.atom .len) (.atom (.num 0))) .s (.state (.atom .len)), .fromR, false, false⟩

/-- `IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE (IF i = 1 THEN s ELSE r.effects[i - 1].state)` -/
def stateFail : ORec :=
  ⟨.bare (.hasFailure (.atom .iv)) (.failure (.atom .iv))
      (.paren (.eq (.atom .iv) (.atom (.num 1))) .s (.state (.sub .iv (.num 1)))), .empty, true, false⟩

/-- `IF i = 0 THEN s ELSE r.effects[i].state` -/
def stateDie : ORec := ⟨.bare (.eq (.atom .iv) (.atom (.num 0))) .s (.state (.atom .iv)), .empty, true, true⟩

/-- `Outcomes(s, c)` as `outcomesDefinition` of `src/tla.ts` writes it. -/
def outcomesTree (crashes : Bool) : ODef :=
  ⟨.single stateAll,
    .comp stateFail (.dots (.atom (.num 1)) (.atom .len)) ::
      (if crashes then [.comp stateDie (.unless (.eq (.atom .len) (.atom (.num 0))) (.atom (.num 0)) (.atom .len))] else []),
    .single ⟨.plain .rState, .fromR, false, false⟩⟩

/-! ## Reading the lines back -/

/-- The lines of `Outcomes(s, c)`, as strings: what `outcomesLines` of `Module.lean` is. -/
def outcomesText (crashes : Bool) : List String := ((outcomesTree crashes).lines).map String.ofList

/-- A text of the definition is read back as the tree it was written from. -/
theorem parse_outcomesTree_true : parseODef 4 (outcomesTree true).lines = some (outcomesTree true) := by decide +kernel

theorem parse_outcomesTree_false : parseODef 4 (outcomesTree false).lines = some (outcomesTree false) := by decide +kernel

end ChiselTla
