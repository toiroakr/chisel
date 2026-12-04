import ChiselTla.Render

/-!
# What `Compiler` writes

`compRule` and `compExpr` write, as a tree of `TX`, what `Compiler.rule` and `Compiler.value` in `src/tla.ts` write for a rule and for a model
expression, in the fragment of `Syntax.lean`: the same forms, in the same order, with the same counter for the names of a quantifier, a `LET`
and a comprehension (`next` in `Compiler`, one counter for `element`, `index` and `local`). A form the fragment does not hold (an integer past TLC's 32 bits, a string
TLA+ cannot write) has no text here: `none`. A record with a field that is no identifier takes a name `fieldN` from the same counter, before the values of its fields.

A comparison is written the way the translator reads its operands: with a decimal in it, in units of the finest scale (`RuleN.dec`; the generator tells `compRule` which operands are decimals and at what scale,
as it tells `ints`), an order of text through `Rank` (`RuleN.rank`), of booleans as equality (`RuleN.order`), and the relations `hasKey` and `includes` as `\in DOMAIN` and a `\E` over the indices.

The rules are n-ary, as `Rule` of `src/rule.ts` is: `(a /\ b /\ c)` is one form, not two nested ones, so the text of the one and of the other differ.
-/
namespace ChiselTla

/-- An operand of a comparison with a decimal, counted in units of a scale (`unitsOf` of `src/tla.ts`): what the generator read of it, and the scale it is counted at. -/
inductive UnitsN where
  /-- a constant: its units at its own number of places -/
  | const (places : Nat) (units : Int)
  /-- a position or a length, counted at the scale of its schema (0 for an integer and for a length) -/
  | term (t : Term) (scale : Nat)
  /-- `(w1 * a + w2 * b + k)`: each part with its coefficient and scale, then the constant with its places -/
  | linear (parts : List (Int × Term × Nat)) (places : Nat) (units : Int)

mutual
  inductive RuleN where
    /-- a comparison with a decimal in it, written on integers in units of the finest scale (`decimalComparison`) -/
    | dec (op : Op) (l r : UnitsN)
    /-- an order of text, written through the table `Rank` -/
    | rank (op : Op) (l r : Term)
    /-- an order of booleans: `<=` and `>=` hold of equal ones, `<` and `>` of none -/
    | order (op : Op) (l r : Term)
    /-- `hasKey`: `(other \in DOMAIN subject)` -/
    | hasKey (subject other : Term)
    /-- `includes`: `(\E elementN \in 1..Len(subject): subject[elementN] = other)` -/
    | includes (subject other : Term)
    /-- `ints` is what the caller knows of the operands: both are integers, where nothing in the term says so (a field of an integer schema) -/
    | cmp (op : Op) (l r : Term) (ints : Bool)
    | not (r : RuleN)
    | and (rs : RuleNs)
    | or (rs : RuleNs)
    | all (of : Term) (name : String) (each : RuleN)
    | any (of : Term) (name : String) (each : RuleN)

  inductive RuleNs where
    | nil
    | cons (h : RuleN) (t : RuleNs)
end

mutual
  inductive ExprN where
    | term (t : Term)
    | choose (c : RuleN) (yes no : ExprN)
    | bind (name : String) (value : Term) (body : ExprN)
    | map (of : Term) (name : String) (body : ExprN)
    | fold (of : Term) (init : ExprN) (acc : String) (name : String) (body : ExprN)
    | arith (op : Arith) (l r : ExprN)
    /-- An object whose fields are expressions; `effect` marks a record of an effect, which the translator gives the fields it leaves out. -/
    | record (effect : Bool) (fields : ExprFields)
    | list (items : ExprNs)

  inductive ExprFields where
    | nil
    | cons (name : String) (e : ExprN) (t : ExprFields)

  inductive ExprNs where
    | nil
    | cons (h : ExprN) (t : ExprNs)
end

/-- The names the module gives the state and the command: `s` and `c`, or whatever `names` holds. -/
structure Names where
  state : String
  command : String

/-- What a name bound in the rule stands for in the text: `names` of `Compiler.rule`. -/
abbrev Ctx := List (String × TX)

def step (f : String) (rest : TXPosts) : TXPosts := if isIdent f then .dot f rest else .key f rest

def stepsOf : List String → TXPosts
  | [] => .nil
  | f :: fs => step f (stepsOf fs)

def TXPosts.append : TXPosts → TXPosts → TXPosts
  | .nil, y => y
  | .dot f x, y => .dot f (x.append y)
  | .key f x, y => .key f (x.append y)
  | .at i x, y => .at i (x.append y)

/-- The accesses `steps` of `t`: a text of accesses has one tree, so those of a base that is itself an access are joined to it. -/
def TX.projOf (t : TX) (steps : TXPosts) : TX :=
  match steps with
  | .nil => t
  | _ =>
    match t with
    | .proj b first => .proj b (first.append steps)
    | _ => .proj t steps

/-- `tlaString` of `src/tla.ts`: a character below U+0020 other than tab, newline, form feed and carriage return has no escape. -/
def writable (s : String) : Bool :=
  s.toList.all fun c => decide (c.toNat ≥ 32) || c == '\t' || c == '\n' || c == '\u000c' || c == '\r'

/-- `tlaInteger`: TLC reads 32 bits. -/
def tlaInt (n : Int) : Option TX := if tlcInt n then some (.int n) else none

/-- A field that is no identifier is written `["f"]`, which has an escape only for what `writable` allows; any other is outside the fragment. -/
def compPos (nm : Names) (ctx : Ctx) (p : Pos) : Option TX :=
  if !p.path.all (fun f => isIdent f || writable f) then none else
  match p.root with
  | .state => some ((TX.var (.root nm.state)).projOf (stepsOf p.path))
  | .command => some ((TX.var (.root nm.command)).projOf (stepsOf p.path))
  | .local n => (lookup ctx n).map fun r => r.projOf (stepsOf p.path)

def txsOf : List TX → TXs
  | [] => .nil
  | x :: xs => .cons x (txsOf xs)

mutual
  /-- A value as `Compiler.value` writes it. A string is taken as the caller has it, NFC and without an unpaired surrogate (`tlaString` refuses
  both); a Lean `String` holds no surrogate, and NFC is not checked here. A record is written `[f |-> v]` where every field is an identifier, and
  otherwise as a `CASE` over its keys, whose name `fieldN` is taken before the values of its fields. -/
  def compVal : Val → Nat → Option (TX × Nat)
    | .bool b, k => some (.bool b, k)
    | .int n, k => (tlaInt n).map (·, k)
    | .tag s, k => if writable s then some (.str s, k) else none
    | .null, k => some (.null, k)
    | .arr xs, k => do
      let (ts, k') ← compVals xs k
      some (.tuple (txsOf ts), k')
    | .obj [], k => some (.emptyObj, k)
    | .obj fs, k =>
      if fs.all (fun p => isIdent p.1) then do
        let (r, k') ← compFields fs k
        some (.record r, k')
      else if fs.all (fun p => writable p.1) then do
        let (r, k') ← compFields fs (k + 1)
        some (.recCase k r, k')
      else none

  def compVals : List Val → Nat → Option (List TX × Nat)
    | [], k => some ([], k)
    | v :: vs, k => do
      let (a, k1) ← compVal v k
      let (r, k2) ← compVals vs k1
      some (a :: r, k2)

  def compFields : List (String × Val) → Nat → Option (TXFields × Nat)
    | [], k => some (.nil, k)
    | (f, v) :: fs, k => do
      let (a, k1) ← compVal v k
      let (r, k2) ← compFields fs k1
      some (.cons f a r, k2)
end

def compPart (nm : Names) (ctx : Ctx) (p : Part) : Option TX := do
  let v ← compPos nm ctx p.pos
  if p.coef = 1 then some v else
    let c ← tlaInt p.coef
    some (.op .times (.cons c (.cons v .nil)))

def compParts (nm : Names) (ctx : Ctx) : List Part → Option (List TX)
  | [] => some []
  | p :: rest => do
    let a ← compPart nm ctx p
    let r ← compParts nm ctx rest
    some (a :: r)

/-- `(a + b + k)`: the parts, then the constant; a constant alone is `(k)`. -/
def compTerm (nm : Names) (ctx : Ctx) : Term → Nat → Option (TX × Nat)
  | .lit v, n => compVal v n
  | .pos p, n => (compPos nm ctx p).map (·, n)
  | .length p, n => (compPos nm ctx p).map (.len ·, n)
  | .linear parts k, n => do
    let items ← compParts nm ctx parts
    let c ← tlaInt k
    match items with
    | [] => some (.paren c, n)
    | _ => some (.op .plus (txsOf (items ++ [c])), n)

/-- A negative literal is written in parentheses where it is an operand of an arithmetic expression (`signed`). -/
def signed : TX → TX
  | .int n => if n < 0 then .paren (.int n) else .int n
  | t => t

def UnitsN.scale : UnitsN → Nat
  | .const p _ => p
  | .term _ sc => sc
  | .linear parts p _ => parts.foldl (fun m x => max m x.2.2) p

/-- The operand written at the scale `at`: its units, times the power of ten that carries them from their own scale. -/
def compUnits (nm : Names) (ctx : Ctx) : UnitsN → Nat → Option TX
  | .const p u, at' => tlaInt (u * 10 ^ (at' - p))
  | .term t sc, at' => do
    let (v, _) ← compTerm nm ctx t 0
    if at' == sc then some v else
      let w ← tlaInt (10 ^ (at' - sc))
      some (.op .times (.cons w (.cons v .nil)))
  | .linear parts p u, at' => do
    let items ← parts.mapM fun (coef, t, sc) => do
      let (v, _) ← compTerm nm ctx t 0
      let w := coef * 10 ^ (at' - sc)
      if w == 1 then some v else
        let wt ← tlaInt w
        some (.op .times (.cons wt (.cons v .nil)))
    let c ← tlaInt (u * 10 ^ (at' - p))
    match items with
    | [] => some (.paren c)
    | _ => some (.op .plus (txsOf (items ++ [c])))

/-- A term that is an integer wherever it is read: `Compiler.rule` writes an order of anything else through `Rank` or as `FALSE`. -/
def integral : Term → Bool
  | .lit (.int _) => true
  | .length _ => true
  | .linear _ _ => true
  | _ => false

mutual
  def compRule (nm : Names) (ctx : Ctx) : RuleN → Nat → Option (TX × Nat)
    | .cmp op l r ints, k => do
      let (a, k1) ← compTerm nm ctx l k
      let (b, k2) ← compTerm nm ctx r k1
      if !(op == .eq || op == .ne) && !(ints || (integral l && integral r)) then none else
      some (.op (.cmp op) (.cons a (.cons b .nil)), k2)
    | .dec op l r, k => do
      let at' := max l.scale r.scale
      let a ← compUnits nm ctx l at'
      let b ← compUnits nm ctx r at'
      some (.op (.cmp op) (.cons a (.cons b .nil)), k)
    | .rank op l r, k => do
      let (a, k1) ← compTerm nm ctx l k
      let (b, k2) ← compTerm nm ctx r k1
      some (.op (.cmp op) (.cons (.rank a) (.cons (.rank b) .nil)), k2)
    | .order op l r, k => do
      let (a, k1) ← compTerm nm ctx l k
      let (b, k2) ← compTerm nm ctx r k1
      let same := TX.op (.cmp .eq) (.cons a (.cons b .nil))
      match op with
      | .le | .ge => some (same, k2)
      | .lt | .gt => some (.op .conj (.cons same (.cons (.bool false) .nil)), k2)
      | _ => none
    | .hasKey s o, k => do
      let (a, k1) ← compTerm nm ctx s k
      let (b, k2) ← compTerm nm ctx o k1
      some (.op .mem (.cons b (.cons a .nil)), k2)
    | .includes s o, k => do
      let (a, k1) ← compTerm nm ctx s k
      let (b, k2) ← compTerm nm ctx o k1
      some (.incl (.elem k2) a (a.projOf (.at (.var (.elem k2)) .nil)) b, k2 + 1)
    | .not r, k => do
      let (t, k') ← compRule nm ctx r k
      some (.not t, k')
    | .and rs, k => do
      let (ts, k') ← compRules nm ctx rs k
      match ts with
      | [] => none
      | [t] => some (.paren t, k')
      | _ => some (.op .conj (txsOf ts), k')
    | .or rs, k => do
      let (ts, k') ← compRules nm ctx rs k
      match ts with
      | [] => none
      | [t] => some (.paren t, k')
      | _ => some (.op .disj (txsOf ts), k')
    | .all of n each, k => do
      let (bound, k1) ← compTerm nm ctx of (k + 1)
      let (body, k') ← compRule nm ((n, bound.projOf (.at (.var (.elem k)) .nil)) :: ctx) each k1
      some (.quant true (.elem k) bound body, k')
    | .any of n each, k => do
      let (bound, k1) ← compTerm nm ctx of (k + 1)
      let (body, k') ← compRule nm ((n, bound.projOf (.at (.var (.elem k)) .nil)) :: ctx) each k1
      some (.quant false (.elem k) bound body, k')

  def compRules (nm : Names) (ctx : Ctx) : RuleNs → Nat → Option (List TX × Nat)
    | .nil, k => some ([], k)
    | .cons h t, k => do
      let (a, k') ← compRule nm ctx h k
      let (r, k'') ← compRules nm ctx t k'
      some (a :: r, k'')
end

def ExprFields.has (name : String) : ExprFields → Bool
  | .nil => false
  | .cons f _ t => f == name || t.has name

def ExprFields.isNil : ExprFields → Bool
  | .nil => true
  | _ => false

def ExprFields.names : ExprFields → List String
  | .nil => []
  | .cons f _ t => f :: t.names

def TXFields.append : TXFields → TXFields → TXFields
  | .nil, y => y
  | .cons f v t, y => .cons f v (t.append y)

/-- The fields `Compiler.value` appends to an object: those an effect record leaves out (`failure`, `hasFailure`, `ifUnchanged`, `writes`,
`hasWrites`), and, where the object is the answer of the step, the `commands` it does not give. All are constants. -/
def defaultsFor (effect result : Bool) (fs : ExprFields) : List (String × Val) :=
  let effects : List (String × Val) :=
    if effect then
      let hasFailure := fs.has "failure"
      let hasWrites := fs.has "writes"
      (if hasFailure then [] else [("failure", .int 0)]) ++ [("hasFailure", .bool hasFailure)]
      ++ (if fs.has "ifUnchanged" then [] else [("ifUnchanged", .bool false)])
      ++ (if hasWrites then [] else [("writes", .arr [])]) ++ [("hasWrites", .bool hasWrites)]
    else []
  effects ++ (if result && !fs.has "commands" then [("commands", .arr [])] else [])

/- `res` is whether the expression is the answer of the step (`result` of `Compiler.value`): a choice and a `bind` hand it on, a field or an
item is not. -/
mutual
  def compExpr (nm : Names) (ctx : Ctx) (res : Bool) : ExprN → Nat → Option (TX × Nat)
    | .term t, k => compTerm nm ctx t k
    | .choose c y n, k => do
      let (a, k1) ← compRule nm ctx c k
      let (b, k2) ← compExpr nm ctx res y k1
      let (d, k3) ← compExpr nm ctx res n k2
      some (.ite a b d, k3)
    | .bind n v b, k => do
      let (bound, k1) ← compTerm nm ctx v (k + 1)
      let (body, k') ← compExpr nm ((n, .var (.loc k)) :: ctx) res b k1
      some (.letIn (.loc k) bound body, k')
    | .map of n b, k => do
      let (seq, k0) ← compTerm nm ctx of k
      let (body, k') ← compExpr nm ((n, seq.projOf (.at (.var (.idx k0)) .nil)) :: ctx) false b (k0 + 1)
      some (.comp (.idx k0) seq body, k')
    | .fold of init a n b, k => do
      let (seq, k0) ← compTerm nm ctx of k
      let (ini, k1) ← compExpr nm ctx false init k0
      let (body, k') ← compExpr nm ((n, seq.projOf (.at (.var (.idx (k1 + 2))) .nil)) :: (a, .var (.loc (k1 + 1))) :: ctx) false b (k1 + 3)
      some (.fold k1 (k1 + 1) (k1 + 2) seq ini body, k')
    | .arith op l r, k => do
      let (a, k1) ← compExpr nm ctx false l k
      let (b, k2) ← compExpr nm ctx false r k1
      match op with
      | .add => some (.op .plus (.cons (signed a) (.cons (signed b) .nil)), k2)
      | .sub => some (.op .minus (.cons (signed a) (.cons (signed b) .nil)), k2)
      | .mul => some (.op .times (.cons (signed a) (.cons (signed b) .nil)), k2)
    | .record eff fs, k =>
      let extras := defaultsFor eff res fs
      if fs.isNil && extras.isEmpty then some (.emptyObj, k)
      else if fs.names.all isIdent && extras.all (fun p => isIdent p.1) then do
        let (r, k1) ← compEFields nm ctx fs k
        let (e, k') ← compFields extras k1
        some (.record (r.append e), k')
      else if fs.names.all writable && extras.all (fun p => writable p.1) then do
        let (r, k1) ← compEFields nm ctx fs (k + 1)
        let (e, k') ← compFields extras k1
        some (.recCase k (r.append e), k')
      else none
    | .list items, k => do
      let (ts, k') ← compItems nm ctx items k
      some (.tuple (txsOf ts), k')

  def compEFields (nm : Names) (ctx : Ctx) : ExprFields → Nat → Option (TXFields × Nat)
    | .nil, k => some (.nil, k)
    | .cons f e t, k => do
      let (a, k1) ← compExpr nm ctx false e k
      let (r, k2) ← compEFields nm ctx t k1
      some (.cons f a r, k2)

  def compItems (nm : Names) (ctx : Ctx) : ExprNs → Nat → Option (List TX × Nat)
    | .nil, k => some ([], k)
    | .cons h t, k => do
      let (a, k1) ← compExpr nm ctx false h k
      let (r, k2) ← compItems nm ctx t k1
      some (a :: r, k2)
end

end ChiselTla
