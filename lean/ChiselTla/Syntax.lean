import ChiselTla.Core

/-!
# The TLA+ text the translator writes, as a syntax tree

`Compiler` in `src/tla.ts` writes a rule or an expression as text, and `ChiselTla/Core.lean` gives the translated formula a meaning
(`TForm.eval`) on a tree that is not that text: a name bound by a quantifier, a `bind` or a `map` is a local there, and the text writes the
element as `seq[index]` instead. This file is the tree of the text itself, with the meaning TLC gives it:

* `TX` has one constructor for each form the translator writes in the fragment of rules and expressions (comparisons, `/\`, `\/`, `~`,
  `\A`, `\E`, `CHOOSE`, `IF`, `LET`, `[i \in 1..Len(s) |-> b]`, `+`, `-`, `*`, `Len`, field and index access, and the literals of integers,
  booleans, strings, `Null`, sequences `<<…>>` and records `[f |-> v]`, `[k \in {…} |-> CASE …]` and `{{}}`), `(k \in DOMAIN r)` (`Sep.mem`), the place of a string in the table `Rank`
  (`TX.rank`) and `(\E x \in 1..Len(s): s[x] = v)` with a bare equality (`TX.incl`). Every binary form carries its own parentheses, so the tree is the reading of the text, with no
  precedence to get wrong; `Parse.lean` reads text into it and refuses a text that leans on a precedence.
* `TX.eval` is what TLC computes: a record access of a field that is not there, an index outside a sequence, `+` or `*` of two integers
  whose result leaves 32 bits are undefined, which is TLC refusing. An order is defined between integers only, since `(l < r)` of two strings is a
  precedence the translator never writes (it orders text through the table `Rank`: `TX.rank` is the place of a string in the variable `Rank`, an order of the two places,
  and `(k \in DOMAIN r)` and `(\E x \in 1..Len(s): s[x] = v)` are the forms of the relations `hasKey` and `includes`).
  Unlike the strict `TForm.eval`/`TExpr.eval` of `Core.lean`, it is lazy where TLC is: `\A` stops at the first `FALSE`, `\E` at the first `TRUE`, and a `LET`
  definition is read only where the body uses it.
-/
namespace ChiselTla

/-- A name of the text. The translator writes the name of the state and of the command of the module (`s` and `c`), and `elementN`, `indexN`
and `localN` for what a quantifier, a comprehension and a `LET` bind, with `N` a counter that only grows (`next` in `Compiler`): the generated
names are told apart from the rest by their constructor, so a proof never reasons about the digits of a string. -/
inductive VName where
  | root (s : String)
  | elem (n : Nat)
  | idx (n : Nat)
  | loc (n : Nat)
  deriving DecidableEq, Repr

/-- The separators of a parenthesised form: the comparisons, `+`, `/\`, `\/`, `-` and `*`. -/
inductive Sep where
  | cmp (op : Op)
  | plus
  | conj
  | disj
  | minus
  | times
  /-- `(k \in DOMAIN r)`: whether the record `r` has the field `k` (`hasKey`) -/
  | mem
  deriving DecidableEq, Repr

mutual
  inductive TX where
    | bool (b : Bool)
    | int (n : Int)
    | str (s : String)
    /-- the model value `Null` -/
    | null
    /-- a name: the state, the command, or a variable a quantifier, a `LET` or a comprehension binds -/
    | var (name : VName)
    /-- `t.f["g"][i]`: the accesses written one after the other, `base` itself no access (so a text has one reading) -/
    | proj (base : TX) (steps : TXPosts)
    /-- `Len(t)` -/
    | len (t : TX)
    /-- `(t)`: how the translator writes a negative literal that is an operand, and a constant alone -/
    | paren (t : TX)
    /-- `(IF c THEN y ELSE n)` -/
    | ite (c y n : TX)
    /-- `(LET x == v IN b)` -/
    | letIn (x : VName) (v b : TX)
    /-- `(\A x \in 1..Len(of): body)` (`universal`), `(\E x \in 1..Len(of): body)` -/
    | quant (universal : Bool) (x : VName) (of body : TX)
    /-- `[x \in 1..Len(of) |-> body]` -/
    | comp (x : VName) (of body : TX)
    /-- `(LET RECURSIVE localF(_, _) localF(localA, indexI) == IF (indexI > Len(of)) THEN localA ELSE localF(body, (indexI + 1)) IN localF(init, 1))`:
    the body at each element, read as `of[indexI]` by the text, with the accumulator the steps before it left in `localA`, from `init`. -/
    | fold (f a i : Nat) (of init body : TX)
    /-- `(a = b)`, `(a + b + c)`, `(a /\ b /\ c)`: the items with the separator of `sep` between them -/
    | op (sep : Sep) (items : TXs)
    /-- `~(t)` -/
    | not (t : TX)
    /-- `<<a, b>>`, `<<>>` -/
    | tuple (items : TXs)
    /-- `[f |-> a, g |-> b]`: the fields of a record whose names are all identifiers (at least one) -/
    | record (fields : TXFields)
    /-- `[field3 \in {"a b", "c"} |-> CASE field3 = "a b" -> a [] field3 = "c" -> b]`: a record with a field that is no identifier; `n` is the counter of its name -/
    | recCase (n : Nat) (fields : TXFields)
    /-- `{{}}`: an object with no field -/
    | emptyObj
    /-- `(CHOOSE i \in 1..Len(Rank): Rank[i] = t)`: the place of a string in the table `Rank` (how an order of text is written) -/
    | rank (t : TX)
    /-- `(\E x \in 1..Len(of): lhs = rhs)`: the body is a bare equality, as the translator writes `includes` -/
    | incl (x : VName) (of lhs rhs : TX)
    /-- `Step(s, c)`: the call of the induction module, where a transition reads the state a step leaves as `Step(s, c).state` (its `Outcomes` read it as `r.state`) -/
    | call

  inductive TXFields where
    | nil
    | cons (name : String) (v : TX) (t : TXFields)

  inductive TXs where
    | nil
    | cons (h : TX) (t : TXs)

  /-- The accesses of a `proj`, innermost first. -/
  inductive TXPosts where
    | nil
    /-- `.f`, a field that is an identifier -/
    | dot (field : String) (rest : TXPosts)
    /-- `["f"]`, any other field -/
    | key (field : String) (rest : TXPosts)
    /-- `[i]` -/
    | at (index : TX) (rest : TXPosts)
end

mutual
  def TX.beq : TX → TX → Bool
    | .bool a, .bool b => a == b
    | .int a, .int b => a == b
    | .str a, .str b => a == b
    | .null, .null => true
    | .var a, .var b => a == b
    | .proj a x, .proj b y => a.beq b && x.beq y
    | .len a, .len b => a.beq b
    | .paren a, .paren b => a.beq b
    | .ite a b c, .ite d e f => a.beq d && b.beq e && c.beq f
    | .letIn x a b, .letIn y c d => x == y && a.beq c && b.beq d
    | .quant u x a b, .quant v y c d => u == v && x == y && a.beq c && b.beq d
    | .comp x a b, .comp y c d => x == y && a.beq c && b.beq d
    | .fold f a i o x b, .fold g c j p y d => f == g && a == c && i == j && o.beq p && x.beq y && b.beq d
    | .op s a, .op t b => s == t && a.beq b
    | .not a, .not b => a.beq b
    | .tuple a, .tuple b => a.beq b
    | .record a, .record b => a.beq b
    | .recCase n a, .recCase m b => n == m && a.beq b
    | .emptyObj, .emptyObj => true
    | .rank a, .rank b => a.beq b
    | .incl x a b c, .incl y d e f => x == y && a.beq d && b.beq e && c.beq f
    | .call, .call => true
    | _, _ => false

  def TXFields.beq : TXFields → TXFields → Bool
    | .nil, .nil => true
    | .cons f a as, .cons g b bs => f == g && a.beq b && as.beq bs
    | _, _ => false

  def TXs.beq : TXs → TXs → Bool
    | .nil, .nil => true
    | .cons a as, .cons b bs => a.beq b && as.beq bs
    | _, _ => false

  def TXPosts.beq : TXPosts → TXPosts → Bool
    | .nil, .nil => true
    | .dot f a, .dot g b => f == g && a.beq b
    | .key f a, .key g b => f == g && a.beq b
    | .at i a, .at j b => i.beq j && a.beq b
    | _, _ => false
end

instance : BEq TX := ⟨TX.beq⟩

/-! ## What TLC computes -/

/-- The values of the names in scope. -/
abbrev Vars := List (VName × TVal)

def lookupV : Vars → VName → Option TVal
  | [], _ => none
  | (k, v) :: rest, n => if k = n then some v else lookupV rest n

def tbool : Option TVal → Option Bool
  | some (.bool b) => some b
  | _ => none

/-- `s, s + 1, ..., s + n - 1`: `1..Len(t)` is `idxFrom 1 (Len t)`. -/
def idxFrom : Int → Nat → List Int
  | _, 0 => []
  | s, n + 1 => s :: idxFrom (s + 1) n

def tAllI (f : Int → Option Bool) : List Int → Option Bool
  | [] => some true
  | k :: ks =>
    match f k with
    | some false => some false
    | some true => tAllI f ks
    | none => none

def tAnyI (f : Int → Option Bool) : List Int → Option Bool
  | [] => some false
  | k :: ks =>
    match f k with
    | some true => some true
    | some false => tAnyI f ks
    | none => none

/-- `LET RECURSIVE`'s fold: the accumulator is a definition TLC reads only where the body uses it, so one it could not compute is no name. -/
def tFoldI (f : Option TVal → Int → Option TVal) : Option TVal → List Int → Option TVal
  | acc, [] => acc
  | acc, k :: ks => tFoldI f (f acc k) ks

def tMapI (f : Int → Option TVal) : List Int → Option (List TVal)
  | [] => some []
  | k :: ks =>
    match f k, tMapI f ks with
    | some a, some r => some (a :: r)
    | _, _ => none

/-- `a + x1 + x2 + ...`, left to right, TLC refusing each partial sum that leaves 32 bits. -/
def tsum : Int → List Int → Option Int
  | acc, [] => some acc
  | acc, x :: xs => if tlcInt (acc + x) then tsum (acc + x) xs else none

def tints : List TVal → Option (List Int)
  | [] => some []
  | .int n :: rest => (tints rest).map (n :: ·)
  | _ => none

/-- A sum of at least one item, each of them an integer. -/
def tsumOf (xs : List TVal) : Option TVal :=
  match tints xs with
  | some (x :: rest) => (tsum x rest).map TVal.int
  | _ => none

/-- `=` and `#` of `TVal.same`; an order of two integers. -/
def Op.plain : Op → TVal → TVal → Option Bool
  | .eq, a, b => a.same b
  | .ne, a, b => (a.same b).map (!·)
  | .lt, .int a, .int b => some (decide (a < b))
  | .le, .int a, .int b => some (decide (a ≤ b))
  | .gt, .int a, .int b => some (decide (a > b))
  | .ge, .int a, .int b => some (decide (a ≥ b))
  | _, _, _ => none

/-- What a separator computes of its items, all of them already evaluated (`/\` and `\/` are evaluated lazily, in `TX.eval`). -/
def Sep.apply : Sep → List TVal → Option TVal
  | .cmp o, [a, b] => (o.plain a b).map TVal.bool
  | .plus, xs => tsumOf xs
  | .minus, [.int a, .int b] => if tlcInt (a - b) then some (.int (a - b)) else none
  | .times, [.int a, .int b] => if tlcInt (a * b) then some (.int (a * b)) else none
  | .mem, [.str k, .record fs] => some (.bool (lookup fs k).isSome)
  | .mem, [.str _, .emptyObject] => some (.bool false)
  | _, _ => none

mutual
  def TX.eval (vs : Vars) : TX → Option TVal
    | .bool b => some (.bool b)
    | .int n => some (.int n)
    | .str s => some (.str s)
    | .null => some .null
    | .call => lookupV vs (.root "Step(s, c)")
    | .var n => lookupV vs n
    | .proj b ps =>
      match b.eval vs with
      | some v => ps.eval vs v
      | none => none
    | .len t =>
      match t.eval vs with
      | some (.seq xs) => some (.int xs.length)
      | _ => none
    | .paren t => t.eval vs
    | .ite c y n =>
      match c.eval vs with
      | some (.bool true) => y.eval vs
      | some (.bool false) => n.eval vs
      | _ => none
    | .letIn x v b =>
      match v.eval vs with
      | some w => b.eval ((x, w) :: vs)
      | none => b.eval (vs.filter fun e => e.1 ≠ x)
    | .quant true x of body =>
      match of.eval vs with
      | some (.seq xs) => (tAllI (fun k => tbool (body.eval ((x, .int k) :: vs))) (idxFrom 1 xs.length)).map TVal.bool
      | _ => none
    | .quant false x of body =>
      match of.eval vs with
      | some (.seq xs) => (tAnyI (fun k => tbool (body.eval ((x, .int k) :: vs))) (idxFrom 1 xs.length)).map TVal.bool
      | _ => none
    | .comp x of body =>
      match of.eval vs with
      | some (.seq xs) => (tMapI (fun k => body.eval ((x, .int k) :: vs)) (idxFrom 1 xs.length)).map TVal.seq
      | _ => none
    | .fold _ a i of init body =>
      match of.eval vs with
      | some (.seq xs) =>
        tFoldI (fun acc k =>
          body.eval ((.idx i, .int k) :: (match acc with
            | some w => (.loc a, w) :: vs
            | none => vs.filter fun e => e.1 ≠ .loc a))) (init.eval vs) (idxFrom 1 xs.length)
      | _ => none
    | .op .conj xs => (xs.evalConj vs).map TVal.bool
    | .op .disj xs => (xs.evalDisj vs).map TVal.bool
    | .op s xs =>
      match xs.eval vs with
      | some vals => Sep.apply s vals
      | none => none
    | .not t => (tbool (t.eval vs)).map (fun b => .bool (!b))
    | .tuple xs => (xs.eval vs).map TVal.seq
    | .record fs => (fs.eval vs).map TVal.record
    | .recCase _ fs => (fs.eval vs).map TVal.record
    | .emptyObj => some .emptyObject
    | .incl x of l r =>
      match of.eval vs with
      | some (.seq xs) =>
        (tAnyI (fun k => match l.eval ((x, .int k) :: vs), r.eval ((x, .int k) :: vs) with
          | some a, some b => a.same b
          | _, _ => none) (idxFrom 1 xs.length)).map TVal.bool
      | _ => none
    | .rank t =>
      match t.eval vs, lookupV vs (.root "Rank") with
      | some (.str s), some (.seq table) => ((table.findIdx? fun e => e.same (.str s) == some true).map fun i => TVal.int (i + 1))
      | _, _ => none

  /-- The fields of a record literal, each with its value; a `CASE` record is the same function. -/
  def TXFields.eval (vs : Vars) : TXFields → Option (List (String × TVal))
    | .nil => some []
    | .cons f h t =>
      match h.eval vs, t.eval vs with
      | some a, some r => some ((f, a) :: r)
      | _, _ => none

  /-- The accesses, one after the other, from the value of the base. -/
  def TXPosts.eval (vs : Vars) (v : TVal) : TXPosts → Option TVal
    | .nil => some v
    | .dot f rest =>
      match v with
      | .record fs => match lookup fs f with
        | some w => rest.eval vs w
        | none => none
      | _ => none
    | .key f rest =>
      match v with
      | .record fs => match lookup fs f with
        | some w => rest.eval vs w
        | none => none
      | _ => none
    | .at i rest =>
      match v, i.eval vs with
      | .seq xs, some (.int k) =>
        if 1 ≤ k ∧ k ≤ xs.length then
          match xs[(k - 1).toNat]? with
          | some w => rest.eval vs w
          | none => none
        else none
      | _, _ => none

  /-- Every item, in order; undefined where one is. -/
  def TXs.eval (vs : Vars) : TXs → Option (List TVal)
    | .nil => some []
    | .cons h t =>
      match h.eval vs, t.eval vs with
      | some a, some r => some (a :: r)
      | _, _ => none

  /-- `/\` is evaluated left to right and stops at FALSE, as TLC and tla-ts do (`TForm.eval`). -/
  def TXs.evalConj (vs : Vars) : TXs → Option Bool
    | .nil => some true
    | .cons h t =>
      match tbool (h.eval vs) with
      | some false => some false
      | some true => t.evalConj vs
      | none => none

  def TXs.evalDisj (vs : Vars) : TXs → Option Bool
    | .nil => some false
    | .cons h t =>
      match tbool (h.eval vs) with
      | some true => some true
      | some false => t.evalDisj vs
      | none => none
end

end ChiselTla
