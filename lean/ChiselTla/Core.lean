/-!
# The core of the TLA+ translation of a chisel machine

What is modelled, and what is not.

* The source side is the part of chisel that `src/rule.ts` (`holds`, `compares`, `ordering`) and
  `src/model.ts` (`interpret` of a `choose`) evaluate, written the way those functions are written,
  including their quirks: a comparison with an absent side holds, and values of different kinds have no order.
* The target side is TLA+ as mathematics: a record access of a field that is not there, an ordering of values
  that are not integers, and `=` between values of different kinds mean nothing (TLC refuses them, and a refusal
  is the safe side).
* `translate*` is `Compiler.rule` / `Compiler.value` / `Compiler.term` in `src/tla.ts`, on syntax trees.
  Printing those trees as the text tla-ts reads is not covered.
* Values are booleans, integers, enum tags, null, arrays and records nested to any depth. `null` is the model value
  `Null` of the module (`CONSTANT Null`, set to itself in the configuration), which TLC finds equal only to itself and
  different from a value of any other kind (`TVal.same`). effects are the next step.
-/
namespace ChiselTla

/-- A value a machine holds. -/
inductive Val where
  | bool (b : Bool)
  | int (n : Int)
  | tag (s : String)
  | null
  | obj (fields : List (String × Val))
  | arr (items : List Val)

/-- The kinds a schema gives a field. -/
inductive Ty where
  | bool | int | tag | null | obj | arr
  deriving DecidableEq, Repr

def Val.ty : Val → Ty
  | .bool _ => .bool
  | .int _ => .int
  | .tag _ => .tag
  | .null => .null
  | .obj _ => .obj
  | .arr _ => .arr

/-- A machine reads the state it updates and the command it is given. -/
inductive Root where
  | state | command
  /-- A name bound inside a rule: the element of an `all` or `any`. -/
  | local (name : String)
  deriving DecidableEq, Repr

/-- A field of the state or of the command, reached through nested records. -/
structure Pos where
  root : Root
  path : List String
  deriving DecidableEq, Repr

/-- One part of a linear term: a field weighed by a whole number. -/
structure Part where
  coef : Int
  pos : Pos
  deriving Repr

inductive Term where
  | lit (v : Val)
  | pos (p : Pos)
  /-- `$.a.$plus($.b)`: the parts weighed by whole numbers plus a constant (`LinearTermData` in `src/rule.ts`). -/
  | linear (parts : List Part) (const : Int)
  /-- The length of an array field (`measure: "length"`). -/
  | length (p : Pos)

inductive Op where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- The arithmetic of whole numbers `arithmeticOf` in `src/model.ts` does. -/
inductive Arith where
  | add | sub | mul
  deriving DecidableEq, Repr

def Arith.apply : Arith → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- `Number.isSafeInteger`: the exact range of a JavaScript number. -/
def safeInt (z : Int) : Bool := decide (-9007199254740991 ≤ z) && decide (z ≤ 9007199254740991)

/-- What TLC reads: integers of 32 bits (`tlaInteger` in `src/tla.ts`). -/
def tlcInt (z : Int) : Bool := decide (-2147483648 ≤ z) && decide (z ≤ 2147483647)

-- `+`, `-` and `*` of `arithmeticOf` and of TLA+, and the two ranges, worked out by hand: a JavaScript number is exact up to
-- 2^53 - 1, and TLC reads integers from -2^31 to 2^31 - 1 (`tlaInteger` in `src/tla.ts`).
example : Arith.apply .add 2 3 = 5 := rfl
example : Arith.apply .sub 2 3 = -1 := rfl
example : Arith.apply .mul 2 3 = 6 := rfl
example : tlcInt 2147483647 = true := by decide
example : tlcInt 2147483648 = false := by decide
example : tlcInt (-2147483648) = true := by decide
example : tlcInt (-2147483649) = false := by decide
example : safeInt 9007199254740991 = true := by decide
example : safeInt 9007199254740992 = false := by decide
example : safeInt (-9007199254740991) = true := by decide
example : safeInt (-9007199254740992) = false := by decide

inductive Rule where
  | cmp (op : Op) (l r : Term)
  | not (r : Rule)
  | and (a b : Rule)
  | or (a b : Rule)
  /-- `of.$all(element => each)`: every element of an array (an absent or non-array `of` holds, as in `holds`). -/
  | all (of : Term) (name : String) (each : Rule)
  | any (of : Term) (name : String) (each : Rule)

inductive Expr where
  | term (t : Term)
  | choose (c : Rule) (yes no : Expr)
  /-- `bind(schema, value, name => body)`: the value of a field named for the body. -/
  | bind (name : String) (value : Term) (body : Expr)
  /-- `map(of, name => body)`: the body at each element of an array. -/
  | map (of : Term) (name : String) (body : Expr)
  /-- `fold(of, init, (acc, name) => body)`: the body at each element of an array, with the accumulator the steps before it left, from `init`. -/
  | fold (of : Term) (init : Expr) (acc : String) (name : String) (body : Expr)
  /-- `arithmetic(op, l, r)` of two integers. -/
  | arith (op : Arith) (l r : Expr)
  /-- `{}`: the object with no field, which `interpret` returns for a plain object of no key.

  An object whose fields are expressions is `recCons name x (recCons … emptyRec)` rather than a node holding a `List (String × Expr)`: a
  nested inductive has no `induction` tactic, so every proof over `Expr` would have to be rewritten as a mutual theorem, and none of the
  functions below reduces by `decide` any more. -/
  | emptyRec
  /-- `{ name: x, ...rest }` of a plain object written with expressions as its values (`interpret` reads each value and
  `Object.fromEntries`s them). `rest` is the object of the fields after this one. A name written twice is a value no object has, so it has none
  here (TLC refuses `[a |-> 1, a |-> 2]` as `Non-unique fields in constructor`). -/
  | recCons (name : String) (x : Expr) (rest : Expr)

/-! ## Records -/

def lookup {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k, v) :: rest, f => if k = f then some v else lookup rest f

theorem lookup_map {α β : Type} (g : α → β) (r : List (String × α)) (f : String) :
    lookup (r.map (fun p => (p.1, g p.2))) f = (lookup r f).map g := by
  induction r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    by_cases h : k = f <;> simp [lookup, h, ih]

/-- The field a path names, reached through nested records. -/
def Val.get : Val → List String → Option Val
  | v, [] => some v
  | .obj fs, k :: rest => (lookup fs k).bind (fun v => v.get rest)
  | _, _ :: _ => none

/-- A state and a command, as TypeScript holds them. -/
structure Env where
  state : List (String × Val)
  command : List (String × Val)
  locals : List (String × Val) := []
  /-- Every string the module orders by `Rank`, in code point order (`String.lt`): what `Compiler` collects from the schemas and constants. -/
  table : List String := []
  table_sorted : table.Pairwise (· < ·) := by simp

def Env.read (e : Env) : Pos → Option Val
  | ⟨.state, path⟩ => (Val.obj e.state).get path
  | ⟨.command, path⟩ => (Val.obj e.command).get path
  | ⟨.local n, path⟩ => (lookup e.locals n).bind (fun v => v.get path)

/-- Bind a name to a value (`bindElement` in `src/rule.ts`). -/
def Env.bind (e : Env) (n : String) (v : Val) : Env := { e with locals := (n, v) :: e.locals }

/-! ## The source: what `src/rule.ts` and `src/model.ts` compute -/

/-- The sum of the parts; absent where a part is absent, and where it is not an integer. -/
def sumParts (e : Env) : List Part → Option Int
  | [] => some 0
  | p :: rest =>
    match e.read p.pos, sumParts e rest with
    | some (.int n), some m => some (p.coef * n + m)
    | _, _ => none

def Term.ts (e : Env) : Term → Option Val
  | .lit v => some v
  | .pos p => e.read p
  | .linear parts c => (sumParts e parts).map (fun n => .int (n + c))
  | .length p => match e.read p with
    | some (.arr xs) => some (.int xs.length)
    | _ => none

/-- `ordering` in `src/rule.ts`: a number for two integers, the order of code points (`compareText`) for two strings, equal or `NaN` for
two booleans, `NaN` between kinds. -/
def ordering : Val → Val → Option Int
  | .int a, .int b => some (a - b)
  | .bool a, .bool b => if a = b then some 0 else none
  | .tag a, .tag b => if a = b then some 0 else if a < b then some (-1) else some 1
  | _, _ => none

mutual
  /-- `deepEqual` of `src/equal.ts`: equal scalars, two nulls, two records with the same keys
  (in any order) and equal values, two arrays equal element by element. -/
  def Val.deepEq : Val → Val → Bool
    | .bool a, .bool b => a == b
    | .int a, .int b => a == b
    | .tag a, .tag b => a == b
    | .null, .null => true
    | .obj xs, .obj ys => xs.length == ys.length && fieldsIn xs ys
    | .arr xs, .arr ys => listEq xs ys
    | _, _ => false

  /-- Every field of the first is a field of the second with an equal value. -/
  def fieldsIn : List (String × Val) → List (String × Val) → Bool
    | [], _ => true
    | (k, v) :: rest, ys =>
      (match lookup ys k with
        | some w => v.deepEq w
        | none => false) && fieldsIn rest ys

  def listEq : List Val → List Val → Bool
    | [], [] => true
    | x :: xs, y :: ys => x.deepEq y && listEq xs ys
    | _, _ => false
end

/-- `alike` in `compares`: equal by `ordering`, or without an order (`NaN`) and `deepEqual`. -/
def Val.alike (a b : Val) : Bool :=
  decide (ordering a b = some 0) || a.deepEq b

/-- `compares` once both sides are there; `none` is `NaN`, which no order operator holds of. -/
def Op.ts : Op → Option Int → Bool → Bool
  | .lt, o, _ => o.any (· < 0)
  | .le, o, _ => o.any (· ≤ 0)
  | .gt, o, _ => o.any (· > 0)
  | .ge, o, _ => o.any (· ≥ 0)
  | .eq, _, same => same
  | .ne, _, same => !same

def Rule.ts (e : Env) : Rule → Bool
  | .cmp op l r =>
    match l.ts e, r.ts e with
    -- "where either side is absent it holds"
    | some a, some b => op.ts (ordering a b) (a.alike b)
    | _, _ => true
  | .not r => !r.ts e
  | .and a b => a.ts e && b.ts e
  | .or a b => a.ts e || b.ts e
  | .all of n each =>
    match of.ts e with
    | some (.arr xs) => xs.all (fun x => each.ts (e.bind n x))
    | _ => true
  | .any of n each =>
    match of.ts e with
    | some (.arr xs) => xs.any (fun x => each.ts (e.bind n x))
    | _ => false

/-- The values of a body at each element, defined when it is defined at every one. -/
def sMap (f : Val → Option Val) : List Val → Option (List Val)
  | [] => some []
  | x :: xs =>
    match f x, sMap f xs with
    | some a, some r => some (a :: r)
    | _, _ => none

/-- The accumulator after each element, defined when every step is. -/
def sFold (f : Val → Val → Option Val) : Val → List Val → Option Val
  | a, [] => some a
  | a, x :: xs =>
    match f a x with
    | some b => sFold f b xs
    | none => none

def Expr.ts (e : Env) : Expr → Option Val
  | .term t => t.ts e
  | .choose c y n => if c.ts e then y.ts e else n.ts e
  | .bind n t b =>
    match t.ts e with
    | some v => b.ts (e.bind n v)
    | none => none
  | .map of n b =>
    match of.ts e with
    | some (.arr xs) => (sMap (fun x => b.ts (e.bind n x)) xs).map Val.arr
    | _ => none
  | .fold of init a n b =>
    match of.ts e, init.ts e with
    | some (.arr xs), some v0 => sFold (fun acc x => b.ts ((e.bind a acc).bind n x)) v0 xs
    | _, _ => none
  | .arith op l r =>
    match l.ts e, r.ts e with
    | some (.int a), some (.int b) => if safeInt (op.apply a b) then some (.int (op.apply a b)) else none
    | _, _ => none
  | .emptyRec => some (.obj [])
  | .recCons k x rest =>
    match x.ts e, rest.ts e with
    | some v, some (.obj fs) => if (lookup fs k).isNone then some (.obj ((k, v) :: fs)) else none
    | _, _ => none

/-! ## The target: TLA+ -/

/-- A TLA+ value. `null` is what chisel's `null` is written as: a model value (`CONSTANT Null`), which TLC finds equal to nothing but itself,
whatever it is compared with, so that it differs from every other value and is never refused. -/
inductive TVal where
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | null
  /-- `{{}}`: no TLA+ record has no field, so an object with none is a set holding the empty set. -/
  | emptyObject
  | record (fields : List (String × TVal))
  /-- `<<…>>` -/
  | seq (items : List TVal)

/-- The kind of a TLA+ value, named as the kind of chisel value it stands for. -/
def TVal.sort : TVal → Ty
  | .bool _ => .bool
  | .int _ => .int
  | .str _ => .tag
  | .null => .null
  | .emptyObject => .obj
  | .record _ => .obj
  | .seq _ => .arr

/-- A record as `Compiler.value` writes it: a function on its field names, or `{{}}` when it has none. -/
def TVal.ofRec : List (String × TVal) → TVal
  | [] => .emptyObject
  | f :: fs => .record (f :: fs)

mutual
  /-- `Compiler.value` on a value: null is `{}`, a record is a function on its field names. -/
  def Val.enc : Val → TVal
    | .bool b => .bool b
    | .int n => .int n
    | .tag s => .str s
    | .null => .null
    | .obj fs => TVal.ofRec (encFields fs)
    | .arr xs => .seq (encList xs)

  def encFields : List (String × Val) → List (String × TVal)
    | [] => []
    | (k, v) :: rest => (k, v.enc) :: encFields rest

  def encList : List Val → List TVal
    | [] => []
    | v :: rest => v.enc :: encList rest
end

/-- A record with a field is a record. -/
theorem ofRec_encFields_cons (x : String × Val) (xs : List (String × Val)) :
    TVal.ofRec (encFields (x :: xs)) = TVal.record (encFields (x :: xs)) := by
  obtain ⟨k, v⟩ := x; rfl

/-- An object is written as `{{}}` or as a record. -/
theorem enc_obj_cases (fs : List (String × Val)) :
    (Val.obj fs).enc = TVal.emptyObject ∨ ∃ l, (Val.obj fs).enc = TVal.record l := by
  cases fs with
  | nil => left; rfl
  | cons f fs' => right; exact ⟨encFields (f :: fs'), by simp [Val.enc, ofRec_encFields_cons]⟩

/-- What is written as an integer is that integer. -/
theorem enc_eq_int (v : Val) (n : Int) (h : v.enc = TVal.int n) : v = Val.int n := by
  cases v with
  | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [h'] at h
  | _ => simp_all [Val.enc]

/-- What is written as a boolean is that boolean. -/
theorem enc_eq_bool (v : Val) (b : Bool) (h : v.enc = TVal.bool b) : v = Val.bool b := by
  cases v with
  | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [h'] at h
  | _ => simp_all [Val.enc]

/-- What is written as a string is that string. -/
theorem enc_eq_str (v : Val) (k : String) (h : v.enc = TVal.str k) : v = Val.tag k := by
  cases v with
  | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [h'] at h
  | _ => simp_all [Val.enc]

theorem encList_eq (xs : List Val) : encList xs = xs.map Val.enc := by
  induction xs with
  | nil => rfl
  | cons v rest ih => simp [encList, ih]

theorem encFields_eq (fs : List (String × Val)) :
    encFields fs = fs.map (fun p => (p.1, p.2.enc)) := by
  induction fs with
  | nil => rfl
  | cons p rest ih => obtain ⟨k, v⟩ := p; simp [encFields, ih]

theorem lookup_encFields (fs : List (String × Val)) (k : String) :
    lookup (encFields fs) k = (lookup fs k).map Val.enc := by
  rw [encFields_eq]; exact lookup_map Val.enc fs k

/-- What is written as `{{}}` is the object with no field. -/
theorem enc_eq_emptyObject (v : Val) (h : v.enc = TVal.emptyObject) : v = Val.obj [] := by
  cases v with
  | obj fs =>
    cases fs with
    | nil => rfl
    | cons f fs' => simp [Val.enc, ofRec_encFields_cons] at h
  | _ => simp_all [Val.enc]

/-- What is written as a record is an object, whose fields are written as the record's. -/
theorem enc_eq_record (v : Val) (fs : List (String × TVal)) (h : v.enc = TVal.record fs) :
    ∃ gs, v = Val.obj gs ∧ encFields gs = fs := by
  cases v with
  | obj gs =>
    cases gs with
    | nil => simp [Val.enc, TVal.ofRec, encFields] at h
    | cons g gs' =>
      refine ⟨g :: gs', rfl, ?_⟩
      simpa [Val.enc, ofRec_encFields_cons] using h
  | _ => simp_all [Val.enc]

structure TEnv where
  state : List (String × TVal)
  command : List (String × TVal)
  locals : List (String × TVal) := []
  /-- The table `Rank` of the module, the module's table of the strings an order compares. -/
  table : List String := []
  table_sorted : table.Pairwise (· < ·) := by simp

def Env.enc (e : Env) : TEnv where
  state := encFields e.state
  command := encFields e.command
  locals := encFields e.locals
  table := e.table
  table_sorted := e.table_sorted

def TEnv.bind (e : TEnv) (n : String) (v : TVal) : TEnv := { e with locals := (n, v) :: e.locals }

/-- The field a path names of a TLA+ record. -/
def TVal.get : TVal → List String → Option TVal
  | v, [] => some v
  | .record fs, k :: rest => (lookup fs k).bind (fun v => v.get rest)
  | _, _ :: _ => none

def TEnv.read (e : TEnv) : Pos → Option TVal
  | ⟨.state, path⟩ => (TVal.ofRec e.state).get path
  | ⟨.command, path⟩ => (TVal.ofRec e.command).get path
  | ⟨.local n, path⟩ => (lookup e.locals n).bind (fun v => v.get path)

inductive TTerm where
  | lit (v : TVal)
  | access (p : Pos)
  /-- `(2 * s.a + c.b + 3)`: `Compiler.term` in `src/tla.ts`. -/
  | linear (parts : List Part) (const : Int)
  /-- `Len(s.items)` -/
  | length (p : Pos)

inductive TForm where
  | cmp (op : Op) (l r : TTerm)
  | not (r : TForm)
  | and (a b : TForm)
  | or (a b : TForm)
  /-- `\\A x \\in 1..Len(of): each` (and `\\E`) -/
  | all (of : TTerm) (name : String) (each : TForm)
  | any (of : TTerm) (name : String) (each : TForm)

inductive TExpr where
  | term (t : TTerm)
  | ite (c : TForm) (yes no : TExpr)
  /-- `LET name == value IN body` -/
  | letIn (name : String) (value : TTerm) (body : TExpr)
  /-- `[i \\in 1..Len(of) |-> body]` -/
  | comprehension (of : TTerm) (name : String) (body : TExpr)
  /-- `LET RECURSIVE F(_, _) F(acc, i) == IF i > Len(of) THEN acc ELSE F(body, i + 1) IN F(init, 1)`: the body at each element, with the accumulator so far. -/
  | fold (of : TTerm) (init : TExpr) (acc : String) (name : String) (body : TExpr)
  /-- `(l + r)`, `(l - r)`, `(l * r)` -/
  | arith (op : Arith) (l r : TExpr)
  /-- `{{}}`, what `Compiler.value` writes for an object with no field. -/
  | emptyRec
  /-- `[name |-> x, …]`: the field `name` and then the fields of `rest`. -/
  | recCons (name : String) (x : TExpr) (rest : TExpr)

/-- The terms of the sum `Compiler.term` writes, `(t1 + t2 + ... + k)`, in the order it writes them: a part weighed by 1 is its value, any
other is `(coef * value)`, a coefficient written as a literal and a product that TLC computes, both within 32 bits. `+` and `*` of TLA+ are defined on integers only. -/
def tparts (e : TEnv) : List Part → Option (List Int)
  | [] => some []
  | p :: rest =>
    match e.read p.pos, tparts e rest with
    | some (.int n), some xs =>
      if p.coef = 1 then some (n :: xs) else if tlcInt p.coef && tlcInt (p.coef * n) then some (p.coef * n :: xs) else none
    | _, _ => none

/-- TLC adds left to right and refuses an integer past 32 bits, so every partial sum, the last one with the constant included, must
fit: `(a + b + -1)` with `a = 2^31 - 1` and `b = 1` is refused though its value fits. -/
def tchain : Int → List Int → Int → Option Int
  | acc, [], k => if tlcInt (acc + k) then some (acc + k) else none
  | acc, x :: xs, k => if tlcInt (acc + x) then tchain (acc + x) xs k else none

def tlinear (e : TEnv) (parts : List Part) (k : Int) : Option Int :=
  match tparts e parts with
  | none => none
  | some [] => if tlcInt k then some k else none
  | some (x :: xs) => if tlcInt k then tchain x xs k else none

def TTerm.eval (e : TEnv) : TTerm → Option TVal
  | .lit v => some v
  | .access p => e.read p
  | .linear parts c => (tlinear e parts c).map (fun n => .int n)
  | .length p => match e.read p with
    | some (.seq xs) => some (.int xs.length)
    | _ => none

mutual
  /-- `=` of two TLA+ values of one kind: records are functions, equal when their domains and values are, and
  sequences are equal element by element. -/
  def TVal.deepEq : TVal → TVal → Bool
    | .bool a, .bool b => a == b
    | .int a, .int b => a == b
    | .str a, .str b => a == b
    | .null, .null => true
    | .emptyObject, .emptyObject => true
    | .record xs, .record ys => xs.length == ys.length && tfieldsIn xs ys
    | .seq xs, .seq ys => tlistEq xs ys
    | _, _ => false

  def tfieldsIn : List (String × TVal) → List (String × TVal) → Bool
    | [], _ => true
    | (k, v) :: rest, ys =>
      (match lookup ys k with
        | some w => v.deepEq w
        | none => false) && tfieldsIn rest ys

  def tlistEq : List TVal → List TVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => x.deepEq y && tlistEq xs ys
    | _, _ => false
end

/-- What TLA+ can compare: booleans, integers, strings, sets, functions (records) and sequences, and the model value `Null`, which
TLC compares with every value (equal only to itself). A set is never compared with a record. -/
inductive TKind where
  | bool | int | str | set | func | seq | nul
  deriving DecidableEq

def TVal.tkind : TVal → TKind
  | .bool _ => .bool
  | .int _ => .int
  | .str _ => .str
  | .null => .nul
  | .emptyObject => .set
  | .record _ => .func
  | .seq _ => .seq

/-- Two elements TLC can compare: of one kind, or one of them the model value `Null`, which it compares with every value (`<<Null>> = <<1>>` is
FALSE, observed with tla-ts). -/
def TVal.kindOk (a b : TVal) : Bool := a.tkind == b.tkind || a.tkind == .nul || b.tkind == .nul

mutual
  /-- Whether TLC can evaluate `=` of two values without refusing it, which it does where it must compare two elements of
  different kinds. Sequences of different lengths are unequal without looking at an element, and equal lengths are compared
  from the front until two elements differ (observed with tla-ts: `<<5>> = <<"b","c">>` is FALSE, `<<5>> = <<"b">>` is an
  error, and `<<5, 6>> = <<6, "b">>` is FALSE, as the 5 and the 6 differ before 6 meets "b"). A record is read conservatively: its fields
  must be comparable wherever both sides hold them. -/
  def TVal.compat : TVal → TVal → Bool
    | .seq xs, .seq ys => xs.length != ys.length || tlistCompat xs ys
    | .record xs, .record ys => tfieldsCompat xs ys
    | _, _ => true

  def tlistCompat : List TVal → List TVal → Bool
    | x :: xs, y :: ys => (x.kindOk y && x.compat y) && (!x.deepEq y || tlistCompat xs ys)
    | _, _ => true

  def tfieldsCompat : List (String × TVal) → List (String × TVal) → Bool
    | [], _ => true
    | (k, v) :: rest, ys =>
      (match lookup ys k with
        | some w => v.kindOk w && v.compat w
        | none => true) && tfieldsCompat rest ys
end

/-- `=` means something of two values of one kind of TLA+ that TLC can compare. -/
def TVal.same (a b : TVal) : Option Bool :=
  if a.tkind = b.tkind ∧ a.compat b = true then some (a.deepEq b)
  -- `Null` is equal to itself and to nothing else, whatever the other value is
  else if a.tkind = .nul ∨ b.tkind = .nul then some false
  else none

/-- `Rank[s]`: where the string stands in the module's table, defined only for a string the table holds. -/
def tagRank (U : List String) (s : String) : Option Nat := U.findIdx? (· == s)

/-- `=` and `#` mean something of two values of one kind. An order is between two integers, between the ranks `Rank[a]` and `Rank[b]` of
two strings (TLA+ orders integers only, so the module orders strings through the table of their code point order), or between two booleans,
which have no order: `<` and `>` are `FALSE` and `<=` and `>=` hold when they are equal. -/
def Op.tla (U : List String) : Op → TVal → TVal → Option Bool
  | .eq, a, b => a.same b
  | .ne, a, b => (a.same b).map (!·)
  | .lt, .int a, .int b => some (decide (a < b))
  | .le, .int a, .int b => some (decide (a ≤ b))
  | .gt, .int a, .int b => some (decide (a > b))
  | .ge, .int a, .int b => some (decide (a ≥ b))
  | .lt, .str a, .str b => do let i ← tagRank U a; let j ← tagRank U b; some (decide (i < j))
  | .le, .str a, .str b => do let i ← tagRank U a; let j ← tagRank U b; some (decide (i ≤ j))
  | .gt, .str a, .str b => do let i ← tagRank U a; let j ← tagRank U b; some (decide (i > j))
  | .ge, .str a, .str b => do let i ← tagRank U a; let j ← tagRank U b; some (decide (i ≥ j))
  | .lt, .bool _, .bool _ => some false
  | .le, .bool a, .bool b => some (a == b)
  | .gt, .bool _, .bool _ => some false
  | .ge, .bool a, .bool b => some (a == b)
  | _, _, _ => none

/-- `\\A` over the elements: defined when the body is defined at every element. -/
def tAll (f : TVal → Option Bool) : List TVal → Option Bool
  | [] => some true
  | x :: xs =>
    match f x, tAll f xs with
    | some a, some b => some (a && b)
    | _, _ => none

def tAny (f : TVal → Option Bool) : List TVal → Option Bool
  | [] => some false
  | x :: xs =>
    match f x, tAny f xs with
    | some a, some b => some (a || b)
    | _, _ => none

def TForm.eval (e : TEnv) : TForm → Option Bool
  | .cmp op l r => do
    let a ← l.eval e
    let b ← r.eval e
    op.tla e.table a b
  | .not r => (r.eval e).map (!·)
  | .and a b =>
    -- `/\` is evaluated left to right and stops at FALSE, as TLC and tla-ts do: the right side is not read then.
    match a.eval e with
    | some false => some false
    | some true => b.eval e
    | none => none
  | .or a b =>
    match a.eval e with
    | some true => some true
    | some false => b.eval e
    | none => none
  | .all of n each =>
    match of.eval e with
    | some (.seq xs) => tAll (fun x => each.eval (e.bind n x)) xs
    | _ => none
  | .any of n each =>
    match of.eval e with
    | some (.seq xs) => tAny (fun x => each.eval (e.bind n x)) xs
    | _ => none

def tMap (f : TVal → Option TVal) : List TVal → Option (List TVal)
  | [] => some []
  | x :: xs =>
    match f x, tMap f xs with
    | some a, some r => some (a :: r)
    | _, _ => none

def tFold (f : TVal → TVal → Option TVal) : TVal → List TVal → Option TVal
  | a, [] => some a
  | a, x :: xs =>
    match f a x with
    | some b => tFold f b xs
    | none => none

def TExpr.eval (e : TEnv) : TExpr → Option TVal
  | .term t => t.eval e
  | .ite c y n => do
    let b ← c.eval e
    if b then y.eval e else n.eval e
  | .letIn n t b =>
    match t.eval e with
    | some w => b.eval (e.bind n w)
    | none => none
  | .comprehension of n b =>
    match of.eval e with
    | some (.seq xs) => (tMap (fun x => b.eval (e.bind n x)) xs).map TVal.seq
    | _ => none
  | .fold of init a n b =>
    match of.eval e, init.eval e with
    | some (.seq xs), some w0 => tFold (fun acc x => b.eval ((e.bind a acc).bind n x)) w0 xs
    | _, _ => none
  | .arith op l r =>
    match l.eval e, r.eval e with
    | some (.int a), some (.int b) => if tlcInt (op.apply a b) then some (.int (op.apply a b)) else none
    | _, _ => none
  | .emptyRec => some .emptyObject
  | .recCons k x rest =>
    match x.eval e, rest.eval e with
    | some w, some .emptyObject => some (.record [(k, w)])
    | some w, some (.record fs) => if (lookup fs k).isNone then some (.record ((k, w) :: fs)) else none
    | _, _ => none

/-! ## The translation: `Compiler` in `src/tla.ts` -/

def Term.translate : Term → TTerm
  | .lit v => .lit v.enc
  | .pos p => .access p
  | .linear parts c => .linear parts c
  | .length p => .length p

def Rule.translate : Rule → TForm
  | .cmp op l r => .cmp op l.translate r.translate
  | .not r => .not r.translate
  | .and a b => .and a.translate b.translate
  | .or a b => .or a.translate b.translate
  | .all of n each => .all of.translate n each.translate
  | .any of n each => .any of.translate n each.translate

def Expr.translate : Expr → TExpr
  | .term t => .term t.translate
  | .choose c y n => .ite c.translate y.translate n.translate
  | .bind n t b => .letIn n t.translate b.translate
  | .map of n b => .comprehension of.translate n b.translate
  | .fold of init a n b => .fold of.translate init.translate a n b.translate
  | .arith op l r => .arith op l.translate r.translate
  | .emptyRec => .emptyRec
  | .recCons k x rest => .recCons k x.translate rest.translate

/-! ## What the schemas promise -/

/-- The kind each field of the state and of the command has. -/
abbrev Schema := Pos → Option Ty

/-- Every field the schema names is there, with the kind it names. -/
def Env.Typed (Γ : Schema) (e : Env) : Prop :=
  ∀ p t, Γ p = some t → ∃ v, e.read p = some v ∧ v.ty = t

/-- The kind each element of the array a field holds has. The schema above names only the kind of a field (`arr`), so the elements of an
array, which a quantifier or a `map` ranges over, are named here. A name bound by a quantifier, a `bind` or a `map` is a field of its own
(`Root.local`), of the kind of the value it is bound to. -/
abbrev Elems := Pos → Option Ty

/-- No array is named: what the schemas of a machine give. -/
def noElems : Elems := fun _ => none

/-- The array the field holds has elements of the kind the schema names. -/
def Env.ElemTyped (El : Elems) (e : Env) : Prop :=
  ∀ p t, El p = some t → ∃ xs, e.read p = some (.arr xs) ∧ ∀ x ∈ xs, x.ty = t

theorem Env.elemTyped_none (e : Env) : e.ElemTyped noElems := by
  intro p t h; simp [noElems] at h

/-- The schema inside the body of a quantifier, a `bind` or a `map` that names `n` for a value of kind `t`: the name is a field of that
kind, read as a whole (a path into it names nothing, since the schema gives no shape to a record or an array it holds), and a name of
an enclosing body that `n` shadows is no longer there. -/
def Schema.bound (Γ : Schema) (n : String) (t : Ty) : Schema :=
  fun p => if p.root = .local n then (if p.path = [] then some t else none) else Γ p

/-- The arrays inside such a body: none of the names bound there holds an array whose elements are named, and an array of an enclosing
body that `n` shadows is no longer there. -/
def Elems.bound (El : Elems) (n : String) : Elems :=
  fun p => if p.root = .local n then none else El p

/-- The elements of the array a term reads, which only a field names. -/
def Term.elem (El : Elems) : Term → Option Ty
  | .pos p => El p
  | _ => none

def Term.ty (Γ : Schema) : Term → Option Ty
  | .lit v => some v.ty
  | .pos p => Γ p
  | .linear parts _ => if parts.all (fun p => Γ p.pos == some .int) then some .int else none
  | .length p => if Γ p == some .arr then some .int else none

/-- What TypeScript and TLC both finish. A linear term is evaluated in TLA+ left to right in 32 bits, and `readLinear` in `src/rule.ts` throws
on a total past the safe integers, so what the typing says is only a promise where the sum is also within range: `Term.fits` is that
condition on one linear term (the constant and every coefficient and partial sum within 32 bits, which keeps an integer total inside what a
number holds exactly). A state whose sum is out of that range is one TLC refuses (the report is `undetermined`); TypeScript computes the sum
exactly up to the safe integers and throws only past them (`readLinear`), so no agreement is claimed there, since the model of TLA+ has no value. -/
def Term.fits (e : Env) : Term → Prop
  | .linear parts c => (tlinear e.enc parts c).isSome = true
  | _ => True

/-- A string an order compares stands in the module's table of strings (`Rank`): the translator writes the table from the schemas and
the constants of the machine, so a state or command of the machine holds only strings it has. -/
def Term.ranked (e : Env) (t : Term) : Prop := ∀ s, t.ts e = some (.tag s) → s ∈ e.table

/-- `Term.fits` of every term the rule reads, including the right side of an `and` or `or` that a short circuit would not evaluate. This is
conservative: it asks more than what is evaluated, so a result stated under it holds for fewer states than the model defines, and
never claims anything where a term is out of range. -/
def Rule.fits : Env → Rule → Prop
  | e, .cmp op l r => l.fits e ∧ r.fits e ∧ ((op ≠ .eq ∧ op ≠ .ne) → l.ranked e ∧ r.ranked e)
  | e, .not r => r.fits e
  | e, .and a b => a.fits e ∧ b.fits e
  | e, .or a b => a.fits e ∧ b.fits e
  | e, .all of n each =>
    match of.ts e with
    | some (.arr xs) => ∀ x ∈ xs, each.fits (e.bind n x)
    | _ => True
  | e, .any of n each =>
    match of.ts e with
    | some (.arr xs) => ∀ x ∈ xs, each.fits (e.bind n x)
    | _ => True

/-- What a fold's step must satisfy at each element, with the accumulator the steps before it left: the step's own, then those of the rest. -/
def foldFits (fits : Val → Val → Prop) (step : Val → Val → Option Val) : Val → List Val → Prop
  | _, [] => True
  | a, x :: xs =>
    fits a x ∧
      match step a x with
      | some b => foldFits fits step b xs
      | none => True

/-- The same for an expression: the terms it reads, the bodies of `bind` and `map` at the value and at each element, and the operands and the result of an
arithmetic, which TLC refuses past 32 bits where TypeScript still computes it up to the safe integers. -/
def Expr.fits : Env → Expr → Prop
  | e, .term t => t.fits e
  | e, .choose c y n => c.fits e ∧ y.fits e ∧ n.fits e
  | e, .bind n t b =>
    t.fits e ∧
      match t.ts e with
      | some v => b.fits (e.bind n v)
      | none => True
  | e, .map of n b =>
    match of.ts e with
    | some (.arr xs) => ∀ x ∈ xs, b.fits (e.bind n x)
    | _ => True
  | e, .fold of init a n b =>
    init.fits e ∧
      match of.ts e, init.ts e with
      | some (.arr xs), some v0 =>
        foldFits (fun acc x => b.fits ((e.bind a acc).bind n x)) (fun acc x => b.ts ((e.bind a acc).bind n x)) v0 xs
      | _, _ => True
  | e, .arith op l r =>
    l.fits e ∧ r.fits e ∧
      match l.ts e, r.ts e with
      | some (.int a), some (.int b) => tlcInt a = true ∧ tlcInt b = true ∧ tlcInt (op.apply a b) = true
      | _, _ => True
  | _, .emptyRec => True
  | e, .recCons _ x rest => x.fits e ∧ rest.fits e

/-- A rule `Compiler.rule` accepts: an order is between integers, between strings (through the table `Rank`) or between booleans (`comparable`), an equality between two
values of one kind that is not a record (a record and the empty object `{{}}` cannot be compared in TLA+) nor an array (TLC
refuses two sequences whose elements it must compare and the schema here does not say what the elements are), or an equality of which
one side is null (the model value `Null` is compared with every value, a sequence and a record included), and every side is typed. -/
def Rule.okIn : Schema → Elems → Rule → Bool
  | Γ, _, .cmp op l r =>
    match op with
    | .eq | .ne =>
      match l.ty Γ, r.ty Γ with
      | some a, some b => (a == b && a != .obj && a != .arr) || a == .null || b == .null
      | _, _ => false
    | _ =>
      match l.ty Γ, r.ty Γ with
      | some a, some b => a == b && (a == .int || a == .tag || a == .bool)
      | _, _ => false
  | Γ, El, .not r => r.okIn Γ El
  | Γ, El, .and a b => a.okIn Γ El && b.okIn Γ El
  | Γ, El, .or a b => a.okIn Γ El && b.okIn Γ El
  -- A quantifier ranges over the array a field holds, of elements of the kind `El` names, and its body is read with the element a field.
  | Γ, El, .all of n each =>
    match of.elem El with
    | some t => each.okIn (Γ.bound n t) (El.bound n)
    | none => false
  | Γ, El, .any of n each =>
    match of.elem El with
    | some t => each.okIn (Γ.bound n t) (El.bound n)
    | none => false

/-- What a machine's schemas give: no array whose elements are named, so no quantifier. -/
def Rule.ok (Γ : Schema) (r : Rule) : Bool := r.okIn Γ noElems

/-- An object written with expressions as its values, as `Compiler.value` writes one as a record literal: the fields chained to `emptyRec`.
Another expression in the place of `rest` would be a record spliced into another, which no text writes. -/
def Expr.isRec : Expr → Bool
  | .emptyRec => true
  | .recCons _ _ rest => rest.isRec
  | _ => false

/-- The names of the fields of such an object, in the order they are written. -/
def Expr.recNames : Expr → List String
  | .recCons k _ rest => k :: rest.recNames
  | _ => []

/-- Both branches of a choice have one kind. A `bind` is read with the kind of its value, `arith` is of two integers, and a `map` of an
array whose elements are named is an array. -/
def Expr.tyIn : Schema → Elems → Expr → Option Ty
  | Γ, _, .term t => t.ty Γ
  | Γ, El, .choose c y n =>
    if c.okIn Γ El then
      match y.tyIn Γ El, n.tyIn Γ El with
      | some a, some b => if a = b then some a else none
      | _, _ => none
    else none
  | Γ, El, .bind n t b =>
    match t.ty Γ with
    | some a => b.tyIn (Γ.bound n a) (El.bound n)
    | none => none
  | Γ, El, .map of n b =>
    match of.elem El with
    | some t =>
      match b.tyIn (Γ.bound n t) (El.bound n) with
      | some _ => some .arr
      | none => none
    | none => none
  -- The accumulator is an integer or a boolean and every step answers one of the same kind, so no step leaves what its schema takes.
  | Γ, El, .fold of init a n b =>
    match of.elem El, init.tyIn Γ El with
    | some t, some ta =>
      match b.tyIn ((Γ.bound a ta).bound n t) ((El.bound a).bound n) with
      | some tb => if tb = ta ∧ (ta = .int ∨ ta = .bool) then some ta else none
      | none => none
    | _, _ => none
  | Γ, El, .arith _ l r =>
    if l.tyIn Γ El = some .int ∧ r.tyIn Γ El = some .int then some .int else none
  -- An object has one kind, `obj`, whatever its fields hold; each field is typed, and no name is written twice (a name written twice has no value).
  | _, _, .emptyRec => some .obj
  | Γ, El, .recCons k x rest =>
    if rest.isRec && !rest.recNames.contains k then
      match x.tyIn Γ El, rest.tyIn Γ El with
      | some _, some .obj => some .obj
      | _, _ => none
    else none

def Expr.ty (Γ : Schema) (x : Expr) : Option Ty := x.tyIn Γ noElems

end ChiselTla
