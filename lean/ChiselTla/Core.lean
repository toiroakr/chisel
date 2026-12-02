/-!
# The core of the TLA+ translation of a chisel machine

What is modelled, and what is not.

* The source side is the part of chisel that `src/rule.ts` (`holds`, `compares`, `ordering`) and
  `src/model.ts` (`interpret` of a `choose`) evaluate, written the way those functions are written,
  including their quirks: a comparison with an absent side holds, and values of different kinds have no order.
* The target side is TLA+ as mathematics: a record access of a field that is not there, and an ordering
  of values that are not integers, mean nothing. TLC refuses more than that (integers past 32 bits, and
  comparisons of different kinds), and a refusal is the safe side, so it is not modelled here.
* `translate*` is `Compiler.rule` / `Compiler.value` / `Compiler.term` in `src/tla.ts`, on syntax trees.
  Printing those trees as the text tla-ts reads is not covered.
* Values are flat records of booleans, integers and enum tags. Nested records, sums, arrays, null, `bind`,
  `map`, `all`/`any` and effects are the next steps.
-/
namespace ChiselTla

/-- A value a machine holds. -/
inductive Scalar where
  | bool (b : Bool)
  | int (n : Int)
  | tag (s : String)
  deriving DecidableEq, Repr

/-- The kinds a schema gives a field. -/
inductive Ty where
  | bool | int | tag
  deriving DecidableEq, Repr

def Scalar.ty : Scalar → Ty
  | .bool _ => .bool
  | .int _ => .int
  | .tag _ => .tag

/-- A machine reads the state it updates and the command it is given. -/
inductive Root where
  | state | command
  deriving DecidableEq, Repr

structure Pos where
  root : Root
  field : String
  deriving DecidableEq, Repr

/-- One part of a linear term: a field weighed by a whole number. -/
structure Part where
  coef : Int
  pos : Pos
  deriving Repr

inductive Term where
  | lit (v : Scalar)
  | pos (p : Pos)
  /-- `$.a.$plus($.b)`: the parts weighed by whole numbers plus a constant (`LinearTermData` in `src/rule.ts`). -/
  | linear (parts : List Part) (const : Int)
  deriving Repr

inductive Op where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

inductive Rule where
  | cmp (op : Op) (l r : Term)
  | not (r : Rule)
  | and (a b : Rule)
  | or (a b : Rule)
  deriving Repr

inductive Expr where
  | term (t : Term)
  | choose (c : Rule) (yes no : Expr)
  deriving Repr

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

/-- A state and a command, as TypeScript holds them. -/
structure Env where
  state : List (String × Scalar)
  command : List (String × Scalar)

def Env.read (e : Env) : Pos → Option Scalar
  | ⟨.state, f⟩ => lookup e.state f
  | ⟨.command, f⟩ => lookup e.command f

/-! ## The source: what `src/rule.ts` and `src/model.ts` compute -/

/-- The sum of the parts; absent where a part is absent, and where it is not an integer. -/
def sumParts (e : Env) : List Part → Option Int
  | [] => some 0
  | p :: rest =>
    match e.read p.pos, sumParts e rest with
    | some (.int n), some m => some (p.coef * n + m)
    | _, _ => none

def Term.ts (e : Env) : Term → Option Scalar
  | .lit v => some v
  | .pos p => e.read p
  | .linear parts c => (sumParts e parts).map (fun n => .int (n + c))

/-- `ordering` in `src/rule.ts`: a number for two integers, equal or `NaN` for two booleans, `NaN` between kinds. -/
def ordering : Scalar → Scalar → Option Int
  | .int a, .int b => some (a - b)
  | .bool a, .bool b => if a = b then some 0 else none
  | .tag a, .tag b => if a = b then some 0 else some 1
  | _, _ => none

/-- `compares` once both sides are there; `none` is `NaN`, which no order operator holds of. -/
def Op.ts : Op → Option Int → Bool
  | .lt, o => o.any (· < 0)
  | .le, o => o.any (· ≤ 0)
  | .gt, o => o.any (· > 0)
  | .ge, o => o.any (· ≥ 0)
  | .eq, o => decide (o = some 0)
  | .ne, o => !decide (o = some 0)

def Rule.ts (e : Env) : Rule → Bool
  | .cmp op l r =>
    match l.ts e, r.ts e with
    -- "where either side is absent it holds"
    | some a, some b => op.ts (ordering a b)
    | _, _ => true
  | .not r => !r.ts e
  | .and a b => a.ts e && b.ts e
  | .or a b => a.ts e || b.ts e

def Expr.ts (e : Env) : Expr → Option Scalar
  | .term t => t.ts e
  | .choose c y n => if c.ts e then y.ts e else n.ts e

/-! ## The target: TLA+ -/

inductive TVal where
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  deriving DecidableEq, Repr

def Scalar.enc : Scalar → TVal
  | .bool b => .bool b
  | .int n => .int n
  | .tag s => .str s

structure TEnv where
  state : List (String × TVal)
  command : List (String × TVal)

def Env.enc (e : Env) : TEnv where
  state := e.state.map (fun p => (p.1, p.2.enc))
  command := e.command.map (fun p => (p.1, p.2.enc))

def TEnv.read (e : TEnv) : Pos → Option TVal
  | ⟨.state, f⟩ => lookup e.state f
  | ⟨.command, f⟩ => lookup e.command f

inductive TTerm where
  | lit (v : TVal)
  | access (p : Pos)
  /-- `(2 * s.a + c.b + 3)`: `Compiler.term` in `src/tla.ts`. -/
  | linear (parts : List Part) (const : Int)

inductive TForm where
  | cmp (op : Op) (l r : TTerm)
  | not (r : TForm)
  | and (a b : TForm)
  | or (a b : TForm)

inductive TExpr where
  | term (t : TTerm)
  | ite (c : TForm) (yes no : TExpr)

/-- `+` and `*` of TLA+ are defined on integers only. -/
def tsumParts (e : TEnv) : List Part → Option Int
  | [] => some 0
  | p :: rest =>
    match e.read p.pos, tsumParts e rest with
    | some (.int n), some m => some (p.coef * n + m)
    | _, _ => none

def TTerm.eval (e : TEnv) : TTerm → Option TVal
  | .lit v => some v
  | .access p => e.read p
  | .linear parts c => (tsumParts e parts).map (fun n => .int (n + c))

/-- `=` and `#` hold of any two values; an order holds of two integers and means nothing else. -/
def Op.tla : Op → TVal → TVal → Option Bool
  | .eq, a, b => some (decide (a = b))
  | .ne, a, b => some (!decide (a = b))
  | .lt, .int a, .int b => some (decide (a < b))
  | .le, .int a, .int b => some (decide (a ≤ b))
  | .gt, .int a, .int b => some (decide (a > b))
  | .ge, .int a, .int b => some (decide (a ≥ b))
  | _, _, _ => none

def TForm.eval (e : TEnv) : TForm → Option Bool
  | .cmp op l r => do
    let a ← l.eval e
    let b ← r.eval e
    op.tla a b
  | .not r => (r.eval e).map (!·)
  | .and a b => do
    let x ← a.eval e
    let y ← b.eval e
    pure (x && y)
  | .or a b => do
    let x ← a.eval e
    let y ← b.eval e
    pure (x || y)

def TExpr.eval (e : TEnv) : TExpr → Option TVal
  | .term t => t.eval e
  | .ite c y n => do
    let b ← c.eval e
    if b then y.eval e else n.eval e

/-! ## The translation: `Compiler` in `src/tla.ts` -/

def Term.translate : Term → TTerm
  | .lit v => .lit v.enc
  | .pos p => .access p
  | .linear parts c => .linear parts c

def Rule.translate : Rule → TForm
  | .cmp op l r => .cmp op l.translate r.translate
  | .not r => .not r.translate
  | .and a b => .and a.translate b.translate
  | .or a b => .or a.translate b.translate

def Expr.translate : Expr → TExpr
  | .term t => .term t.translate
  | .choose c y n => .ite c.translate y.translate n.translate

/-! ## What the schemas promise -/

/-- The kind each field of the state and of the command has. -/
abbrev Schema := Pos → Option Ty

/-- Every field the schema names is there, with the kind it names. -/
def Env.Typed (Γ : Schema) (e : Env) : Prop :=
  ∀ p t, Γ p = some t → ∃ s, e.read p = some s ∧ s.ty = t

def Term.ty (Γ : Schema) : Term → Option Ty
  | .lit v => some v.ty
  | .pos p => Γ p
  | .linear parts _ => if parts.all (fun p => Γ p.pos == some .int) then some .int else none

/-- A rule `Compiler.rule` accepts: an order is between integers only (`comparable`), and every side is typed. -/
def Rule.ok (Γ : Schema) : Rule → Bool
  | .cmp op l r =>
    match op with
    | .eq | .ne => (l.ty Γ).isSome && (r.ty Γ).isSome
    | _ => l.ty Γ == some .int && r.ty Γ == some .int
  | .not r => r.ok Γ
  | .and a b => a.ok Γ && b.ok Γ
  | .or a b => a.ok Γ && b.ok Γ

/-- Both branches of a choice have one kind. -/
def Expr.ty (Γ : Schema) : Expr → Option Ty
  | .term t => t.ty Γ
  | .choose c y n =>
    if c.ok Γ then
      match y.ty Γ, n.ty Γ with
      | some a, some b => if a = b then some a else none
      | _, _ => none
    else none

end ChiselTla
