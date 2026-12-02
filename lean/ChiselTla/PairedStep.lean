import ChiselTla.Sound
import ChiselTla.Paired
import ChiselTla.Interleave

/-!
# A paired transition on two states

`Paired.lean` compares the pairing of two arrays. Here the arrays are the ones a path names in two states, and the clause is the
one `Trans_i` holds: the states are the same, or the paired formula holds.
-/

namespace ChiselTla

/-- `each: { path, by }` with the rule: the rule reads `before` and `after`, the two elements of one key. -/
structure PairedRule where
  rule : Rule
  path : List String
  key : String

structure TPairedRule where
  rule : TForm
  path : List String
  key : String

def PairedRule.translate (q : PairedRule) : TPairedRule := ⟨q.rule.translate, q.path, q.key⟩

/-- The scope a rule of a paired transition reads: the two elements as `before` and `after`. -/
def pairEnv (was is : Val) : Env := { state := [], command := [], locals := [("before", was), ("after", is)] }

def pairTEnv (was is : TVal) : TEnv := { state := [], command := [], locals := [("before", was), ("after", is)] }

theorem pairEnv_enc (was is : Val) : (pairEnv was is).enc = pairTEnv was.enc is.enc := rfl

/-- The elements the array at the path holds in a state; none where the state holds no array there. -/
def PairedRule.elements (q : PairedRule) (s : Rec) : List Val :=
  match (Val.obj s).get q.path with
  | some (.arr xs) => xs
  | _ => []

/-- `refusedBy` for a transition that pairs array elements: a step that leaves the state as it was is not held to it. -/
def PairedRule.ok (q : PairedRule) (p s : Rec) : Bool :=
  Val.deepEq (.obj p) (.obj s) ||
    pairedOk q.key (fun was is => q.rule.ts (pairEnv was is)) (q.elements p) (q.elements s)

/-- What TLC evaluates of the paired formula in the scope of `Trans_i`. -/
def TPairedRule.eval (q : TPairedRule) (e : TEnv) : Option Bool :=
  match e.read ⟨.local "before", q.path⟩, e.read ⟨.local "after", q.path⟩ with
  | some (.seq xs), some (.seq ys) => tPaired q.key (fun x y => q.rule.eval (pairTEnv x y)) xs ys
  | _, _ => none

/-- The clause of `Trans_i`: `previous = state \/ formula`. -/
def TPairedRule.clause (q : TPairedRule) (tp t : TRec) : Prop :=
  ∃ b, TVal.same (TVal.ofRec tp) (TVal.ofRec t) = some b ∧ (b = true ∨ q.eval (transEnvOf tp t) = some true)

/-- What the states and the rule must keep for the two to agree. -/
structure PairedRegular (q : PairedRule) (p s : Rec) (bs as : List Val) : Prop where
  before : (Val.obj p).get q.path = some (.arr bs)
  after : (Val.obj s).get q.path = some (.arr as)
  hasKeyBefore : ∀ x ∈ bs, (keyOf q.key x).isSome = true
  hasKeyAfter : ∀ x ∈ as, (keyOf q.key x).isSome = true
  keysBefore : KeysComparable q.key bs bs
  keysAfter : KeysComparable q.key as as
  keysAcross : KeysComparable q.key bs as
  scalarBefore : ∀ x ∈ bs, Scalar (keyVal q.key x)
  scalarAfter : ∀ x ∈ as, Scalar (keyVal q.key x)
  elements : ∀ x ∈ bs, ∀ y ∈ as, x.tkind = y.tkind ∧ x.enc.compat y.enc = true
  defined : ∀ x ∈ bs, ∀ y ∈ as, ∃ b, q.rule.translate.eval (pairTEnv x.enc y.enc) = some b
  states : TVal.same (TVal.ofRec (encFields p)) (TVal.ofRec (encFields s)) = some (Val.deepEq (.obj p) (.obj s))

theorem paired_eval {q : PairedRule} {p s : Rec} {bs as : List Val} (h : PairedRegular q p s bs as) :
    q.translate.eval (transEnvOf (encFields p) (encFields s)) =
      some (pairedOk q.key (fun was is => q.rule.ts (pairEnv was is)) bs as) := by
  have hb : (TVal.ofRec (encFields p)).get q.path = some (.seq (bs.map Val.enc)) := by
    have := get_enc q.path (Val.obj p)
    rw [h.before] at this
    simp only [Option.map_some] at this
    rw [show (TVal.ofRec (encFields p)) = (Val.obj p).enc from rfl, ← this]
    simp [Val.enc, encList_eq]
  have ha : (TVal.ofRec (encFields s)).get q.path = some (.seq (as.map Val.enc)) := by
    have := get_enc q.path (Val.obj s)
    rw [h.after] at this
    simp only [Option.map_some] at this
    rw [show (TVal.ofRec (encFields s)) = (Val.obj s).enc from rfl, ← this]
    simp [Val.enc, encList_eq]
  simp only [PairedRule.translate, TPairedRule.eval, TEnv.read, transEnvOf, lookup, if_true, Option.bind_some, hb, ha]
  rw [if_neg (by decide)]
  simp only [lookup, if_true, Option.bind_some, hb, ha]
  exact tPaired_eq h.hasKeyBefore h.hasKeyAfter h.keysBefore h.keysAfter h.keysAcross h.scalarBefore h.scalarAfter
    h.elements (fun x hx y hy => by
      obtain ⟨b, hb⟩ := h.defined x hx y hy
      have hs := Rule.sound q.rule (pairEnv x y) (b := b) (by rw [pairEnv_enc]; exact hb)
      show q.rule.translate.eval (pairTEnv x.enc y.enc) = some (q.rule.ts (pairEnv x y))
      rw [hs]; exact hb)

theorem PairedRegular.ok_eq {q : PairedRule} {p s : Rec} {bs as : List Val} (h : PairedRegular q p s bs as) :
    q.ok p s = (Val.deepEq (.obj p) (.obj s) || pairedOk q.key (fun was is => q.rule.ts (pairEnv was is)) bs as) := by
  simp [PairedRule.ok, PairedRule.elements, h.before, h.after]

/-- `Trans_i` holds of a paired transition exactly when `refusedBy` accepts the step. -/
theorem paired_clause_iff {q : PairedRule} {p s : Rec} {bs as : List Val} (h : PairedRegular q p s bs as) :
    q.translate.clause (encFields p) (encFields s) ↔ q.ok p s = true := by
  rw [h.ok_eq]
  unfold TPairedRule.clause
  rw [paired_eval h, h.states]
  simp

/-- A step that changed the state and does not keep the formula is refused by `refusedBy`. -/
theorem paired_broken {q : PairedRule} {p s : Rec} {bs as : List Val} (h : PairedRegular q p s bs as)
    (hb : q.translate.eval (transEnvOf (encFields p) (encFields s)) = some false) :
    q.ok p s = false ∨ Val.deepEq (.obj p) (.obj s) = true := by
  rw [h.ok_eq]
  rw [paired_eval h] at hb
  have := Option.some.inj hb
  cases hd : Val.deepEq (.obj p) (.obj s) <;> simp [this]

end ChiselTla
