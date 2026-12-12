import ChiselTla.RoundTrip
import ChiselTla.Compile
import ChiselTla.Sound

/-!
# An indexed predicate in a goal or terminal line

The source visits elements. The emitted quantifier visits the indices 1 through
Len(xs). A defined short-circuit answer only needs the bodies that it read to
agree. In particular it need not assume total evaluation of the remaining tail.
-/
namespace ChiselTla

theorem indexed_predicate_sound {α : Type} (every : Bool) (xs : List α)
    (test : α → Bool) (atIndex : Int → Option Bool) (start : Int) {b : Bool}
    (body : ∀ (i : Nat) x a, xs[i]? = some x → atIndex (start + i) = some a → test x = a)
    (h : (if every then tAllI else tAnyI) atIndex (idxFrom start xs.length) = some b) :
    (if every then xs.all test else xs.any test) = b := by
  induction xs generalizing start with
  | nil => cases every <;> simpa [idxFrom, tAllI, tAnyI] using h
  | cons x xs ih =>
    have tail : ∀ (i : Nat) y a, xs[i]? = some y → atIndex (start + 1 + i) = some a → test y = a := by
      intro i y a hy ha
      apply body (i + 1) y a (by simpa using hy)
      rwa [show start + ↑(i + 1) = start + 1 + (i : Int) by omega]
    cases head : atIndex start with
    | none => cases every <;> simp [idxFrom, tAllI, tAnyI, head] at h
    | some a =>
      have hx := body 0 x a rfl (by simpa using head)
      have step := ih (start + 1) tail
      cases every <;> cases a <;>
        simp [idxFrom, tAllI, tAnyI, head, hx] at h step ⊢ <;>
        first | exact h | exact step h

namespace CounterPredicate

-- The two quantified predicates of the counter conformance module.
def tags : Term := .pos ⟨.state, ["tags"]⟩
def element : Term := .pos ⟨.local "#each0", []⟩
def limit : Term := .pos ⟨.state, ["n"]⟩

def spec (terminal : Bool) : Rule :=
  if terminal then .all tags "#each0" (.cmp .le element limit)
  else .not (.any tags "#each0" (.cmp .eq element (.lit (.int 1))))

def ast (terminal : Bool) : RuleN :=
  if terminal then .all tags "#each0" (.cmp .le element limit true)
  else .any tags "#each0" (.cmp .eq element (.lit (.int 1)) true)

def root : TX := .var (.root "state")
def body (terminal : Bool) (k : Nat) : TX :=
  let item := TX.proj root (.dot "tags" (.at (.var (.elem k)) .nil))
  let rhs := if terminal then TX.proj root (.dot "n" .nil) else TX.int 1
  .op (.cmp (if terminal then .le else .eq)) (.cons item (.cons rhs .nil))

def tree (terminal : Bool) (k : Nat) : TX :=
  .quant terminal (.elem k) (.proj root (.dot "tags" .nil)) (body terminal k)

theorem compiled (terminal : Bool) (k : Nat) :
    compRule ⟨"state", "command"⟩ [] (ast terminal) k = some (tree terminal k, k + 1) := by
  cases terminal <;> rfl

def state (n : Int) (xs : List Val) : Env :=
  { state := [("n", .int n), ("tags", .arr xs)], command := [] }

def vars (n : Int) (xs : List Val) : Vars :=
  [(.root "state", (Val.obj (state n xs).state).enc)]

def test (terminal : Bool) (n : Int) (x : Val) : Bool :=
  if terminal then Op.le.ts (ordering x (.int n)) (x.alike (.int n)) else x.alike (.int 1)

def atIndex (terminal : Bool) (k : Nat) (n : Int) (xs : List Val) (i : Int) : Option Bool :=
  tbool ((body terminal k).eval ((.elem k, .int i) :: vars n xs))

private theorem bool_map (v : Option Bool) : tbool (v.map TVal.bool) = v := by
  cases v <;> rfl

theorem item_sound (terminal : Bool) (k : Nat) (n : Int) (xs : List Val)
    (i : Nat) (x : Val) (a : Bool) (hi : xs[i]? = some x)
    (h : atIndex terminal k n xs (1 + i) = some a) : test terminal n x = a := by
  have lt : i < xs.length := (List.getElem?_eq_some_iff.mp hi).choose
  have bound : 1 ≤ 1 + (i : Int) ∧ 1 + (i : Int) ≤ xs.length := by omega
  have ix : (1 + (i : Int) - 1).toNat = i := by omega
  cases terminal <;>
    simp [atIndex, body, root, vars, state, TX.eval, TXs.eval, TXPosts.eval, Val.enc, encFields,
      TVal.ofRec, lookupV, lookup, encList_eq, bound, ix, hi, Sep.apply, bool_map] at h
  · apply same_sound x (.int 1)
    simpa [Op.plain, Val.enc] using h
  · apply Op.sound [] (by simp) .le x (.int n)
    simp only [Val.enc]
    generalize x.enc = y at h ⊢
    cases y <;> simp [Op.plain, Op.tla] at h ⊢ <;> exact h

theorem tree_sound (terminal : Bool) (k : Nat) (n : Int) (xs : List Val) {b : Bool}
    (h : tbool ((tree terminal k).eval (vars n xs)) = some b) :
    (if terminal then xs.all (test true n) else xs.any (test false n)) = b := by
  have sound := indexed_predicate_sound terminal xs (test terminal n) (atIndex terminal k n xs) 1
    (b := b) (item_sound terminal k n xs)
  cases terminal <;>
    apply sound <;>
    unfold atIndex <;>
    simpa [tree, root, vars, state, TX.eval, TXPosts.eval, lookupV, lookup, TVal.ofRec, Val.enc,
      encFields, encList_eq, bool_map] using h

/-- The goal is a negated existential, the terminal predicate a universal.
For either one, compiling, printing, parsing and evaluating a defined answer
recovers the source rule's answer for lists of any length. -/
theorem parsed_sound (terminal : Bool) (k : Nat) (n : Int) (xs : List Val)
    (t : TX) (next fuel : Nat) {b : Bool}
    (hc : compRule ⟨"state", "command"⟩ [] (ast terminal) k = some (t, next))
    (hf : (if terminal then t else TX.not t).size ≤ fuel)
    (h : tbool ((TX.parseWith fuel (if terminal then t else TX.not t).render).bind
      (fun parsed => parsed.eval (vars n xs))) = some b) :
    (spec terminal).ts (state n xs) = b := by
  rw [compiled] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
  have hw : (if terminal then tree terminal k else TX.not (tree terminal k)).wf = true := by
    cases terminal <;> rfl
  rw [parseWith_render _ hw fuel hf] at h
  cases terminal with
  | true => exact tree_sound true k n xs h
  | false =>
    change tbool ((TX.not (tree false k)).eval (vars n xs)) = some b at h
    rw [TX.eval] at h
    cases he : tbool ((tree false k).eval (vars n xs)) with
    | none => rw [he] at h; contradiction
    | some r =>
      have ht := tree_sound false k n xs he
      rw [he] at h
      change some (!r) = some b at h
      change (!xs.any (test false n)) = b
      rw [show xs.any (test false n) = r from ht]
      exact Option.some.inj h

end CounterPredicate
end ChiselTla
