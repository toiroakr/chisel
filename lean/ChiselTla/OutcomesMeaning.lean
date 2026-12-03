import ChiselTla.OutcomesText
import ChiselTla.OutcomesTree

/-!
# What the `Outcomes` tree means

`ODef.eval` is what TLC computes for the tree of `OutcomesTree.lean`: a set is the list of its members in the order of the text (a TLA+ set has none, so this
is stronger than TLC needs), an index outside `1..Len(r.effects)` is undefined, a field that is not there is undefined, and `IF` is lazy.
`eval_outcomesTree` proves that `outcomesTree`, the tree whose rendering `outcomesLines` is, evaluates to `byIndex` (`OutcomesText.lean`), and
`eval_outcomesTree_outcomesOf` that it evaluates to `outcomesOf`, the list of outcomes that the proofs of `Machine.lean`, `Run.lean` and
`ProveEffects.lean` read.
-/
namespace ChiselTla

/-- What `Step(s, c)` answers: `r.effects` (each with the state it leaves and the one it leaves on failure) where the command declares effects,
`r.state` where it does not, and `r.commands`. -/
structure Ans (α : Type) where
  effects : Option (List (α × Option α))
  state : Option α
  commands : List α

/-- What the names of the definition are bound to: the state `s`, the answer `r`, and the index `i` of the comprehension being read. -/
structure OEnv (α : Type) where
  s : α
  r : Ans α
  i : Int

variable {α : Type}

def OAtom.eval (e : OEnv α) : OAtom → Option Int
  | .iv => some e.i
  | .len => e.r.effects.map fun ds => (ds.length : Int)
  | .num n => some n

def OIx.eval (e : OEnv α) : OIx → Option Int
  | .atom a => a.eval e
  | .sub a b =>
    match a.eval e, b.eval e with
    | some x, some y => some (x - y)
    | _, _ => none

/-- `r.effects[k]`: defined for `k` in `1..Len(r.effects)`. -/
def OEnv.effAt (e : OEnv α) (k : Int) : Option (α × Option α) :=
  match e.r.effects with
  | some ds => if 1 ≤ k ∧ k ≤ ds.length then ds[(k - 1).toNat]? else none
  | none => none

def OCond.eval (e : OEnv α) : OCond → Option Bool
  | .eq a b =>
    match a.eval e, b.eval e with
    | some x, some y => some (decide (x = y))
    | _, _ => none
  | .hasFailure ix =>
    match ix.eval e with
    | some k => (e.effAt k).map fun d => d.2.isSome
    | none => none

def OState.eval (e : OEnv α) : OState → Option α
  | .s => some e.s
  | .rState => e.r.state
  | .state ix =>
    match ix.eval e with
    | some k => (e.effAt k).map Prod.fst
    | none => none
  | .failure ix =>
    match ix.eval e with
    | some k => (e.effAt k).bind Prod.snd
    | none => none
  | .paren c y n =>
    match c.eval e with
    | some true => y.eval e
    | some false => n.eval e
    | none => none

def OValue.eval (e : OEnv α) : OValue → Option α
  | .plain v => v.eval e
  | .bare c y n => (OState.paren c y n).eval e

def OCmds.eval (e : OEnv α) : OCmds → List α
  | .fromR => e.r.commands
  | .empty => []

def ORec.eval (e : OEnv α) (r : ORec) : Option (Outcome α) :=
  match r.state.eval e with
  | some st => some ⟨st, r.commands.eval e, r.stopped, r.died⟩
  | none => none

/-- `a..b`: empty where `b < a`. -/
def intRange (a b : Int) : List Int := idxFrom a (b + 1 - a).toNat

def ORange.eval (e : OEnv α) : ORange → Option (List Int)
  | .dots a b =>
    match a.eval e, b.eval e with
    | some x, some y => some (intRange x y)
    | _, _ => none
  | .unless c a b =>
    match c.eval e with
    | some true => some []
    | some false =>
      match a.eval e, b.eval e with
      | some x, some y => some (intRange x y)
      | _, _ => none
    | none => none

/-- `{f(k) : k \in ks}` in the order of `ks`, undefined where one member is. -/
def omap {β : Type} (f : Int → Option β) : List Int → Option (List β)
  | [] => some []
  | k :: ks =>
    match f k, omap f ks with
    | some a, some r => some (a :: r)
    | _, _ => none

def OSet.eval (e : OEnv α) : OSet → Option (List (Outcome α))
  | .single r => (r.eval e).map fun o => [o]
  | .comp r g =>
    match g.eval e with
    | some ks => omap (fun k => r.eval { e with i := k }) ks
    | none => none

def evalUnion (e : OEnv α) : List OSet → Option (List (Outcome α))
  | [] => some []
  | x :: xs =>
    match x.eval e, evalUnion e xs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- `LET r == Step(s, c) IN IF "effects" \in DOMAIN r THEN first \cup more ELSE alt` -/
def ODef.eval (d : ODef) (s : α) (r : Ans α) : Option (List (Outcome α)) :=
  let e : OEnv α := ⟨s, r, 0⟩
  match r.effects with
  | some _ => evalUnion e (d.first :: d.more)
  | none => d.alt.eval e

/-! ## The tree is `byIndex` -/

theorem omap_eq {β : Type} (f : Int → Option β) (g : Int → β) :
    ∀ ks : List Int, (∀ k ∈ ks, f k = some (g k)) → omap f ks = some (ks.map g)
  | [], _ => rfl
  | k :: ks, h => by
    have h1 := h k (by simp)
    have h2 := omap_eq f g ks (fun x hx => h x (by simp [hx]))
    simp [omap, h1, h2]

theorem idxFrom_eq (a : Int) (n : Nat) : idxFrom a n = (List.range n).map fun (j : Nat) => a + (j : Int) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [idxFrom, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_def]
      omega

theorem effAt_in (s : α) (ds : List (α × Option α)) (st : Option α) (em : List α) (i k : Int) (h1 : 1 ≤ k) (h2 : k ≤ ds.length) :
    OEnv.effAt ⟨s, ⟨some ds, st, em⟩, i⟩ k = ds[(k - 1).toNat]? := by
  simp [OEnv.effAt, h1, h2]

theorem rec_all (s : α) (ds : List (α × Option α)) (st : Option α) (em : List α) :
    ORec.eval ⟨s, ⟨some ds, st, em⟩, 0⟩ stateAll =
      some ⟨if ds.length = 0 then s else effState s ds ds.length, em, false, false⟩ := by
  by_cases h : ds.length = 0
  · simp [stateAll, ORec.eval, OValue.eval, OState.eval, OCond.eval, OIx.eval, OAtom.eval, OCmds.eval, h]
  · have h1 : (1 : Int) ≤ ds.length := by omega
    have e1 := effAt_in s ds st em 0 ds.length h1 (Int.le_refl _)
    have h3 : ds.length - 1 < ds.length := by omega
    have e2 : ((ds.length : Int) - 1).toNat = ds.length - 1 := by omega
    rw [e2] at e1
    simp [stateAll, ORec.eval, OValue.eval, OState.eval, OCond.eval, OIx.eval, OAtom.eval, OCmds.eval, h, e1,
      List.getElem?_eq_getElem h3, effState]

theorem rec_fail (s : α) (ds : List (α × Option α)) (st : Option α) (em : List α) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ ds.length) :
    ORec.eval ⟨s, ⟨some ds, st, em⟩, k⟩ stateFail = some ⟨failureAt s ds k.toNat, [], true, false⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, ds[(k - 1).toNat]? = some d := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a, fl⟩ := d
  have e1 : OEnv.effAt ⟨s, ⟨some ds, st, em⟩, k⟩ k = some (a, fl) := by rw [effAt_in _ _ _ _ _ _ h1 h2, hd]
  have hd' : ds[k.toNat - 1]? = some (a, fl) := by rw [← hd]; congr 1; omega
  by_cases h0 : k = 1
  · have hk : k.toNat = 1 := by omega
    have hdec : decide (k = 1) = true := by simp [h0]
    have hd0 : ds[0]? = some (a, fl) := by rw [← hd']; congr 1; omega
    cases fl <;>
      simp [stateFail, ORec.eval, OValue.eval, OState.eval, OCond.eval, OIx.eval, OAtom.eval, OCmds.eval, e1, failureAt, hd', hdec, hk, hd0]
  · obtain ⟨d2, hd2⟩ : ∃ d, ds[k.toNat - 2]? = some d := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨a2, fl2⟩ := d2
    have e4 : (k - 1 - 1).toNat = k.toNat - 2 := by omega
    have e3 : OEnv.effAt ⟨s, ⟨some ds, st, em⟩, k⟩ (k - 1) = some (a2, fl2) := by
      rw [effAt_in _ _ _ _ _ _ (by omega) (by omega), e4, hd2]
    have hk1 : k.toNat ≠ 1 := by omega
    have hk0 : k.toNat - 1 ≠ 0 := by omega
    have hk2 : k.toNat - 1 - 1 = k.toNat - 2 := by omega
    cases fl <;>
      simp [stateFail, ORec.eval, OValue.eval, OState.eval, OCond.eval, OIx.eval, OAtom.eval, OCmds.eval, e1, failureAt, hd', h0, hk1,
        e3, effState, hk0, hk2, hd2]

theorem rec_die (s : α) (ds : List (α × Option α)) (st : Option α) (em : List α) (i : Nat) (hi : i ≤ ds.length) :
    ORec.eval ⟨s, ⟨some ds, st, em⟩, (i : Int)⟩ stateDie = some ⟨deathAt s ds i, [], true, true⟩ := by
  by_cases h0 : i = 0
  · subst h0
    simp [stateDie, ORec.eval, OValue.eval, OState.eval, OCond.eval, OIx.eval, OAtom.eval, OCmds.eval, deathAt]
  · have e1 := effAt_in s ds st em (i : Int) (i : Int) (by omega) (by omega)
    have e2 : ((i : Int) - 1).toNat = i - 1 := by omega
    rw [e2] at e1
    have hg : ds[i - 1]? = some ds[i - 1] := List.getElem?_eq_getElem (by omega)
    simp [stateDie, ORec.eval, OValue.eval, OState.eval, OCond.eval, OIx.eval, OAtom.eval, OCmds.eval, deathAt, effState, h0, e1, hg]

theorem eval_outcomesTree (crashes : Bool) (s : α) (ds : List (α × Option α)) (st : Option α) (em : List α) :
    (outcomesTree crashes).eval s ⟨some ds, st, em⟩ = some (byIndex crashes s ds em) := by
  have hall := rec_all s ds st em
  have hfail : omap (fun k => ORec.eval ⟨s, ⟨some ds, st, em⟩, k⟩ stateFail) (idxFrom 1 ds.length) =
      some ((List.range ds.length).map fun j => (⟨failureAt s ds (j + 1), [], true, false⟩ : Outcome α)) := by
    rw [idxFrom_eq]
    have := omap_eq (fun k => ORec.eval ⟨s, ⟨some ds, st, em⟩, k⟩ stateFail)
      (fun k => (⟨failureAt s ds (k.toNat), [], true, false⟩ : Outcome α))
      ((List.range ds.length).map fun (j : Nat) => (1 : Int) + (j : Int)) (by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
        have hj' := List.mem_range.mp hj
        have := rec_fail s ds st em ((1 : Int) + (j : Int)) (by omega) (by omega)
        rw [this])
    rw [this]
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    have : ((1 : Int) + (j : Int)).toNat = j + 1 := by omega
    simp [this]
  have hdie : omap (fun k => ORec.eval ⟨s, ⟨some ds, st, em⟩, k⟩ stateDie) (idxFrom 0 (ds.length + 1)) =
      some ((List.range (ds.length + 1)).map fun i => (⟨deathAt s ds i, [], true, true⟩ : Outcome α)) := by
    rw [idxFrom_eq]
    have := omap_eq (fun k => ORec.eval ⟨s, ⟨some ds, st, em⟩, k⟩ stateDie)
      (fun k => (⟨deathAt s ds (k.toNat), [], true, true⟩ : Outcome α))
      ((List.range (ds.length + 1)).map fun (j : Nat) => (0 : Int) + (j : Int)) (by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
        have hj' := List.mem_range.mp hj
        have e : (0 : Int) + (j : Int) = (j : Int) := by omega
        have := rec_die s ds st em j (by omega)
        rw [e, this]
        simp)
    rw [this]
    simp only [List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    have : ((0 : Int) + (j : Int)).toNat = j := by omega
    simp
  cases crashes
  · simp [outcomesTree, ODef.eval, evalUnion, OSet.eval, ORange.eval, OIx.eval, OAtom.eval, intRange, hall, hfail, byIndex]
  · by_cases h : ds.length = 0
    · have hnil : ds = [] := List.length_eq_zero_iff.mp h
      subst hnil
      simp [outcomesTree, ODef.eval, evalUnion, OSet.eval, ORange.eval, OCond.eval, OIx.eval, OAtom.eval, intRange, hall, omap, idxFrom,
        byIndex]
    · simp [outcomesTree, ODef.eval, evalUnion, OSet.eval, ORange.eval, OCond.eval, OIx.eval, OAtom.eval, intRange, hall, hfail, hdie, byIndex, h]

theorem eval_outcomesTree_plain (crashes : Bool) (s t : α) (em : List α) :
    (outcomesTree crashes).eval s ⟨none, some t, em⟩ = some [⟨t, em, false, false⟩] := by
  simp [outcomesTree, ODef.eval, OSet.eval, ORec.eval, OValue.eval, OState.eval, OCmds.eval]

/-- The tree evaluates to the outcomes `outcomesOf` lists, which the proofs of `Machine.lean`, `Run.lean` and `ProveEffects.lean` read. -/
theorem eval_outcomesTree_outcomesOf (crashes : Bool) (s : α) (ds : List (α × Option α)) (st : Option α) (em : List α) :
    (outcomesTree crashes).eval s ⟨some ds, st, em⟩ = some (outcomesOf crashes s ds em) := by
  rw [eval_outcomesTree, outcomesOf_byIndex]

end ChiselTla
