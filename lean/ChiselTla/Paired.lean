import ChiselTla.Core
import ChiselTla.Equal

/-!
# Transitions that pair the elements of an array by a key

`Compiler.paired` of `src/tla.ts` writes, for `each: { path, by }` over an array, the elements of the states before and after
as `before[i]` and `after[j]`, requires the keys of each array to be distinct, and holds the transition to every pair of
elements with one key. `refusedBy` of `src/world.ts` pairs the same elements by looking the key up. This file defines both
and proves that they agree.
-/

namespace ChiselTla

/-! ## Quantifying over the positions of an array -/

/-- `\A i \in 1..n: f(i)`, written with 0-based positions. -/
def idxAll (f : Nat → Option Bool) : List Nat → Option Bool
  | [] => some true
  | i :: is =>
    match f i, idxAll f is with
    | some a, some b => some (a && b)
    | _, _ => none

theorem idxAll_some {f : Nat → Option Bool} {g : Nat → Bool} :
    ∀ {l : List Nat}, (∀ i ∈ l, f i = some (g i)) → idxAll f l = some (l.all g) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons i is ih =>
    intro h
    have h1 := h i (List.mem_cons_self ..)
    have h2 := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp [idxAll, h1, h2]

/-! ## The key of an element -/

/-- The key of an element, in TypeScript: the field it has. -/
def keyOf (key : String) : Val → Option Val
  | .obj fs => lookup fs key
  | _ => none

/-- The key of an element, in TLA+: `element.key`. -/
def tKey (key : String) (x : TVal) : Option TVal := x.get [key]

theorem tKey_enc (key : String) (x k : Val) (h : keyOf key x = some k) : tKey key x.enc = some k.enc := by
  cases x with
  | obj fs =>
    simp only [keyOf] at h
    cases fs with
    | nil => simp [lookup] at h
    | cons f fs' =>
      have hf : (Val.obj (f :: fs')).enc = TVal.record (encFields (f :: fs')) := by
        simp [Val.enc, ofRec_encFields_cons]
      rw [tKey, hf]
      simp only [TVal.get]
      rw [encFields_eq, lookup_map, h]
      rfl
  | _ => simp [keyOf] at h

/-! ## The source: `refusedBy` of `src/world.ts` -/

/-- The records at a field, each with what names it: the elements that have the key. -/
def keyed (key : String) (xs : List Val) : List (Val × Val) :=
  xs.filterMap (fun x => (keyOf key x).map (fun k => (k, x)))

/-- Two records with one key, which cannot be paired (`repeatedKey`): an earlier key `deepEqual` to a later one. -/
def repeatedKey : List (Val × Val) → Bool
  | [] => false
  | r :: rs => rs.any (fun q => Val.deepEq r.1 q.1) || repeatedKey rs

/-- Whether the step keeps a transition paired by `key`, once the two states differ: the keys of each array are distinct, and
every element that has a partner in the other array either did not change or keeps the rule. -/
def pairedOk (key : String) (keeps : Val → Val → Bool) (before after : List Val) : Bool :=
  !repeatedKey (keyed key before) && !repeatedKey (keyed key after) &&
    (keyed key before).all (fun r =>
      match (keyed key after).find? (fun q => Val.deepEq q.1 r.1) with
      | none => true
      | some q => Val.deepEq r.2 q.2 || keeps r.2 q.2)

/-- The key of an element that has one. -/
def keyVal (key : String) (x : Val) : Val := (keyOf key x).getD .null

theorem keyed_eq {key : String} :
    ∀ {xs : List Val}, (∀ x ∈ xs, (keyOf key x).isSome = true) →
      keyed key xs = xs.map (fun x => (keyVal key x, x)) := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    have hx := h x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hk : keyOf key x with
    | none => simp [hk] at hx
    | some k => simp [keyed, List.filterMap_cons, hk, keyVal] at hrest ⊢; exact hrest

theorem repeatedKey_map_false {key : String} (xs : List Val) :
    repeatedKey (xs.map (fun x => (keyVal key x, x))) = false ↔
      xs.Pairwise (fun a b => Val.deepEq (keyVal key a) (keyVal key b) = false) := by
  induction xs with
  | nil => simp [repeatedKey]
  | cons x rest ih =>
    simp only [List.map_cons, repeatedKey, Bool.or_eq_false_iff, List.pairwise_cons, ih, List.any_map,
      List.any_eq_false, Function.comp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun b hb => by simpa using h1 b hb, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun b hb => by simpa using h1 b hb, h2⟩

/-! ## TLA+: `Compiler.paired` of an array -/

/-- `(\A x, y \in 1..Len(c): x = y \/ c[x].key # c[y].key)`: the keys of an array are distinct. -/
def tUnique (key : String) (c : List TVal) : Option Bool :=
  idxAll (fun x => idxAll (fun y =>
    if x = y then some true else
      match (c[x]?).bind (tKey key), (c[y]?).bind (tKey key) with
      | some a, some b => (TVal.same a b).map (!·)
      | _, _ => none) (List.range c.length)) (List.range c.length)

/-- `\A i \in 1..Len(b): \A j \in 1..Len(a): b[i].key # a[j].key \/ b[i] = a[j] \/ rule`. -/
def tPairs (key : String) (rule : TVal → TVal → Option Bool) (bs as : List TVal) : Option Bool :=
  idxAll (fun i => idxAll (fun j =>
    match bs[i]?, as[j]? with
    | some x, some y =>
      match tKey key x, tKey key y with
      | some a, some b =>
        match TVal.same a b with
        | some false => some true
        | some true =>
          match TVal.same x y with
          | some true => some true
          | some false => rule x y
          | none => none
        | none => none
      | _, _ => none
    | _, _ => none) (List.range as.length)) (List.range bs.length)

/-- `Compiler.paired` over an array: both arrays have distinct keys, and every pair with one key keeps the rule. -/
def tPaired (key : String) (rule : TVal → TVal → Option Bool) (before after : List TVal) : Option Bool :=
  match tUnique key before, tUnique key after, tPairs key rule before after with
  | some u, some v, some p => some (u && v && p)
  | _, _, _ => none

/-! ## The two agree on a key that is a scalar -/

/-- A key that is neither an object nor an array: two such values are `deepEqual` the same either way round. -/
def Scalar : Val → Prop
  | .obj _ => False
  | .arr _ => False
  | _ => True

theorem deepEq_symm_scalar {a b : Val} (ha : Scalar a) (hb : Scalar b) : Val.deepEq a b = Val.deepEq b a := by
  cases a <;> cases b <;> simp_all [Scalar, Val.deepEq, Bool.beq_comm]

theorem pairwise_idx {α : Type} {R : α → α → Prop} {l : List α} (hs : ∀ a ∈ l, ∀ b ∈ l, R a b → R b a) :
    l.Pairwise R ↔ ∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j → R l[i] l[j] := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact h i j hi hj hlt
    · exact hs _ (List.getElem_mem hj) _ (List.getElem_mem hi) (h j i hj hi hgt)
  · intro h i j hi hj hlt
    exact h i j hi hj (Nat.ne_of_lt hlt)

/-- What the values of the keys must be for TLC to compare them: they are of one kind, and TLC can compare two of them. -/
def KeysComparable (key : String) (xs ys : List Val) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, (keyVal key x).tkind = (keyVal key y).tkind ∧ (keyVal key x).enc.compat (keyVal key y).enc = true

theorem same_keys {key : String} {xs ys : List Val} (h : KeysComparable key xs ys) {x y : Val} (hx : x ∈ xs) (hy : y ∈ ys) :
    TVal.same (keyVal key x).enc (keyVal key y).enc = some (Val.deepEq (keyVal key x) (keyVal key y)) := by
  rw [same_enc, if_pos (h x hx y hy)]

theorem tKey_val {key : String} {x : Val} (h : (keyOf key x).isSome = true) : tKey key x.enc = some (keyVal key x).enc := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  rw [tKey_enc key x k hk, keyVal, hk]
  rfl

theorem getElem?_map_enc_of (xs : List Val) (i : Nat) :
    (xs.map Val.enc)[i]? = (xs[i]?).map Val.enc := by
  simp [List.getElem?_map]

/-- The keys of an array are distinct in TLA+ exactly when `repeatedKey` finds none in TypeScript. -/
theorem tUnique_eq {key : String} {xs : List Val} (hk : ∀ x ∈ xs, (keyOf key x).isSome = true)
    (hc : KeysComparable key xs xs) (hsc : ∀ x ∈ xs, Scalar (keyVal key x)) :
    tUnique key (xs.map Val.enc) = some (!repeatedKey (keyed key xs)) := by
  have hlen : (xs.map Val.enc).length = xs.length := by simp
  unfold tUnique
  rw [hlen]
  -- the value of the body at two positions
  have hbody : ∀ i ∈ List.range xs.length, idxAll (fun y =>
      if i = y then some true else
        match ((xs.map Val.enc)[i]?).bind (tKey key), ((xs.map Val.enc)[y]?).bind (tKey key) with
        | some a, some b => (TVal.same a b).map (!·)
        | _, _ => none) (List.range xs.length) =
      some ((List.range xs.length).all (fun j =>
        decide (i = j) || !(Val.deepEq (keyVal key (xs.getD i .null)) (keyVal key (xs.getD j .null))))) := by
    intro i hi
    have hi' : i < xs.length := List.mem_range.mp hi
    apply idxAll_some
    intro j hj
    have hj' : j < xs.length := List.mem_range.mp hj
    have hxi : xs[i] ∈ xs := List.getElem_mem hi'
    have hxj : xs[j] ∈ xs := List.getElem_mem hj'
    rw [getElem?_map_enc_of, getElem?_map_enc_of, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
    simp only [Option.map_some, Option.bind_some]
    rw [tKey_val (hk _ hxi), tKey_val (hk _ hxj)]
    dsimp only
    rw [same_keys hc hxi hxj]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
  rw [idxAll_some hbody]
  congr 1
  have hs : ∀ a ∈ xs, ∀ b ∈ xs, (fun a b => Val.deepEq (keyVal key a) (keyVal key b) = false) a b →
      (fun a b => Val.deepEq (keyVal key a) (keyVal key b) = false) b a := by
    intro a ha b hb h
    show Val.deepEq (keyVal key b) (keyVal key a) = false
    have h : Val.deepEq (keyVal key a) (keyVal key b) = false := h
    rw [deepEq_symm_scalar (hsc b hb) (hsc a ha)]
    exact h
  rw [keyed_eq hk, Bool.eq_iff_iff, Bool.not_eq_true', repeatedKey_map_false, pairwise_idx hs]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · intro h i j hi hj hne
    rcases h i hi j hj with h1 | h1
    · exact absurd h1 hne
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using h1
  · intro h i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using h i j hi hj hij

theorem deepEq_scalar_iff {a b : Val} (ha : Scalar a) (hb : Scalar b) : Val.deepEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp_all [Scalar, Val.deepEq]

theorem all_range_getD {α : Type} (l : List α) (d : α) (f : α → Bool) :
    (List.range l.length).all (fun i => f (l.getD i d)) = l.all f := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h i hi
  · intro h i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h _ (List.getElem_mem hi)

/-- What one pair of elements has to satisfy: the keys differ, or the elements are the same, or the rule holds. -/
def pairVal (key : String) (keeps : Val → Val → Bool) (x y : Val) : Bool :=
  if Val.deepEq (keyVal key x) (keyVal key y) then (if Val.deepEq x y then true else keeps x y) else true

theorem all_pairVal {key : String} {keeps : Val → Val → Bool} {x : Val} (hx : Scalar (keyVal key x)) :
    ∀ {as : List Val}, (∀ y ∈ as, Scalar (keyVal key y)) →
      as.Pairwise (fun a b => Val.deepEq (keyVal key a) (keyVal key b) = false) →
      as.all (fun y => pairVal key keeps x y) =
        match as.find? (fun y => Val.deepEq (keyVal key y) (keyVal key x)) with
        | none => true
        | some y => Val.deepEq x y || keeps x y := by
  intro as
  induction as with
  | nil => intros; rfl
  | cons y rest ih =>
    intro hsc hpw
    have hy : Scalar (keyVal key y) := hsc y (List.mem_cons_self ..)
    have hrest : ∀ z ∈ rest, Scalar (keyVal key z) := fun z hz => hsc z (List.mem_cons_of_mem _ hz)
    obtain ⟨hyz, hpw'⟩ := List.pairwise_cons.mp hpw
    rw [List.all_cons, List.find?_cons]
    cases hp : Val.deepEq (keyVal key y) (keyVal key x) with
    | true =>
      have hxy : Val.deepEq (keyVal key x) (keyVal key y) = true := by rw [deepEq_symm_scalar hx hy]; exact hp
      have hall : rest.all (fun z => pairVal key keeps x z) = true := by
        rw [List.all_eq_true]
        intro z hz
        have h1 := hyz z hz
        have heq : keyVal key y = keyVal key x := (deepEq_scalar_iff hy hx).mp hp
        have hxz : Val.deepEq (keyVal key x) (keyVal key z) = false := by rw [← heq]; exact h1
        simp [pairVal, hxz]
      rw [hall]
      simp [pairVal, hxy]
    | false =>
      have hxy : Val.deepEq (keyVal key x) (keyVal key y) = false := by rw [deepEq_symm_scalar hx hy]; exact hp
      simp only [pairVal, hxy, Bool.false_eq_true, ite_false, Bool.true_and]
      exact ih hrest hpw'

/-- Every pair of elements, in TLA+, keeps what `pairVal` asks of it. -/
theorem tPairs_eq {key : String} {rule : TVal → TVal → Option Bool} {keeps : Val → Val → Bool} {bs as : List Val}
    (hkb : ∀ x ∈ bs, (keyOf key x).isSome = true) (hka : ∀ x ∈ as, (keyOf key x).isSome = true)
    (hc : KeysComparable key bs as)
    (hce : ∀ x ∈ bs, ∀ y ∈ as, x.tkind = y.tkind ∧ x.enc.compat y.enc = true)
    (hr : ∀ x ∈ bs, ∀ y ∈ as, rule x.enc y.enc = some (keeps x y)) :
    tPairs key rule (bs.map Val.enc) (as.map Val.enc) =
      some (bs.all (fun x => as.all (fun y => pairVal key keeps x y))) := by
  have hl1 : (bs.map Val.enc).length = bs.length := by simp
  have hl2 : (as.map Val.enc).length = as.length := by simp
  unfold tPairs
  rw [hl1, hl2]
  refine (idxAll_some (g := fun i => (List.range as.length).all
    (fun j => pairVal key keeps (bs.getD i .null) (as.getD j .null))) ?_).trans ?_
  · intro i hi
    have hi' : i < bs.length := List.mem_range.mp hi
    refine idxAll_some ?_
    intro j hj
    have hj' : j < as.length := List.mem_range.mp hj
    have hxi : bs[i] ∈ bs := List.getElem_mem hi'
    have hxj : as[j] ∈ as := List.getElem_mem hj'
    rw [getElem?_map_enc_of, getElem?_map_enc_of, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
    simp only [Option.map_some]
    rw [tKey_val (hkb _ hxi), tKey_val (hka _ hxj)]
    dsimp only
    rw [same_keys hc hxi hxj]
    have e1 : bs.getD i Val.null = bs[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have e2 : as.getD j Val.null = as[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [e1, e2]
    cases hk : Val.deepEq (keyVal key bs[i]) (keyVal key as[j]) with
    | false => simp [pairVal, hk]
    | true =>
      simp only [pairVal, hk, ite_true]
      rw [same_enc, if_pos (hce _ hxi _ hxj)]
      cases hd : Val.deepEq bs[i] as[j] <;> simp [hr _ hxi _ hxj]
  · congr 1
    have inner : ∀ i, (List.range as.length).all (fun j => pairVal key keeps (bs.getD i .null) (as.getD j .null)) =
        as.all (pairVal key keeps (bs.getD i .null)) :=
      fun i => all_range_getD as .null (pairVal key keeps (bs.getD i .null))
    simp only [inner]
    exact all_range_getD bs .null (fun x => as.all (pairVal key keeps x))

theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.all_cons, List.all_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- `Compiler.paired` of an array, as TLC evaluates it, is `refusedBy`'s pairing of the elements by their key, when every
element has a key of one kind that is a scalar, the elements of the two arrays are of one kind, and TLC evaluates the rule on
every pair the way TypeScript does. -/
theorem tPaired_eq {key : String} {rule : TVal → TVal → Option Bool} {keeps : Val → Val → Bool} {bs as : List Val}
    (hkb : ∀ x ∈ bs, (keyOf key x).isSome = true) (hka : ∀ x ∈ as, (keyOf key x).isSome = true)
    (hcb : KeysComparable key bs bs) (hca : KeysComparable key as as) (hc : KeysComparable key bs as)
    (hsb : ∀ x ∈ bs, Scalar (keyVal key x)) (hsa : ∀ x ∈ as, Scalar (keyVal key x))
    (hce : ∀ x ∈ bs, ∀ y ∈ as, x.tkind = y.tkind ∧ x.enc.compat y.enc = true)
    (hr : ∀ x ∈ bs, ∀ y ∈ as, rule x.enc y.enc = some (keeps x y)) :
    tPaired key rule (bs.map Val.enc) (as.map Val.enc) = some (pairedOk key keeps bs as) := by
  unfold tPaired
  rw [tUnique_eq hkb hcb hsb, tUnique_eq hka hca hsa, tPairs_eq hkb hka hc hce hr]
  simp only [pairedOk]
  cases hra : repeatedKey (keyed key as) with
  | true => simp
  | false =>
    have hpw : as.Pairwise (fun a b => Val.deepEq (keyVal key a) (keyVal key b) = false) := by
      rw [← repeatedKey_map_false, ← keyed_eq hka]; exact hra
    have hmatch : ∀ x ∈ bs, (match (keyed key as).find? (fun q => Val.deepEq q.1 (keyVal key x)) with
        | none => true
        | some q => Val.deepEq x q.2 || keeps x q.2) = as.all (fun y => pairVal key keeps x y) := by
      intro x hx
      rw [all_pairVal (hsb x hx) hsa hpw, keyed_eq hka, List.find?_map]
      simp only [Function.comp_def]
      cases as.find? (fun y => Val.deepEq (keyVal key y) (keyVal key x)) <;> rfl
    have hall : ((keyed key bs).all (fun r => match (keyed key as).find? (fun q => Val.deepEq q.1 r.1) with
        | none => true
        | some q => Val.deepEq r.2 q.2 || keeps r.2 q.2)) = bs.all (fun x => as.all (fun y => pairVal key keeps x y)) := by
      rw [keyed_eq hkb, List.all_map]
      exact all_congr_mem (fun x hx => by simpa using hmatch x hx)
    rw [hall]

end ChiselTla
