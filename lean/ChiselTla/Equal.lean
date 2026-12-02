import ChiselTla.Core

/-!
# Equality of records and arrays is written as equality in TLA+

`deepEqual` in TypeScript (the keys of a record in any order, the elements of an array in order) and `=` in TLA+ (a
record is a function, equal when the domains and the values are; a sequence is equal element by element) agree on the
values a machine holds, written as TLA+ values. An object with no field is written `{{}}`, a set, since no record has no
field; TLA+ compares a set with a set and a record with a record, never one with the other.
-/
namespace ChiselTla

mutual
  theorem deepEq_enc : ∀ (a b : Val), TVal.deepEq a.enc b.enc = Val.deepEq a b
    | .obj xs, .obj ys => by
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq, fieldsIn]
        | cons y ys' => simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
      | cons x xs' =>
        cases ys with
        | nil => simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
        | cons y ys' =>
          show TVal.deepEq (TVal.ofRec (encFields (x :: xs'))) (TVal.ofRec (encFields (y :: ys'))) =
            Val.deepEq (.obj (x :: xs')) (.obj (y :: ys'))
          rw [ofRec_encFields_cons, ofRec_encFields_cons]
          simp only [TVal.deepEq, Val.deepEq, encFields_eq, List.length_map]
          rw [← encFields_eq, ← encFields_eq, fieldsIn_enc (x :: xs') (y :: ys')]
    | .arr xs, .arr ys => by
      simp only [Val.enc, TVal.deepEq, Val.deepEq]
      exact listEq_enc xs ys
    | .bool _, .bool _ => rfl
    | .int _, .int _ => rfl
    | .tag _, .tag _ => rfl
    | .null, .null => rfl
    | .bool _, .int _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .bool _, .tag _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .bool _, .null => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .bool _, .obj os2 => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .bool _, .arr _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .int _, .bool _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .int _, .tag _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .int _, .null => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .int _, .obj os2 => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .int _, .arr _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .tag _, .bool _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .tag _, .int _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .tag _, .null => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .tag _, .obj os2 => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .tag _, .arr _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .null, .bool _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .null, .int _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .null, .tag _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .null, .obj os2 => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .null, .arr _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .obj os1, .bool _ => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .obj os1, .int _ => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .obj os1, .tag _ => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .obj os1, .null => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .obj os1, .arr _ => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]
    | .arr _, .bool _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .arr _, .int _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .arr _, .tag _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .arr _, .null => by simp [Val.enc, TVal.deepEq, Val.deepEq]
    | .arr _, .obj os2 => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields, TVal.deepEq, Val.deepEq]

  theorem fieldsIn_enc : ∀ (xs ys : List (String × Val)),
      tfieldsIn (encFields xs) (encFields ys) = fieldsIn xs ys
    | [], _ => rfl
    | (k, v) :: rest, ys => by
      have h1 : lookup (encFields ys) k = (lookup ys k).map Val.enc := by
        rw [encFields_eq]; exact lookup_map Val.enc ys k
      simp only [encFields, tfieldsIn, fieldsIn, h1]
      cases hl : lookup ys k with
      | none => simp
      | some w => simp [deepEq_enc v w, fieldsIn_enc rest ys]

  theorem listEq_enc : ∀ (xs ys : List Val), tlistEq (encList xs) (encList ys) = listEq xs ys
    | [], [] => rfl
    | x :: xs, y :: ys => by
      simp only [encList, tlistEq, listEq, deepEq_enc x y, listEq_enc xs ys]
    | [], _ :: _ => by simp [encList, tlistEq, listEq]
    | _ :: _, [] => by simp [encList, tlistEq, listEq]
end

/-- A value and what it is written as have one kind. -/
theorem Val.enc_sort (v : Val) : v.enc.sort = v.ty := by
  cases v with
  | obj fs => cases fs <;> rfl
  | _ => rfl

/-- The kind of TLA+ value a value is written as. -/
def Val.tkind : Val → TKind
  | .bool _ => .bool
  | .int _ => .int
  | .tag _ => .str
  | .null => .nul
  | .obj [] => .set
  | .obj (_ :: _) => .func
  | .arr _ => .seq

theorem tkind_enc (v : Val) : v.enc.tkind = v.tkind := by
  cases v with
  | obj fs => cases fs <;> rfl
  | _ => rfl

/-- `=` of two written values is `deepEqual` of the values, defined only when they are written as one kind of TLA+ that TLC
can compare. -/
theorem same_enc (a b : Val) :
    TVal.same a.enc b.enc = if a.tkind = b.tkind ∧ a.enc.compat b.enc = true then some (Val.deepEq a b)
      else if a.tkind = .nul ∨ b.tkind = .nul then some false else none := by
  simp [TVal.same, tkind_enc, deepEq_enc]

/-- Two values with an order of zero are `deepEqual`. -/
theorem ordering_zero (a b : Val) (h : ordering a b = some 0) : Val.deepEq a b = true := by
  cases a <;> cases b <;> simp_all [ordering, Val.deepEq] <;>
    first | omega | (split at h <;> simp_all) | (split at h <;> split at h <;> simp_all)

/-- `compares` reads two values alike exactly when `deepEqual` does. -/
theorem alike_eq (a b : Val) : a.alike b = Val.deepEq a b := by
  unfold Val.alike
  by_cases h : ordering a b = some 0
  · simp [h, ordering_zero a b h]
  · simp [h]

/-- Two values written as different kinds of TLA+ are not `deepEqual`. -/
theorem deepEq_of_tkind_ne (a b : Val) (h : a.tkind ≠ b.tkind) : Val.deepEq a b = false := by
  cases a <;> cases b <;> simp_all [Val.tkind, Val.deepEq] <;>
    rename_i xs ys <;> cases xs <;> cases ys <;> simp_all [Val.tkind, Val.deepEq]

/-- Only null is written as the model value. -/
theorem eq_null_of_tkind (v : Val) (h : v.tkind = .nul) : v = .null := by
  cases v <;> simp_all [Val.tkind] <;> rename_i fs <;> cases fs <;> simp_all [Val.tkind]

/-- Where `=` is defined of two written values, it is `compares`' reading of the values. -/
theorem same_sound (a b : Val) {r : Bool} (h : TVal.same a.enc b.enc = some r) : a.alike b = r := by
  rw [same_enc] at h
  split at h
  · simp only [Option.some.injEq] at h
    rw [alike_eq, h]
  · rename_i hn
    split at h
    · rename_i hnul
      simp only [Option.some.injEq] at h
      have hk : a.tkind ≠ b.tkind := fun e => hn ⟨e, by
        -- one of them is Null, so the kinds are equal only when both are, and then they are comparable
        rcases hnul with hx | hx
        · rw [eq_null_of_tkind a hx, eq_null_of_tkind b (e ▸ hx)]; rfl
        · rw [eq_null_of_tkind b hx, eq_null_of_tkind a (e.symm ▸ hx)]; rfl⟩
      rw [alike_eq, deepEq_of_tkind_ne a b hk, h]
    · simp at h

/-- Two values of one kind of the typing that is not a record are written as one kind of TLA+. -/
theorem tkind_of_ty (a b : Val) (hab : a.ty = b.ty) (hne : a.ty ≠ .obj) : a.tkind = b.tkind := by
  cases a <;> cases b <;> simp_all [Val.ty, Val.tkind]

/-- Two values of one kind of the typing that are neither records nor arrays are ones TLC can compare. -/
theorem compat_of_ty (a b : Val) (hab : a.ty = b.ty) (hne : a.ty ≠ .obj) (hna : a.ty ≠ .arr) :
    a.enc.compat b.enc = true := by
  cases a <;> cases b <;> simp_all [Val.ty, Val.enc, TVal.compat]

/-- Of two values of one kind of the typing that are neither records nor arrays, `=` is defined in TLA+ and is
`compares`' reading. -/
theorem same_complete (a b : Val) (hab : a.ty = b.ty) (hne : a.ty ≠ .obj) (hna : a.ty ≠ .arr) :
    TVal.same a.enc b.enc = some (a.alike b) := by
  have hc : a.tkind = b.tkind ∧ a.enc.compat b.enc = true :=
    ⟨tkind_of_ty a b hab hne, compat_of_ty a b hab hne hna⟩
  rw [same_enc, if_pos hc, alike_eq]

/-- Of two values one of which is null, `=` is defined in TLA+ and is `compares`' reading: `Null` is equal to itself and to nothing else. -/
theorem same_null (a b : Val) (h : a.ty = .null ∨ b.ty = .null) : TVal.same a.enc b.enc = some (a.alike b) := by
  have hn : a.tkind = .nul ∨ b.tkind = .nul := by
    rcases h with h | h
    · left; cases a <;> simp_all [Val.ty, Val.tkind]
    · right; cases b <;> simp_all [Val.ty, Val.tkind]
  rw [same_enc]
  by_cases hc : a.tkind = b.tkind ∧ a.enc.compat b.enc = true
  · rw [if_pos hc, alike_eq]
  · rw [if_neg hc, if_pos hn, alike_eq]
    have hk : a.tkind ≠ b.tkind := fun e => hc ⟨e, by
      rcases hn with hx | hx
      · rw [eq_null_of_tkind a hx, eq_null_of_tkind b (e ▸ hx)]; rfl
      · rw [eq_null_of_tkind b hx, eq_null_of_tkind a (e.symm ▸ hx)]; rfl⟩
    rw [deepEq_of_tkind_ne a b hk]

/-! How values are written, worked out by hand from `Compiler.value` and the tests of `test/tla.test.ts` (which write an empty
object as `{{}}`, null as `{}` and an empty array as `<<>>`). -/

example : (Val.null).enc = TVal.null := rfl
example : (Val.obj []).enc = TVal.emptyObject := rfl
example : (Val.arr []).enc = TVal.seq [] := rfl
example : (Val.obj [("a", .int 1)]).enc = TVal.record [("a", .int 1)] := rfl
-- null is the model value `Null`, which TLC compares with every kind and finds different from all but itself, the empty
-- object included; the empty object is a set, which TLC never compares with a record or a sequence.
example : TVal.same TVal.null TVal.emptyObject = some false := rfl
example : TVal.same TVal.emptyObject (TVal.record [("a", .int 1)]) = none := rfl
example : TVal.same (TVal.seq []) (TVal.seq [.int 1]) = some false := rfl
-- Observed with tla-ts: sequences of different lengths are unequal, the same length compares elements, and two elements of
-- different kinds are refused only when the elements before them were equal.
example : TVal.same (TVal.seq [.int 5]) (TVal.seq [.str "b", .str "c"]) = some false := by decide
example : TVal.same (TVal.seq [.int 5]) (TVal.seq [.str "b"]) = none := by decide
example : TVal.same (TVal.seq [.int 5, .int 6]) (TVal.seq [.int 6, .str "b"]) = some false := by decide
example : TVal.same (TVal.seq [.int 5, .int 6]) (TVal.seq [.int 5, .str "b"]) = none := by decide


/-! ## The order of strings through the table `Rank` -/

/-- `Rank[s]` is the position of a string in the table; `tagRank` is `List.findIdx?`, written out for the induction below. -/
theorem tagRank_cons (x : String) (xs : List String) (s : String) :
    tagRank (x :: xs) s = if x = s then some 0 else (tagRank xs s).map (· + 1) := by
  simp only [tagRank, List.findIdx?_cons, beq_iff_eq]

theorem mem_of_tagRank : ∀ (U : List String) (s : String) {i : Nat}, tagRank U s = some i → s ∈ U
  | [], s, i, h => by simp [tagRank] at h
  | x :: xs, s, i, h => by
    rw [tagRank_cons] at h
    by_cases hx : x = s
    · simp [hx]
    · rw [if_neg hx] at h
      cases hr : tagRank xs s with
      | none => simp [hr] at h
      | some j => exact List.mem_cons_of_mem _ (mem_of_tagRank xs s hr)

theorem tagRank_of_mem : ∀ (U : List String) (s : String), s ∈ U → ∃ i, tagRank U s = some i
  | [], s, h => by simp at h
  | x :: xs, s, h => by
    rw [tagRank_cons]
    by_cases hx : x = s
    · exact ⟨0, by simp [hx]⟩
    · have hs : s ∈ xs := by simpa [Ne.symm hx] using h
      obtain ⟨j, hj⟩ := tagRank_of_mem xs s hs
      exact ⟨j + 1, by simp [hx, hj]⟩

/-- Two strings with one position are one string. -/
theorem tagRank_inj : ∀ (U : List String) (a b : String) {i : Nat}, tagRank U a = some i → tagRank U b = some i → a = b
  | [], a, b, i, h, _ => by simp [tagRank] at h
  | x :: xs, a, b, i, ha, hb => by
    rw [tagRank_cons] at ha hb
    by_cases hxa : x = a <;> by_cases hxb : x = b
    · exact hxa.symm.trans hxb
    · rw [if_pos hxa] at ha
      rw [if_neg hxb] at hb
      cases hr : tagRank xs b with
      | none => simp [hr] at hb
      | some j => simp [hr] at hb; simp at ha; omega
    · rw [if_neg hxa] at ha
      rw [if_pos hxb] at hb
      cases hr : tagRank xs a with
      | none => simp [hr] at ha
      | some j => simp [hr] at ha; simp at hb; omega
    · rw [if_neg hxa] at ha
      rw [if_neg hxb] at hb
      cases hra : tagRank xs a with
      | none => simp [hra] at ha
      | some j =>
        cases hrb : tagRank xs b with
        | none => simp [hrb] at hb
        | some k =>
          simp [hra] at ha
          simp [hrb] at hb
          exact tagRank_inj xs a b hra (by rw [hrb]; congr; omega)

/-- In a table in code point order a smaller position is a smaller string. -/
theorem tagRank_lt : ∀ (U : List String), U.Pairwise (· < ·) → ∀ (a b : String) {i j : Nat},
    tagRank U a = some i → tagRank U b = some j → i < j → a < b
  | [], _, a, b, i, j, h, _, _ => by simp [tagRank] at h
  | x :: xs, hU, a, b, i, j, ha, hb, hij => by
    rw [List.pairwise_cons] at hU
    rw [tagRank_cons] at ha hb
    by_cases hxa : x = a <;> by_cases hxb : x = b
    · rw [if_pos hxa] at ha; rw [if_pos hxb] at hb
      simp at ha hb; omega
    · rw [if_pos hxa] at ha
      rw [if_neg hxb] at hb
      cases hr : tagRank xs b with
      | none => simp [hr] at hb
      | some k => subst hxa; exact hU.1 b (mem_of_tagRank xs b hr)
    · rw [if_neg hxa] at ha
      rw [if_pos hxb] at hb
      cases hr : tagRank xs a with
      | none => simp [hr] at ha
      | some k => simp [hr] at ha; simp at hb; omega
    · rw [if_neg hxa] at ha; rw [if_neg hxb] at hb
      cases hra : tagRank xs a with
      | none => simp [hra] at ha
      | some k =>
        cases hrb : tagRank xs b with
        | none => simp [hrb] at hb
        | some l =>
          simp [hra] at ha; simp [hrb] at hb
          exact tagRank_lt xs hU.2 a b hra hrb (by omega)

/-- The positions in a table in code point order are ordered as the strings are. -/
theorem tagRank_cmp {U : List String} (hU : U.Pairwise (· < ·)) {a b : String} {i j : Nat}
    (ha : tagRank U a = some i) (hb : tagRank U b = some j) :
    (i < j ↔ a < b) ∧ (i = j ↔ a = b) := by
  have hlt := tagRank_lt U hU a b ha hb
  have hgt := tagRank_lt U hU b a hb ha
  have hinj := tagRank_inj U a b (i := i) ha
  refine ⟨⟨hlt, fun hab => ?_⟩, ⟨fun hij => hinj (hij ▸ hb), fun hab => ?_⟩⟩
  · rcases Nat.lt_trichotomy i j with h | h | h
    · exact h
    · have := hinj (h ▸ hb); subst this; exact absurd hab (String.lt_irrefl _)
    · exact absurd (hgt h) (String.lt_asymm hab)
  · subst hab
    rw [ha] at hb
    exact Option.some.inj hb

/-- An order of two strings, read through the table: what TLA+ computes is what TypeScript computes. -/
theorem Op.tag_order (U : List String) (hU : U.Pairwise (· < ·)) (op : Op) (hop : op ≠ .eq ∧ op ≠ .ne) (a b : String)
    {i j : Nat} (ha : tagRank U a = some i) (hb : tagRank U b = some j) :
    op.tla U (.str a) (.str b) = some (op.ts (ordering (.tag a) (.tag b)) ((Val.tag a).alike (.tag b))) := by
  obtain ⟨hlt, heq⟩ := tagRank_cmp hU ha hb
  have hgt : j < i ↔ b < a := (tagRank_cmp hU hb ha).1
  have hnlt : ¬(a < b ∧ b < a) := fun h => String.lt_asymm h.1 h.2
  cases op
  · exact absurd rfl hop.1
  · exact absurd rfl hop.2
  all_goals
    by_cases hab : a = b
    · subst hab
      rw [ha] at hb
      have : i = j := (Option.some.inj hb)
      subst this
      simp [Op.tla, Op.ts, ordering, Val.alike, Val.deepEq, ha]
    · have hij : i ≠ j := fun h => hab (heq.1 h)
      by_cases hl : a < b
      · have hi : i < j := hlt.2 hl
        simp [Op.tla, Op.ts, ordering, Val.alike, Val.deepEq, ha, hb, hab, hl, hi] <;> omega
      · have hi : ¬ i < j := fun h => hl (hlt.1 h)
        have hj : j < i := by omega
        have hl' : b < a := hgt.1 hj
        simp [Op.tla, Op.ts, ordering, Val.alike, Val.deepEq, ha, hb, hab, hl, hi] <;> omega

end ChiselTla
