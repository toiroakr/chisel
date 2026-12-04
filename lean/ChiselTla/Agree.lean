import ChiselTla.Core
import ChiselTla.Equal

/-!
# The translation agrees with what TypeScript computes

For a rule or an expression of the typed fragment (`Rule.okIn`, `Expr.tyIn`: quantifiers, `bind`, `map` and arithmetic included; narrower
than what `Compiler` accepts, which also writes a static `construct` and strings, covered by the soundness results of `Sound.lean` and the
translation validation) over a state and a command that keep what the schemas promise (`Env.Typed`, and `Env.ElemTyped` for the elements of the
arrays a quantifier or a `map` ranges over) and whose terms and arithmetic stay in range (`Rule.fits`, `Expr.fits`), the translated TLA+ is
defined and means what TypeScript computes.
-/
namespace ChiselTla

/-- Reading a path commutes with writing a value as TLA+: the nested records of TypeScript and the functions of TLA+
are read alike. -/
theorem get_enc : ∀ (path : List String) (v : Val), (v.get path).map Val.enc = v.enc.get path := by
  intro path
  induction path with
  | nil => intro v; simp [Val.get, TVal.get]
  | cons k rest ih =>
    intro v
    cases v with
    | obj fs =>
      cases fs with
      | nil => simp [Val.get, Val.enc, TVal.ofRec, encFields, TVal.get, lookup]
      | cons f fs' =>
        have h1 : lookup (encFields (f :: fs')) k = (lookup (f :: fs') k).map Val.enc := by
          rw [encFields_eq]; exact lookup_map Val.enc (f :: fs') k
        simp only [Val.get, Val.enc, ofRec_encFields_cons, TVal.get, h1]
        cases hl : lookup (f :: fs') k with
        | none => simp
        | some w => simp [ih w]
    | bool _ => simp [Val.get, Val.enc, TVal.get]
    | int _ => simp [Val.get, Val.enc, TVal.get]
    | tag _ => simp [Val.get, Val.enc, TVal.get]
    | null => simp [Val.get, Val.enc, TVal.get]
    | arr _ => simp [Val.get, Val.enc, TVal.get]

theorem Env.enc_read (e : Env) (p : Pos) : e.enc.read p = (e.read p).map Val.enc := by
  obtain ⟨r, path⟩ := p
  cases r with
  | state => exact (get_enc path (.obj e.state)).symm
  | command => exact (get_enc path (.obj e.command)).symm
  | «local» n =>
    have h1 : lookup (encFields e.locals) n = (lookup e.locals n).map Val.enc := by
      rw [encFields_eq]; exact lookup_map Val.enc e.locals n
    simp only [Env.read, TEnv.read, Env.enc, h1]
    cases hl : lookup e.locals n with
    | none => simp
    | some w => simpa using (get_enc path w).symm

/-- The sum of the parts, as TypeScript computes it, is defined when every part is an integer field. That TLA+ computes the same sum
when it is within range is `tlinear_sound`. -/
theorem sumParts_agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ parts : List Part, parts.all (fun p => Γ p.pos == some .int) = true →
      ∃ n, sumParts e parts = some n := by
  intro parts
  induction parts with
  | nil => intro _; exact ⟨0, rfl⟩
  | cons p rest ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    obtain ⟨m, hm⟩ := ih hall.2
    obtain ⟨v, hv, hty⟩ := h p.pos .int hall.1
    cases v with
    | int n =>
      exact ⟨p.coef * n + m, by simp [sumParts, hv, hm]⟩
    | bool _ => simp [Val.ty] at hty
    | tag _ => simp [Val.ty] at hty
    | null => simp [Val.ty] at hty
    | obj _ => simp [Val.ty] at hty
    | arr _ => simp [Val.ty] at hty

/-- The terms TLC adds are the parts TypeScript weighs, and their sum is TypeScript's. -/
theorem tparts_sound {e : Env} :
    ∀ (parts : List Part) {xs : List Int}, tparts e.enc parts = some xs → sumParts e parts = some xs.sum := by
  intro parts
  induction parts with
  | nil => intro xs h; simp [tparts] at h; subst h; simp [sumParts]
  | cons p rest ih =>
    intro xs h
    simp only [tparts, Env.enc_read] at h
    cases hr : e.read p.pos with
    | none => simp [hr] at h
    | some v =>
      cases v with
      | int k =>
        cases hs : tparts e.enc rest with
        | none => simp [hr, hs, Val.enc] at h
        | some ys =>
          simp only [hr, hs, Option.map, Val.enc] at h
          by_cases hc : p.coef = 1
          · simp only [hc, ite_true, Option.some.injEq] at h
            subst h
            simp [sumParts, hr, ih hs, hc]
          · simp only [hc, ite_false] at h
            by_cases ht : (tlcInt p.coef && tlcInt (p.coef * k)) = true
            · simp only [ht, ite_true, Option.some.injEq] at h
              subst h
              simp [sumParts, hr, ih hs]
            · simp [ht] at h
      | bool _ => simp [hr, Val.enc] at h
      | tag _ => simp [hr, Val.enc] at h
      | null => simp [hr, Val.enc] at h
      | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [hr, h'] at h
      | arr _ => simp [hr, Val.enc] at h

theorem tchain_sum : ∀ (xs : List Int) (acc k : Int) {r : Int}, tchain acc xs k = some r → r = acc + xs.sum + k := by
  intro xs
  induction xs with
  | nil =>
    intro acc k r h
    simp only [tchain] at h
    split at h
    · simp at h; simp only [List.sum_nil]; omega
    · simp at h
  | cons x xs ih =>
    intro acc k r h
    simp only [tchain] at h
    split at h
    · have := ih (acc + x) k h
      simp only [List.sum_cons]; omega
    · simp at h

/-- A defined sum in TLA+ is the sum TypeScript computes. -/
theorem tlinear_sound {e : Env} {parts : List Part} {k r : Int} (h : tlinear e.enc parts k = some r) :
    ∃ n, sumParts e parts = some n ∧ r = n + k := by
  simp only [tlinear] at h
  cases hp : tparts e.enc parts with
  | none => simp [hp] at h
  | some xs =>
    rw [hp] at h
    have hs := tparts_sound parts hp
    cases xs with
    | nil =>
      simp only at h
      split at h
      · simp at h; exact ⟨0, by simpa using hs, by simp [h]⟩
      · simp at h
    | cons x xs =>
      simp only at h
      refine ⟨(x :: xs).sum, hs, ?_⟩
      split at h
      · have := tchain_sum xs x k h
        simp only [List.sum_cons]; omega
      · simp at h

/-- A term has the same value on both sides. -/
theorem Term.agree {Γ : Schema} {e : Env} (h : e.Typed Γ) {t : Term} {ty : Ty}
    (ht : t.ty Γ = some ty) (hf : t.fits e) :
    ∃ v, t.ts e = some v ∧ v.ty = ty ∧ t.translate.eval e.enc = some v.enc := by
  cases t with
  | lit v =>
    simp only [Term.ty, Option.some.injEq] at ht
    exact ⟨v, rfl, ht, rfl⟩
  | pos p =>
    obtain ⟨v, hv, hty⟩ := h p ty ht
    refine ⟨v, hv, hty, ?_⟩
    simp only [Term.translate, TTerm.eval]
    rw [Env.enc_read, hv]
    rfl
  | linear parts c =>
    simp only [Term.ty] at ht
    split at ht
    · rename_i hall
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨n, hn⟩ := sumParts_agree h parts hall
      simp only [Term.fits, Option.isSome_iff_exists] at hf
      obtain ⟨r, hr⟩ := hf
      obtain ⟨n', hn', rfl⟩ := tlinear_sound hr
      rw [hn] at hn'
      cases hn'
      exact ⟨.int (n + c), by simp [Term.ts, hn], rfl, by simp [Term.translate, TTerm.eval, hr, Val.enc]⟩
    · simp at ht
  | length p =>
    simp only [Term.ty] at ht
    split at ht
    · rename_i hp
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨v, hv, hty⟩ := h p .arr (beq_iff_eq.mp hp)
      cases v with
      | arr xs =>
        exact ⟨.int xs.length, by simp [Term.ts, hv], rfl,
          by simp [Term.translate, TTerm.eval, Env.enc_read, hv, Val.enc, encList_eq]⟩
      | bool _ => simp [Val.ty] at hty
      | int _ => simp [Val.ty] at hty
      | tag _ => simp [Val.ty] at hty
      | null => simp [Val.ty] at hty
      | obj _ => simp [Val.ty] at hty
    · simp at ht

/-- A comparison has the same outcome on both sides. -/
theorem Op.agree (U : List String) (hU : U.Pairwise (· < ·)) (op : Op) (a b : Val)
    (hra : (op ≠ .eq ∧ op ≠ .ne) → ∀ s, a = .tag s → s ∈ U) (hrb : (op ≠ .eq ∧ op ≠ .ne) → ∀ s, b = .tag s → s ∈ U)
    (h : ((op = .eq ∨ op = .ne) ∧ a.ty = b.ty ∧ a.ty ≠ .obj ∧ a.ty ≠ .arr) ∨ ((op = .eq ∨ op = .ne) ∧ (a.ty = .null ∨ b.ty = .null)) ∨
      (a.ty = .int ∧ b.ty = .int) ∨ (a.ty = .tag ∧ b.ty = .tag ∧ op ≠ .eq ∧ op ≠ .ne) ∨ (a.ty = .bool ∧ b.ty = .bool ∧ op ≠ .eq ∧ op ≠ .ne)) :
    op.tla U a.enc b.enc = some (op.ts (ordering a b) (a.alike b)) := by
  rcases h with ⟨hop, hab, hne, hna⟩ | ⟨hop, hn⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hne, hnn⟩ | ⟨ha, hb, hne, hnn⟩
  · rcases hop with rfl | rfl
    · simp [Op.tla, Op.ts, same_complete a b hab hne hna]
    · simp [Op.tla, Op.ts, same_complete a b hab hne hna]
  · rcases hop with rfl | rfl
    · simp [Op.tla, Op.ts, same_null a b hn]
    · simp [Op.tla, Op.ts, same_null a b hn]
  · cases a <;> simp [Val.ty] at ha
    cases b <;> simp [Val.ty] at hb
    cases op <;> simp [Val.enc, Op.tla, Op.ts, TVal.same, TVal.tkind, TVal.compat, TVal.deepEq, ordering, Val.alike, Val.deepEq] <;> omega
  · cases a <;> simp [Val.ty] at ha
    cases b <;> simp [Val.ty] at hb
    rename_i s t
    obtain ⟨i, hi⟩ := tagRank_of_mem U s (hra ⟨hne, hnn⟩ s rfl)
    obtain ⟨j, hj⟩ := tagRank_of_mem U t (hrb ⟨hne, hnn⟩ t rfl)
    exact Op.tag_order U hU op ⟨hne, hnn⟩ s t hi hj
  · cases a <;> simp [Val.ty] at ha
    cases b <;> simp [Val.ty] at hb
    cases op
    · exact absurd rfl hne
    · exact absurd rfl hnn
    all_goals simp [Val.enc, Op.tla, Op.ts, ordering, Val.alike, Val.deepEq]
    all_goals split <;> simp_all

/-- What `Rule.ok` says of an equality: both sides are typed, of one kind that is neither a record nor an array, or one of them null. -/
theorem ok_eq_ty {Γ : Schema} {l r : Term} {op : Op} (hop : op = .eq ∨ op = .ne) (hok : Rule.ok Γ (.cmp op l r) = true) :
    ∃ a b, l.ty Γ = some a ∧ r.ty Γ = some b ∧ ((a = b ∧ a ≠ .obj ∧ a ≠ .arr) ∨ a = .null ∨ b = .null) := by
  have h : Rule.ok Γ (.cmp op l r) = (match l.ty Γ, r.ty Γ with
      | some a, some b => (a == b && a != .obj && a != .arr) || a == .null || b == .null
      | _, _ => false) := by
    rcases hop with rfl | rfl <;> rfl
  rw [h] at hok
  rcases hl : l.ty Γ with _ | a <;> rcases hr : r.ty Γ with _ | b <;> rw [hl, hr] at hok <;> simp at hok
  refine ⟨a, b, rfl, rfl, ?_⟩
  rcases hok with (⟨⟨h1, h2⟩, h3⟩ | h1) | h1
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- A name bound in a body is read as the value it was bound to, and any other name or field as before. -/
theorem Env.read_bind_other (e : Env) (n : String) (v : Val) (p : Pos) (h : p.root ≠ .local n) :
    (e.bind n v).read p = e.read p := by
  obtain ⟨r, path⟩ := p
  cases r with
  | state => rfl
  | command => rfl
  | «local» m =>
    have hm : m ≠ n := fun hh => h (by simp [hh])
    have hn : n ≠ m := fun hh => hm hh.symm
    simp [Env.read, Env.bind, lookup, hn]

theorem Env.read_bind_self (e : Env) (n : String) (v : Val) : (e.bind n v).read ⟨.local n, []⟩ = some v := by
  simp [Env.read, Env.bind, lookup, Val.get]

/-- What the schema promises still holds inside a body that names a value of the kind the schema gives it. -/
theorem Env.Typed.bound {Γ : Schema} {e : Env} (h : e.Typed Γ) {v : Val} {t : Ty} (hv : v.ty = t) (n : String) :
    (e.bind n v).Typed (Γ.bound n t) := by
  intro p t' hp
  by_cases hr : p.root = .local n
  · by_cases hpath : p.path = []
    · simp only [Schema.bound, hr, hpath, if_true, Option.some.injEq] at hp
      obtain ⟨r, path⟩ := p
      simp only at hr hpath
      subst hr hpath hp
      exact ⟨v, Env.read_bind_self e n v, hv⟩
    · simp [Schema.bound, hr, hpath] at hp
  · simp only [Schema.bound, hr, if_false] at hp
    obtain ⟨w, hw, hwt⟩ := h p t' hp
    exact ⟨w, by rw [Env.read_bind_other e n v p hr]; exact hw, hwt⟩

theorem Env.ElemTyped.bound {El : Elems} {e : Env} (h : e.ElemTyped El) (v : Val) (n : String) :
    (e.bind n v).ElemTyped (El.bound n) := by
  intro p t hp
  by_cases hr : p.root = .local n
  · simp [Elems.bound, hr] at hp
  · simp only [Elems.bound, hr, if_false] at hp
    obtain ⟨xs, hxs, hxt⟩ := h p t hp
    exact ⟨xs, by rw [Env.read_bind_other e n v p hr]; exact hxs, hxt⟩

theorem Env.enc_bind (e : Env) (n : String) (x : Val) : (e.bind n x).enc = e.enc.bind n x.enc := by
  simp [Env.enc, Env.bind, TEnv.bind, encFields]

theorem tAll_map (f : TVal → Option Bool) (g : Val → Bool) :
    ∀ (xs : List Val), (∀ x ∈ xs, f x.enc = some (g x)) → tAll f (xs.map Val.enc) = some (xs.all g) := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, tAll, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.all_cons]

theorem tAny_map (f : TVal → Option Bool) (g : Val → Bool) :
    ∀ (xs : List Val), (∀ x ∈ xs, f x.enc = some (g x)) → tAny f (xs.map Val.enc) = some (xs.any g) := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, tAny, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.any_cons]

theorem tMap_map (f : Val → Option Val) (g : TVal → Option TVal) :
    ∀ (xs : List Val), (∀ x ∈ xs, ∃ w, f x = some w ∧ g x.enc = some w.enc) →
      ∃ ws, sMap f xs = some ws ∧ tMap g (xs.map Val.enc) = some (ws.map Val.enc) := by
  intro xs
  induction xs with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    intro h
    obtain ⟨w, hw, hg⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ws, hs, ht⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨w :: ws, by simp [sMap, hw, hs], by simp [tMap, hg, ht]⟩

/-- A fold agrees step by step: where every step, handed an accumulator of the kind `ty` and an element of the list, has the same answer on both sides
and keeps the kind, the accumulator after the whole list does too. -/
theorem tFold_agree (ty : Ty) (fits : Val → Val → Prop) (f : Val → Val → Option Val) (g : TVal → TVal → Option TVal) :
    ∀ (xs : List Val) (a : Val), a.ty = ty → foldFits fits f a xs →
      (∀ acc x, x ∈ xs → acc.ty = ty → fits acc x → ∃ w, f acc x = some w ∧ w.ty = ty ∧ g acc.enc x.enc = some w.enc) →
      ∃ v, sFold f a xs = some v ∧ v.ty = ty ∧ tFold g a.enc (xs.map Val.enc) = some v.enc := by
  intro xs
  induction xs with
  | nil => intro a ha _ _; exact ⟨a, rfl, ha, rfl⟩
  | cons x xs ih =>
    intro a ha hf hstep
    have hfx : fits a x := by unfold foldFits at hf; exact hf.1
    obtain ⟨w, hw, hwt, hg⟩ := hstep a x (List.mem_cons_self ..) ha hfx
    have hrest : foldFits fits f w xs := by
      unfold foldFits at hf
      have := hf.2
      simpa [hw] using this
    obtain ⟨v, hs, hvt, ht⟩ := ih w hwt hrest (fun acc y hy => hstep acc y (List.mem_cons_of_mem _ hy))
    exact ⟨v, by simp [sFold, hw, hs], hvt, by simp [List.map_cons, tFold, hg, ht]⟩

/-- What a quantifier ranges over: the array a field holds, whose elements the schema names. -/
theorem quantified_array {El : Elems} {e : Env} (hel : e.ElemTyped El) {of : Term} {t : Ty} (h : of.elem El = some t) :
    ∃ p xs, of = .pos p ∧ of.ts e = some (.arr xs) ∧ of.translate.eval e.enc = some (.seq (xs.map Val.enc)) ∧ ∀ x ∈ xs, x.ty = t := by
  cases of with
  | pos p =>
    obtain ⟨xs, hxs, hxt⟩ := hel p t h
    refine ⟨p, xs, rfl, hxs, ?_, hxt⟩
    simp only [Term.translate, TTerm.eval]
    rw [Env.enc_read, hxs]
    simp [Val.enc, encList_eq]
  | lit _ => simp [Term.elem] at h
  | linear _ _ => simp [Term.elem] at h
  | length _ => simp [Term.elem] at h

/-- What `Rule.ok` says of an order: both sides are typed, as integers, as strings or as booleans. -/
theorem ok_ord_ty {Γ : Schema} {l r : Term} {op : Op} (hne : op ≠ .eq ∧ op ≠ .ne) (hok : Rule.ok Γ (.cmp op l r) = true) :
    ∃ a b, l.ty Γ = some a ∧ r.ty Γ = some b ∧ ((a = .int ∧ b = .int) ∨ (a = .tag ∧ b = .tag) ∨ (a = .bool ∧ b = .bool)) := by
  have h : Rule.ok Γ (.cmp op l r) = (match l.ty Γ, r.ty Γ with
      | some a, some b => a == b && (a == .int || a == .tag || a == .bool)
      | _, _ => false) := by
    cases op <;> first | exact absurd rfl hne.1 | exact absurd rfl hne.2 | rfl
  rw [h] at hok
  rcases hl : l.ty Γ with _ | a <;> rcases hr : r.ty Γ with _ | b <;> rw [hl, hr] at hok
  · simp at hok
  · simp at hok
  · simp at hok
  · cases a <;> cases b <;> first
      | exact ⟨_, _, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨_, _, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | exact ⟨_, _, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      | (exfalso; revert hok; decide)

/-- A rule has the same outcome on both sides, a quantifier included: it ranges over an array a field holds, whose elements the schema
names (`Elems`), and its body is read with the element as a field of that kind. -/
theorem Rule.agreeIn :
    ∀ (r : Rule) {Γ : Schema} {El : Elems} {e : Env}, e.Typed Γ → e.ElemTyped El → r.okIn Γ El = true → r.fits e →
      r.translate.eval e.enc = some (r.ts e) := by
  intro r
  induction r with
  | cmp op l r =>
    intro Γ El e h hel hok hfit
    have hok : Rule.ok Γ (.cmp op l r) = true := hok
    have key : ∃ tl tr, l.ty Γ = some tl ∧ r.ty Γ = some tr ∧
        (((op = .eq ∨ op = .ne) ∧ tl = tr ∧ tl ≠ .obj ∧ tl ≠ .arr) ∨ ((op = .eq ∨ op = .ne) ∧ (tl = .null ∨ tr = .null)) ∨
          (tl = .int ∧ tr = .int) ∨ (tl = .tag ∧ tr = .tag ∧ op ≠ .eq ∧ op ≠ .ne) ∨ (tl = .bool ∧ tr = .bool ∧ op ≠ .eq ∧ op ≠ .ne)) := by
      by_cases hop : op = .eq ∨ op = .ne
      · obtain ⟨a, b, hl, hr, hk⟩ := ok_eq_ty hop hok
        rcases hk with ⟨hab, hno, hna⟩ | hk | hk
        · exact ⟨a, b, hl, hr, Or.inl ⟨hop, hab, hno, hna⟩⟩
        · exact ⟨a, b, hl, hr, Or.inr (Or.inl ⟨hop, Or.inl hk⟩)⟩
        · exact ⟨a, b, hl, hr, Or.inr (Or.inl ⟨hop, Or.inr hk⟩)⟩
      · have hne : op ≠ .eq ∧ op ≠ .ne := ⟨fun h => hop (Or.inl h), fun h => hop (Or.inr h)⟩
        obtain ⟨a, b, hl, hr, hk⟩ := ok_ord_ty hne hok
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, _, hl, hr, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨_, _, hl, hr, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hne⟩)))⟩
        · exact ⟨_, _, hl, hr, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hne⟩)))⟩
    obtain ⟨tl, tr, hl, hr, hop⟩ := key
    obtain ⟨a, ha, hat, hae⟩ := Term.agree h hl hfit.1
    obtain ⟨b, hb, hbt, hbe⟩ := Term.agree h hr hfit.2.1
    have hcmp := Op.agree e.table e.table_sorted op a b
      (fun hn s hs => hfit.2.2 hn |>.1 s (by rw [ha, hs]))
      (fun hn s hs => hfit.2.2 hn |>.2 s (by rw [hb, hs]))
      (by
      rcases hop with ⟨k, k1, k2⟩ | ⟨k, k1⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
      · exact Or.inl ⟨k, hat.trans (k1.trans hbt.symm), by rw [hat]; exact k2⟩
      · refine Or.inr (Or.inl ⟨k, ?_⟩)
        rcases k1 with k1 | k1
        · exact Or.inl (hat.trans k1)
        · exact Or.inr (hbt.trans k1)
      · exact Or.inr (Or.inr (Or.inl ⟨hat.trans k1, hbt.trans k2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hat.trans k1, hbt.trans k2, k3, k4⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hat.trans k1, hbt.trans k2, k3, k4⟩))))
    have hT : e.enc.table = e.table := rfl
    simp [Rule.translate, TForm.eval, Rule.ts, hae, hbe, ha, hb, hT, hcmp]
  | not r ih =>
    intro Γ El e h hel hok hfit
    simp only [Rule.okIn] at hok
    simp [Rule.translate, TForm.eval, Rule.ts, ih h hel hok hfit]
  | and a b iha ihb =>
    intro Γ El e h hel hok hfit
    simp only [Rule.okIn, Bool.and_eq_true] at hok
    simp only [Rule.translate, TForm.eval, Rule.ts, iha h hel hok.1 hfit.1]
    cases ts e a <;> simp [ihb h hel hok.2 hfit.2]
  | or a b iha ihb =>
    intro Γ El e h hel hok hfit
    simp only [Rule.okIn, Bool.and_eq_true] at hok
    simp only [Rule.translate, TForm.eval, Rule.ts, iha h hel hok.1 hfit.1]
    cases ts e a <;> simp [ihb h hel hok.2 hfit.2]
  | all of n each ih =>
    intro Γ El e h hel hok hfit
    simp only [Rule.okIn] at hok
    cases hE : of.elem El with
    | none => simp [hE] at hok
    | some t =>
      rw [hE] at hok
      simp only at hok
      obtain ⟨p, xs, rfl, hts, hev, hxt⟩ := quantified_array hel hE
      have hfit' : ∀ x ∈ xs, each.fits (e.bind n x) := by
        simpa [Rule.fits, hts] using hfit
      have hall := tAll_map (fun y => each.translate.eval (e.enc.bind n y)) (fun x => each.ts (e.bind n x)) xs
        (fun x hx => by
          have := ih (h.bound (hxt x hx) n) (hel.bound x n) hok (hfit' x hx)
          simpa [Env.enc_bind] using this)
      simp only [Rule.translate, TForm.eval, Rule.ts, hev, hts]
      exact hall
  | any of n each ih =>
    intro Γ El e h hel hok hfit
    simp only [Rule.okIn] at hok
    cases hE : of.elem El with
    | none => simp [hE] at hok
    | some t =>
      rw [hE] at hok
      simp only at hok
      obtain ⟨p, xs, rfl, hts, hev, hxt⟩ := quantified_array hel hE
      have hfit' : ∀ x ∈ xs, each.fits (e.bind n x) := by
        simpa [Rule.fits, hts] using hfit
      have hany := tAny_map (fun y => each.translate.eval (e.enc.bind n y)) (fun x => each.ts (e.bind n x)) xs
        (fun x hx => by
          have := ih (h.bound (hxt x hx) n) (hel.bound x n) hok (hfit' x hx)
          simpa [Env.enc_bind] using this)
      simp only [Rule.translate, TForm.eval, Rule.ts, hev, hts]
      exact hany

/-- A rule of a machine, whose schemas name no array, has the same outcome on both sides. -/
theorem Rule.agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ r : Rule, r.ok Γ = true → r.fits e → r.translate.eval e.enc = some (r.ts e) :=
  fun r hok hfit => Rule.agreeIn r h e.elemTyped_none hok hfit

/-- A name no field of a list has is looked up to nothing. -/
theorem lookup_eq_none {α : Type} (fs : List (String × α)) (k : String) (h : k ∉ fs.map Prod.fst) : lookup fs k = none := by
  induction fs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k', v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : k' ≠ k := fun hh => h.1 hh.symm
    simp [lookup, hne, ih h.2]

/-- An object written with expressions has the fields it names, in the order it names them, wherever it has a value. -/
theorem Expr.ts_rec_names (e : Env) :
    ∀ (r : Expr) {fs : List (String × Val)}, r.isRec = true → r.ts e = some (.obj fs) → fs.map Prod.fst = r.recNames
  | .emptyRec, fs, _, h => by
    simp only [Expr.ts, Option.some.injEq, Val.obj.injEq] at h
    subst h; rfl
  | .recCons k x rest, fs, hrec, h => by
    simp only [Expr.isRec] at hrec
    simp only [Expr.ts] at h
    cases hx : x.ts e with
    | none => simp [hx] at h
    | some vx =>
      cases hr : rest.ts e with
      | none => simp [hx, hr] at h
      | some vr =>
        cases vr with
        | obj gs =>
          simp only [hx, hr] at h
          by_cases hl : (lookup gs k).isNone = true
          · simp only [hl, ite_true, Option.some.injEq, Val.obj.injEq] at h
            subst h
            simp [Expr.recNames, Expr.ts_rec_names e rest hrec hr]
          · simp [hl] at h
        | bool _ => simp [hx, hr] at h
        | int _ => simp [hx, hr] at h
        | tag _ => simp [hx, hr] at h
        | null => simp [hx, hr] at h
        | arr _ => simp [hx, hr] at h
  | .term _, _, h, _ => by simp [Expr.isRec] at h
  | .choose _ _ _, _, h, _ => by simp [Expr.isRec] at h
  | .bind _ _ _, _, h, _ => by simp [Expr.isRec] at h
  | .map _ _ _, _, h, _ => by simp [Expr.isRec] at h
  | .fold _ _ _ _ _, _, h, _ => by simp [Expr.isRec] at h
  | .arith _ _ _, _, h, _ => by simp [Expr.isRec] at h

/-- An expression has the same value on both sides, with a `bind` read as the kind of its value, arithmetic on integers, and a `map` over
an array whose elements the schema names. -/
theorem Expr.agreeIn :
    ∀ (x : Expr) {Γ : Schema} {El : Elems} {e : Env}, e.Typed Γ → e.ElemTyped El → ∀ {ty : Ty}, x.tyIn Γ El = some ty → x.fits e →
      ∃ v, x.ts e = some v ∧ v.ty = ty ∧ x.translate.eval e.enc = some v.enc := by
  intro x
  induction x with
  | term t => intro Γ El e h hel ty hty hfit; exact Term.agree h hty hfit
  | bind n t b ih =>
    intro Γ El e h hel ty hty hfit
    simp only [Expr.tyIn] at hty
    cases ht : t.ty Γ with
    | none => simp [ht] at hty
    | some a =>
      rw [ht] at hty
      simp only at hty
      obtain ⟨v, hv, hvt, hve⟩ := Term.agree h ht hfit.1
      have hfit' : b.fits (e.bind n v) := by
        have := hfit.2
        simpa [hv] using this
      obtain ⟨w, hw, hwt, hwe⟩ := ih (h.bound hvt n) (hel.bound v n) hty hfit'
      exact ⟨w, by simp [Expr.ts, hv, hw], hwt, by simp [Expr.translate, TExpr.eval, hve, Env.enc_bind] at hwe ⊢; exact hwe⟩
  | map of n b ih =>
    intro Γ El e h hel ty hty hfit
    simp only [Expr.tyIn] at hty
    cases hE : of.elem El with
    | none => simp [hE] at hty
    | some t =>
      rw [hE] at hty
      simp only at hty
      cases hb : b.tyIn (Γ.bound n t) (El.bound n) with
      | none => simp [hb] at hty
      | some tb =>
        rw [hb] at hty
        simp only [Option.some.injEq] at hty
        subst hty
        obtain ⟨p, xs, rfl, hts, hev, hxt⟩ := quantified_array hel hE
        have hfit' : ∀ x ∈ xs, b.fits (e.bind n x) := by
          simpa [Expr.fits, hts] using hfit
        obtain ⟨ws, hs, ht⟩ := tMap_map (fun x => b.ts (e.bind n x)) (fun y => b.translate.eval (e.enc.bind n y)) xs
          (fun x hx => by
            obtain ⟨w, hw, -, hwe⟩ := ih (h.bound (hxt x hx) n) (hel.bound x n) hb (hfit' x hx)
            exact ⟨w, hw, by simpa [Env.enc_bind] using hwe⟩)
        refine ⟨.arr ws, by simp [Expr.ts, hts, hs], rfl, ?_⟩
        simp [Expr.translate, TExpr.eval, hev, ht, Val.enc, encList_eq]
  | fold of init a n b ihi ihb =>
    intro Γ El e h hel ty hty hfit
    simp only [Expr.tyIn] at hty
    cases hE : of.elem El with
    | none => simp [hE] at hty
    | some t =>
      rw [hE] at hty
      cases hi : init.tyIn Γ El with
      | none => simp [hi] at hty
      | some ta =>
        rw [hi] at hty
        simp only at hty
        cases hb : b.tyIn ((Γ.bound a ta).bound n t) ((El.bound a).bound n) with
        | none => simp [hb] at hty
        | some tb =>
          rw [hb] at hty
          simp only at hty
          split at hty
          · rename_i htb
            simp only [Option.some.injEq] at hty
            subst hty
            obtain ⟨htb1, -⟩ := htb
            subst htb1
            obtain ⟨p, xs, rfl, hts, hev, hxt⟩ := quantified_array hel hE
            obtain ⟨v0, hv0, hv0t, hv0e⟩ := ihi h hel hi hfit.1
            have hfit2 := hfit.2
            simp only [hts, hv0] at hfit2
            obtain ⟨v, hs, hvt, ht⟩ := tFold_agree tb
              (fun acc x => b.fits ((e.bind a acc).bind n x))
              (fun acc x => b.ts ((e.bind a acc).bind n x))
              (fun acc y => b.translate.eval ((e.enc.bind a acc).bind n y)) xs v0 hv0t hfit2
              (fun acc x hx hacc hfx => by
                obtain ⟨w, hw, hwt, hwe⟩ := ihb ((h.bound hacc a).bound (hxt x hx) n) ((hel.bound acc a).bound x n)
                  hb hfx
                exact ⟨w, hw, hwt, by simpa [Env.enc_bind] using hwe⟩)
            exact ⟨v, by simp [Expr.ts, hts, hv0, hs], hvt, by simp [Expr.translate, TExpr.eval, hev, hv0e, ht]⟩
          · simp at hty
  | arith op l r ihl ihr =>
    intro Γ El e h hel ty hty hfit
    simp only [Expr.tyIn] at hty
    split at hty
    · rename_i hlr
      simp only [Option.some.injEq] at hty
      subst hty
      obtain ⟨a, ha, hat, hae⟩ := ihl h hel hlr.1 hfit.1
      obtain ⟨b, hb, hbt, hbe⟩ := ihr h hel hlr.2 hfit.2.1
      cases a <;> simp [Val.ty] at hat
      rename_i m
      cases b <;> simp [Val.ty] at hbt
      rename_i k
      have hr : tlcInt (op.apply m k) = true := by
        have := hfit.2.2
        simp only [ha, hb] at this
        exact this.2.2
      have hs : safeInt (op.apply m k) = true := by
        simp only [tlcInt, safeInt, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
        omega
      refine ⟨.int (op.apply m k), by simp [Expr.ts, ha, hb, hs], rfl, ?_⟩
      simp [Expr.translate, TExpr.eval, hae, hbe, Val.enc, hr]
    · simp at hty
  | emptyRec =>
    intro Γ El e h hel ty hty hfit
    simp only [Expr.tyIn, Option.some.injEq] at hty
    subst hty
    exact ⟨.obj [], rfl, rfl, rfl⟩
  | recCons k x rest ihx ihr =>
    intro Γ El e h hel ty hty hfit
    simp only [Expr.tyIn] at hty
    split at hty
    · rename_i hrec
      split at hty
      · rename_i a hxa hro
        simp only [Option.some.injEq] at hty
        subst hty
        obtain ⟨vx, hvx, hvxt, hex⟩ := ihx h hel hxa hfit.1
        obtain ⟨vr, hvr, hvrt, her⟩ := ihr h hel hro hfit.2
        cases vr with
        | obj gs =>
          have hrec' := (Bool.and_eq_true _ _).mp hrec
          have hnames := Expr.ts_rec_names e rest hrec'.1 hvr
          have hk : k ∉ gs.map Prod.fst := by rw [hnames]; simpa using hrec'.2
          have hl : lookup gs k = none := lookup_eq_none gs k hk
          cases gs with
          | nil =>
            refine ⟨.obj [(k, vx)], by simp [Expr.ts, hvx, hvr, lookup], rfl, ?_⟩
            simp only [Val.enc, TVal.ofRec, encFields] at her ⊢
            simp [Expr.translate, TExpr.eval, hex, her]
          | cons g gs' =>
            refine ⟨.obj ((k, vx) :: g :: gs'), by simp [Expr.ts, hvx, hvr, hl], rfl, ?_⟩
            rw [show (Val.obj (g :: gs')).enc = TVal.record (encFields (g :: gs')) from by simp [Val.enc, ofRec_encFields_cons]] at her
            have hlk : (lookup (encFields (g :: gs')) k).isNone = true := by rw [lookup_encFields, hl]; rfl
            simp only [Expr.translate, TExpr.eval, hex, her, hlk, ite_true]
            rfl
        | bool _ => simp [Val.ty] at hvrt
        | int _ => simp [Val.ty] at hvrt
        | tag _ => simp [Val.ty] at hvrt
        | null => simp [Val.ty] at hvrt
        | arr _ => simp [Val.ty] at hvrt
      · simp at hty
    · simp at hty
  | choose c y n ihy ihn =>
    intro Γ El e h hel ty hty hfit
    simp only [Expr.tyIn] at hty
    split at hty
    · rename_i hok
      split at hty
      · rename_i a b hya hnb
        split at hty
        · rename_i hab
          simp only [Option.some.injEq] at hty
          subst hty
          subst hab
          have hc := Rule.agreeIn c h hel hok hfit.1
          obtain ⟨s1, h1, t1, e1⟩ := ihy h hel hya hfit.2.1
          obtain ⟨s2, h2, t2, e2⟩ := ihn h hel hnb hfit.2.2
          cases hcs : c.ts e
          · exact ⟨s2, by simp [Expr.ts, hcs, h2], t2, by simp [Expr.translate, TExpr.eval, hc, hcs, e2]⟩
          · exact ⟨s1, by simp [Expr.ts, hcs, h1], t1, by simp [Expr.translate, TExpr.eval, hc, hcs, e1]⟩
        · simp at hty
      · simp at hty
    · simp at hty

/-- An expression of a machine, whose schemas name no array, has the same value on both sides. -/
theorem Expr.agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ (x : Expr) {ty : Ty}, x.ty Γ = some ty → x.fits e →
      ∃ v, x.ts e = some v ∧ v.ty = ty ∧ x.translate.eval e.enc = some v.enc :=
  fun x _ hty hfit => Expr.agreeIn x h e.elemTyped_none hty hfit

/-! ### What the typing accepts and refuses -/

section examples
private def gN : Schema := fun p => if p = ⟨.state, ["n"]⟩ then some .int else if p = ⟨.state, ["flag"]⟩ then some .bool else none
private def eXs : Elems := fun p => if p = ⟨.state, ["xs"]⟩ then some .int else none
private def lx : Term := .pos ⟨.local "x", []⟩

-- `bind` reads its value as the kind that value has, and arithmetic is of integers only.
example : (Expr.bind "x" (.pos ⟨.state, ["n"]⟩) (.arith .add (.term lx) (.term (.lit (.int 1))))).ty gN = some .int := by decide
example : (Expr.arith .mul (.term (.pos ⟨.state, ["n"]⟩)) (.term (.lit (.int (-2))))).ty gN = some .int := by decide
example : (Expr.arith .add (.term (.pos ⟨.state, ["flag"]⟩)) (.term (.lit (.int 1)))).ty gN = none := by decide
-- A name is typed only inside its body, and an inner name shadows an outer one of the same name.
example : (Expr.term lx).ty gN = none := by decide
example : (Expr.bind "x" (.pos ⟨.state, ["n"]⟩) (.bind "x" (.pos ⟨.state, ["flag"]⟩) (.term lx))).ty gN = some .bool := by decide
-- `map` and the quantifiers range over an array whose elements the schema names, and refuse one it does not.
example : (Expr.map (.pos ⟨.state, ["xs"]⟩) "x" (.arith .add (.term lx) (.term (.lit (.int 1))))).tyIn gN eXs = some .arr := by decide
example : (Expr.map (.pos ⟨.state, ["ys"]⟩) "x" (.term lx)).tyIn gN eXs = none := by decide
-- `fold` starts from an integer or a boolean and every step answers the kind it started from.
private def lacc : Term := .pos ⟨.local "acc", []⟩
example : (Expr.fold (.pos ⟨.state, ["xs"]⟩) (.term (.lit (.int 0))) "acc" "x" (.arith .add (.term lacc) (.term lx))).tyIn gN eXs = some .int := by decide
example : (Expr.fold (.pos ⟨.state, ["xs"]⟩) (.term (.lit (.int 0))) "acc" "x" (.choose (.cmp .gt lx (.lit (.int 0))) (.term (.lit (.bool true))) (.term (.lit (.bool false))))).tyIn gN eXs = none := by decide
example : (Expr.fold (.pos ⟨.state, ["ys"]⟩) (.term (.lit (.int 0))) "acc" "x" (.term lacc)).tyIn gN eXs = none := by decide
example : (Rule.all (.pos ⟨.state, ["xs"]⟩) "x" (.cmp .gt lx (.lit (.int 0)))).okIn gN eXs = true := by decide
example : (Rule.any (.pos ⟨.state, ["xs"]⟩) "x" (.cmp .gt lx (.lit (.bool true)))).okIn gN eXs = false := by decide
example : (Rule.all (.pos ⟨.state, ["xs"]⟩) "x" (.cmp .gt lx (.lit (.int 0)))).ok gN = false := by decide
-- An object has one kind, whatever its fields hold; each of its fields is typed, and a name written twice is refused (TLC reads `[a |-> 1, a |-> 2]` as `Non-unique fields in constructor`).
example : (Expr.recCons "a" (.term (.pos ⟨.state, ["n"]⟩)) (.recCons "b" (.term (.lit (.bool true))) .emptyRec)).ty gN = some .obj := by decide
example : (Expr.recCons "a" (.term lx) .emptyRec).ty gN = none := by decide
example : (Expr.recCons "a" (.term (.pos ⟨.state, ["n"]⟩)) (.recCons "a" (.term (.lit (.bool true))) .emptyRec)).ty gN = none := by decide
example : (Expr.recCons "a" (.recCons "b" (.term (.pos ⟨.state, ["n"]⟩)) .emptyRec) .emptyRec).ty gN = some .obj := by decide
-- The rest of a record is another record written with expressions, not an expression that happens to answer one.
example : (Expr.recCons "a" (.term (.pos ⟨.state, ["n"]⟩)) (.term (.lit (.obj [])))).ty gN = none := by decide
example : (Expr.emptyRec).ty gN = some .obj := by decide
-- A name written twice has no value on either side, and a record with a field is written `[a |-> v]` while one with none is `{{}}`.
private def eN : Env := { state := [("n", .int 1)], command := [] }
example : (Expr.recCons "a" (.term (.pos ⟨.state, ["n"]⟩)) (.recCons "a" (.term (.lit (.int 2))) .emptyRec)).ts eN = none := by decide
example : (Expr.recCons "a" (.term (.pos ⟨.state, ["n"]⟩)) (.recCons "a" (.term (.lit (.int 2))) .emptyRec)).translate.eval eN.enc = none := by decide
example : (Expr.recCons "a" (.term (.pos ⟨.state, ["n"]⟩)) .emptyRec).translate.eval eN.enc = some (.record [("a", .int 1)]) := by rfl
example : Expr.emptyRec.translate.eval eN.enc = some .emptyObject := by rfl
end examples

end ChiselTla
