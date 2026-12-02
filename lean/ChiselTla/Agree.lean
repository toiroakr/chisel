import ChiselTla.Core
import ChiselTla.Equal

/-!
# The translation agrees with what TypeScript computes

For a rule or an expression of the typed fragment (`Rule.ok`, `Expr.ty`: narrower than what `Compiler` accepts, which also writes
quantifiers, `bind`, `map` and arithmetic, covered by the soundness results of `Sound.lean` and the translation validation) over a state
and a command that keep what the schemas promise (`Env.Typed`) and whose linear terms stay in range (`Term.fits`), the translated TLA+ is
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
theorem Op.agree (op : Op) (a b : Val)
    (h : ((op = .eq ∨ op = .ne) ∧ a.ty = b.ty ∧ a.ty ≠ .obj ∧ a.ty ≠ .arr) ∨ ((op = .eq ∨ op = .ne) ∧ (a.ty = .null ∨ b.ty = .null)) ∨
      (a.ty = .int ∧ b.ty = .int)) :
    op.tla a.enc b.enc = some (op.ts (ordering a b) (a.alike b)) := by
  rcases h with ⟨hop, hab, hne, hna⟩ | ⟨hop, hn⟩ | ⟨ha, hb⟩
  · rcases hop with rfl | rfl
    · simp [Op.tla, Op.ts, same_complete a b hab hne hna]
    · simp [Op.tla, Op.ts, same_complete a b hab hne hna]
  · rcases hop with rfl | rfl
    · simp [Op.tla, Op.ts, same_null a b hn]
    · simp [Op.tla, Op.ts, same_null a b hn]
  · cases a <;> simp [Val.ty] at ha
    cases b <;> simp [Val.ty] at hb
    cases op <;> simp [Val.enc, Op.tla, Op.ts, TVal.same, TVal.tkind, TVal.compat, TVal.deepEq, ordering, Val.alike, Val.deepEq] <;> omega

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

/-- A rule has the same outcome on both sides. -/
theorem Rule.agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ r : Rule, r.ok Γ = true → r.fits e → r.translate.eval e.enc = some (r.ts e) := by
  intro r
  induction r with
  | cmp op l r =>
    intro hok hfit
    -- What `Rule.ok` says: both sides are typed, an equality is between values of one kind that is not a record
    -- or an array (or has null on a side, which TLC compares with every kind), and an order is between integers.
    have key : ∃ tl tr, l.ty Γ = some tl ∧ r.ty Γ = some tr ∧
        (((op = .eq ∨ op = .ne) ∧ tl = tr ∧ tl ≠ .obj ∧ tl ≠ .arr) ∨ ((op = .eq ∨ op = .ne) ∧ (tl = .null ∨ tr = .null)) ∨
          (tl = .int ∧ tr = .int)) := by
      by_cases hop : op = .eq ∨ op = .ne
      · obtain ⟨a, b, hl, hr, hk⟩ := ok_eq_ty hop hok
        rcases hk with ⟨hab, hno, hna⟩ | hk | hk
        · exact ⟨a, b, hl, hr, Or.inl ⟨hop, hab, hno, hna⟩⟩
        · exact ⟨a, b, hl, hr, Or.inr (Or.inl ⟨hop, Or.inl hk⟩)⟩
        · exact ⟨a, b, hl, hr, Or.inr (Or.inl ⟨hop, Or.inr hk⟩)⟩
      · have hord : Rule.ok Γ (.cmp op l r) = (l.ty Γ == some .int && r.ty Γ == some .int) := by
          cases op <;> simp_all [Rule.ok]
        rw [hord] at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨.int, .int, hok.1, hok.2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨tl, tr, hl, hr, hop⟩ := key
    obtain ⟨a, ha, hat, hae⟩ := Term.agree h hl hfit.1
    obtain ⟨b, hb, hbt, hbe⟩ := Term.agree h hr hfit.2
    have hcmp := Op.agree op a b (by
      rcases hop with ⟨k, k1, k2⟩ | ⟨k, k1⟩ | ⟨k1, k2⟩
      · exact Or.inl ⟨k, hat.trans (k1.trans hbt.symm), by rw [hat]; exact k2⟩
      · refine Or.inr (Or.inl ⟨k, ?_⟩)
        rcases k1 with k1 | k1
        · exact Or.inl (hat.trans k1)
        · exact Or.inr (hbt.trans k1)
      · exact Or.inr (Or.inr ⟨hat.trans k1, hbt.trans k2⟩))
    simp [Rule.translate, TForm.eval, Rule.ts, hae, hbe, ha, hb, hcmp]
  | not r ih =>
    intro hok hfit
    simp only [Rule.ok] at hok
    simp [Rule.translate, TForm.eval, Rule.ts, ih hok hfit]
  | and a b iha ihb =>
    intro hok hfit
    simp only [Rule.ok, Bool.and_eq_true] at hok
    simp only [Rule.translate, TForm.eval, Rule.ts, iha hok.1 hfit.1]
    cases ts e a <;> simp [ihb hok.2 hfit.2]
  | or a b iha ihb =>
    intro hok hfit
    simp only [Rule.ok, Bool.and_eq_true] at hok
    simp only [Rule.translate, TForm.eval, Rule.ts, iha hok.1 hfit.1]
    cases ts e a <;> simp [ihb hok.2 hfit.2]
  | all of n each ih => intro hok _; simp [Rule.ok] at hok
  | any of n each ih => intro hok _; simp [Rule.ok] at hok

/-- An expression has the same value on both sides. -/
theorem Expr.agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ (x : Expr) {ty : Ty}, x.ty Γ = some ty → x.fits e →
      ∃ v, x.ts e = some v ∧ v.ty = ty ∧ x.translate.eval e.enc = some v.enc := by
  intro x
  induction x with
  | term t => intro ty hty hfit; exact Term.agree h hty hfit
  | bind n t b ih => intro ty hty _; simp [Expr.ty] at hty
  | map of n b ih => intro ty hty _; simp [Expr.ty] at hty
  | arith op l r ihl ihr => intro ty hty _; simp [Expr.ty] at hty
  | choose c y n ihy ihn =>
    intro ty hty hfit
    simp only [Expr.ty] at hty
    split at hty
    · rename_i hok
      split at hty
      · rename_i a b hya hnb
        split at hty
        · rename_i hab
          simp only [Option.some.injEq] at hty
          subst hty
          subst hab
          have hc := Rule.agree h c hok hfit.1
          obtain ⟨s1, h1, t1, e1⟩ := ihy hya hfit.2.1
          obtain ⟨s2, h2, t2, e2⟩ := ihn hnb hfit.2.2
          cases hcs : c.ts e
          · exact ⟨s2, by simp [Expr.ts, hcs, h2], t2, by simp [Expr.translate, TExpr.eval, hc, hcs, e2]⟩
          · exact ⟨s1, by simp [Expr.ts, hcs, h1], t1, by simp [Expr.translate, TExpr.eval, hc, hcs, e1]⟩
        · simp at hty
      · simp at hty
    · simp at hty

end ChiselTla
