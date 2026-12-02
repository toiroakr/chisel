import ChiselTla.Core

/-!
# The translation agrees with what TypeScript computes

For a rule or an expression `Compiler` accepts (`Rule.ok`, `Expr.ty`) over a state and a command that
keep what the schemas promise (`Env.Typed`), the translated TLA+ is defined and means what TypeScript computes.
-/
namespace ChiselTla

theorem Scalar.enc_read (e : Env) (p : Pos) : e.enc.read p = (e.read p).map Scalar.enc := by
  obtain ⟨r, f⟩ := p
  cases r
  · exact lookup_map Scalar.enc e.state f
  · exact lookup_map Scalar.enc e.command f

/-- The sum of the parts is the same on both sides, and defined, when every part is an integer field. -/
theorem sumParts_agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ parts : List Part, parts.all (fun p => Γ p.pos == some .int) = true →
      ∃ n, sumParts e parts = some n ∧ tsumParts e.enc parts = some n := by
  intro parts
  induction parts with
  | nil => intro _; exact ⟨0, rfl, rfl⟩
  | cons p rest ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    obtain ⟨m, hm, hm'⟩ := ih hall.2
    obtain ⟨s, hs, hty⟩ := h p.pos .int hall.1
    cases s with
    | int n =>
      refine ⟨p.coef * n + m, ?_, ?_⟩
      · simp [sumParts, hs, hm]
      · simp [tsumParts, Scalar.enc_read, hs, Scalar.enc, hm']
    | bool b => simp [Scalar.ty] at hty
    | tag t => simp [Scalar.ty] at hty

/-- A term has the same value on both sides. -/
theorem Term.agree {Γ : Schema} {e : Env} (h : e.Typed Γ) {t : Term} {ty : Ty}
    (ht : t.ty Γ = some ty) :
    ∃ s, t.ts e = some s ∧ s.ty = ty ∧ t.translate.eval e.enc = some s.enc := by
  cases t with
  | lit v =>
    simp only [Term.ty, Option.some.injEq] at ht
    exact ⟨v, rfl, ht, rfl⟩
  | pos p =>
    obtain ⟨s, hs, hty⟩ := h p ty ht
    refine ⟨s, hs, hty, ?_⟩
    simp only [Term.translate, TTerm.eval]
    rw [Scalar.enc_read, hs]
    rfl
  | linear parts c =>
    simp only [Term.ty] at ht
    split at ht
    · rename_i hall
      simp only [Option.some.injEq] at ht
      subst ht
      obtain ⟨n, hn, hn'⟩ := sumParts_agree h parts hall
      exact ⟨.int (n + c), by simp [Term.ts, hn], rfl, by simp [Term.translate, TTerm.eval, hn', Scalar.enc]⟩
    · simp at ht

/-- Equality of encoded values is equality of values read the way `ordering` reads them. -/
theorem Scalar.enc_eq (a b : Scalar) :
    decide (a.enc = b.enc) = decide (ordering a b = some 0) := by
  cases a <;> cases b <;> simp [Scalar.enc, ordering] <;> omega

/-- A comparison has the same outcome on both sides. -/
theorem Op.agree (op : Op) (a b : Scalar)
    (h : op = .eq ∨ op = .ne ∨ (a.ty = .int ∧ b.ty = .int)) :
    op.tla a.enc b.enc = some (op.ts (ordering a b)) := by
  cases op
  case eq => simp [Op.tla, Op.ts, Scalar.enc_eq]
  case ne => simp [Op.tla, Op.ts, Scalar.enc_eq]
  all_goals
    rcases h with h | h | ⟨ha, hb⟩
    all_goals first | cases h | skip
    cases a <;> cases b <;> simp_all [Scalar.ty, Scalar.enc, ordering, Op.tla, Op.ts] <;> omega

/-- A rule has the same outcome on both sides. -/
theorem Rule.agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ r : Rule, r.ok Γ = true → r.translate.eval e.enc = some (r.ts e) := by
  intro r
  induction r with
  | cmp op l r =>
    intro hok
    -- What `Rule.ok` says: both sides are typed, and an order is between integers.
    have key : ∃ tl tr, l.ty Γ = some tl ∧ r.ty Γ = some tr ∧
        (op = .eq ∨ op = .ne ∨ (tl = .int ∧ tr = .int)) := by
      cases op
      all_goals simp only [Rule.ok, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hok
      case eq =>
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hok
        exact ⟨a, b, ha, hb, Or.inl rfl⟩
      case ne =>
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hok
        exact ⟨a, b, ha, hb, Or.inr (Or.inl rfl)⟩
      all_goals exact ⟨.int, .int, hok.1, hok.2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨tl, tr, hl, hr, hop⟩ := key
    obtain ⟨a, ha, hat, hae⟩ := Term.agree h hl
    obtain ⟨b, hb, hbt, hbe⟩ := Term.agree h hr
    have hcmp := Op.agree op a b (by
      rcases hop with k | k | ⟨k1, k2⟩
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr ⟨hat.trans k1, hbt.trans k2⟩))
    simp [Rule.translate, TForm.eval, Rule.ts, hae, hbe, ha, hb, hcmp]
  | not r ih =>
    intro hok
    simp only [Rule.ok] at hok
    simp [Rule.translate, TForm.eval, Rule.ts, ih hok]
  | and a b iha ihb =>
    intro hok
    simp only [Rule.ok, Bool.and_eq_true] at hok
    simp [Rule.translate, TForm.eval, Rule.ts, iha hok.1, ihb hok.2]
  | or a b iha ihb =>
    intro hok
    simp only [Rule.ok, Bool.and_eq_true] at hok
    simp [Rule.translate, TForm.eval, Rule.ts, iha hok.1, ihb hok.2]

/-- An expression has the same value on both sides. -/
theorem Expr.agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ (x : Expr) {ty : Ty}, x.ty Γ = some ty →
      ∃ s, x.ts e = some s ∧ s.ty = ty ∧ x.translate.eval e.enc = some s.enc := by
  intro x
  induction x with
  | term t => intro ty hty; exact Term.agree h hty
  | choose c y n ihy ihn =>
    intro ty hty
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
          have hc := Rule.agree h c hok
          obtain ⟨s1, h1, t1, e1⟩ := ihy hya
          obtain ⟨s2, h2, t2, e2⟩ := ihn hnb
          cases hcs : c.ts e
          · exact ⟨s2, by simp [Expr.ts, hcs, h2], t2, by simp [Expr.translate, TExpr.eval, hc, hcs, e2]⟩
          · exact ⟨s1, by simp [Expr.ts, hcs, h1], t1, by simp [Expr.translate, TExpr.eval, hc, hcs, e1]⟩
        · simp at hty
      · simp at hty
    · simp at hty

end ChiselTla
