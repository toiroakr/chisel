import ChiselTla.Core
import ChiselTla.Agree
import ChiselTla.Machine

/-!
# What TLC computes is what TypeScript computes

Soundness needs no typing: wherever the translated TLA+ is defined (TLC evaluates it without error), TypeScript computes
the value it writes. A read of a field that is not there, an order of values that are not integers and `=` of values of
different kinds mean nothing in TLA+, so they are never a defined TLA+ value that differs from what TypeScript computes.

Completeness (where TypeScript computes a value, TLA+ is defined) is what the translation validation of
`src/tla-validate.ts` checks, pair by pair, for the states a machine reaches; `Machine.Complete` is that statement.
`Machine.complete_of_wf` shows the schemas' promise gives it without running the validation.
-/
namespace ChiselTla

/-- A defined sum in TLA+ is the sum TypeScript computes. -/
theorem tsumParts_sound {e : Env} :
    ∀ (parts : List Part) {n : Int}, tsumParts e.enc parts = some n → sumParts e parts = some n := by
  intro parts
  induction parts with
  | nil => intro n h; simpa [tsumParts, sumParts] using h
  | cons p rest ih =>
    intro n h
    simp only [tsumParts, Env.enc_read] at h
    cases hr : e.read p.pos with
    | none => simp [hr] at h
    | some v =>
      cases v with
      | int k =>
        cases hs : tsumParts e.enc rest with
        | none => simp [hr, hs, Val.enc] at h
        | some m =>
          simp only [hr, hs, Option.map, Val.enc] at h
          simp only [Option.some.injEq] at h
          simp [sumParts, hr, ih hs, h]
      | bool _ => simp [hr, Val.enc] at h
      | tag _ => simp [hr, Val.enc] at h
      | null => simp [hr, Val.enc] at h
      | obj _ => simp [hr, Val.enc] at h

theorem Term.sound {e : Env} {t : Term} {w : TVal} (h : t.translate.eval e.enc = some w) :
    ∃ v, t.ts e = some v ∧ v.enc = w := by
  cases t with
  | lit v =>
    simp only [Term.translate, TTerm.eval, Option.some.injEq] at h
    exact ⟨v, rfl, h⟩
  | pos p =>
    simp only [Term.translate, TTerm.eval, Env.enc_read] at h
    cases hr : e.read p with
    | none => simp [hr] at h
    | some v =>
      simp only [hr, Option.map, Option.some.injEq] at h
      exact ⟨v, hr, h⟩
  | linear parts c =>
    simp only [Term.translate, TTerm.eval] at h
    cases hs : tsumParts e.enc parts with
    | none => simp [hs] at h
    | some n =>
      simp only [hs, Option.map, Option.some.injEq] at h
      exact ⟨.int (n + c), by simp [Term.ts, tsumParts_sound parts hs], by rw [← h]; rfl⟩

/-- A defined comparison in TLA+ has the outcome TypeScript computes. -/
theorem Op.sound (op : Op) (a b : Val) {r : Bool} (h : op.tla a.enc b.enc = some r) :
    op.ts (ordering a b) (a.alike b) = r := by
  cases op <;> cases a <;> cases b <;>
    simp_all [Val.enc, Op.tla, Op.ts, TVal.same, ordering, Val.alike] <;>
    first | (cases r <;> simp_all <;> omega) | (split <;> simp_all)

theorem Rule.sound {e : Env} :
    ∀ (r : Rule) {b : Bool}, r.translate.eval e.enc = some b → r.ts e = b := by
  intro r
  induction r with
  | cmp op l r =>
    intro b h
    simp only [Rule.translate, TForm.eval] at h
    cases hl : (l.translate.eval e.enc) with
    | none => simp [hl] at h
    | some a' =>
      cases hr : (r.translate.eval e.enc) with
      | none => simp [hl, hr] at h
      | some b' =>
        simp only [hl, hr] at h
        obtain ⟨a, ha, rfl⟩ := Term.sound hl
        obtain ⟨c, hc, rfl⟩ := Term.sound hr
        simp [Rule.ts, ha, hc, Op.sound op a c h]
  | not r ih =>
    intro b h
    simp only [Rule.translate, TForm.eval] at h
    cases hx : r.translate.eval e.enc with
    | none => simp [hx] at h
    | some x => simp only [hx, Option.map, Option.some.injEq] at h; simp [Rule.ts, ih hx, ← h]
  | and a b iha ihb =>
    intro z h
    simp only [Rule.translate, TForm.eval] at h
    cases hx : a.translate.eval e.enc with
    | none => simp [hx] at h
    | some x =>
      cases hy : b.translate.eval e.enc with
      | none => simp [hx, hy] at h
      | some y =>
        simp [hx, hy] at h
        subst h
        simp [Rule.ts, iha hx, ihb hy]
  | or a b iha ihb =>
    intro z h
    simp only [Rule.translate, TForm.eval] at h
    cases hx : a.translate.eval e.enc with
    | none => simp [hx] at h
    | some x =>
      cases hy : b.translate.eval e.enc with
      | none => simp [hx, hy] at h
      | some y =>
        simp [hx, hy] at h
        subst h
        simp [Rule.ts, iha hx, ihb hy]

theorem Expr.sound {e : Env} :
    ∀ (x : Expr) {w : TVal}, x.translate.eval e.enc = some w → ∃ v, x.ts e = some v ∧ v.enc = w := by
  intro x
  induction x with
  | term t => intro w h; exact Term.sound h
  | choose c y n ihy ihn =>
    intro w h
    simp only [Expr.translate, TExpr.eval] at h
    cases hc : c.translate.eval e.enc with
    | none => simp [hc] at h
    | some b =>
      have hts := Rule.sound c hc
      cases b
      · simp only [hc] at h
        obtain ⟨v, hv, hw⟩ := ihn h
        exact ⟨v, by simp [Expr.ts, hts, hv], hw⟩
      · simp only [hc] at h
        obtain ⟨v, hv, hw⟩ := ihy h
        exact ⟨v, by simp [Expr.ts, hts, hv], hw⟩

theorem tevalFields_sound {e : Env} :
    ∀ (u : List (String × Expr)) {t : TRec},
      tevalFields e.enc (u.map (fun p => (p.1, p.2.translate))) = some t →
        ∃ r, evalFields e u = some r ∧ encFields r = t := by
  intro u
  induction u with
  | nil => intro t h; simp only [List.map, tevalFields, Option.some.injEq] at h; exact ⟨[], rfl, h⟩
  | cons p rest ih =>
    intro t h
    obtain ⟨k, x⟩ := p
    simp only [List.map, tevalFields] at h
    cases hx : x.translate.eval e.enc with
    | none => simp [hx] at h
    | some w =>
      cases hr : tevalFields e.enc (rest.map (fun p => (p.1, p.2.translate))) with
      | none => simp [hx, hr] at h
      | some t' =>
        simp only [hx, hr, Option.some.injEq] at h
        obtain ⟨v, hv, hw⟩ := Expr.sound x hx
        obtain ⟨r, hr1, hr2⟩ := ih hr
        exact ⟨(k, v) :: r, by simp [evalFields, hv, hr1], by rw [← h, ← hw, ← hr2]; rfl⟩

/-- Where TypeScript computes the next state of a reachable state, so does TLA+: what the translation validation checks of
every pair of a reachable state and a command. -/
def Machine.Complete (m : Machine) : Prop :=
  ∀ s, Reach m s → ∀ c ∈ m.commands, ∀ r, evalFields ⟨s, c⟩ m.update = some r →
    tevalFields ⟨encFields s, encFields c⟩ (m.translate).update = some (encFields r)

/-- The schemas' promise gives it without running the validation. -/
theorem Machine.complete_of_wf {m : Machine} {Γ : Schema} (wf : m.Wf Γ) : m.Complete := by
  intro s hs c hc r hr
  obtain ⟨r', hr1, hr2⟩ := evalFields_agree (wf.typed s (hs.mem wf) c hc) m.update wf.update_typed
  rw [hr] at hr1
  have : r' = r := (Option.some.inj hr1).symm
  subst this
  exact hr2

/-- Every state TLC reaches is the writing of a state TypeScript reaches. No typing is needed. -/
theorem reach_backward_sound {m : Machine} {t : TRec} (h : TReach m.translate t) :
    ∃ s, Reach m s ∧ encFields s = t := by
  induction h with
  | init ht =>
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp ht
    exact ⟨s, Reach.init hs, hse⟩
  | @step t c t' hrt hc he ht' ih =>
    obtain ⟨s, hrs, hse⟩ := ih
    obtain ⟨c0, hc0, hce⟩ := List.mem_map.mp hc
    subst hse
    subst hce
    obtain ⟨r, hr1, hr2⟩ := tevalFields_sound (e := ⟨s, c0⟩) m.update he
    subst hr2
    obtain ⟨s3, hs3, hs3e⟩ := List.mem_map.mp ht'
    have : s3 = r := encFields_inj s3 r hs3e
    subst this
    exact ⟨s3, Reach.step hrs hc0 hr1 hs3, rfl⟩

/-- Every state TypeScript reaches is the writing of a state TLC reaches, once the validation passes. -/
theorem reach_forward_complete {m : Machine} (hc : m.Complete) {s : Rec} (h : Reach m s) :
    TReach m.translate (encFields s) := by
  induction h with
  | init hs => exact TReach.init (List.mem_map_of_mem hs)
  | @step s c s' hrs hc' he hs' ih =>
    exact TReach.step ih (List.mem_map_of_mem hc') (hc s hrs c hc' s' he) (List.mem_map_of_mem hs')

/-- What `checkMachineTla` reports as held is true of the machine TypeScript runs. -/
theorem held_sound {m : Machine} (hc : m.Complete)
    (h : ∀ t, TReach m.translate t → ∀ f ∈ m.translate.invariants, f.eval ⟨t, []⟩ = some true) :
    ∀ s, Reach m s → ∀ r ∈ m.invariants, r.ts ⟨s, []⟩ = true := by
  intro s hs r hr
  have h1 := h _ (reach_forward_complete hc hs) r.translate (List.mem_map_of_mem hr)
  exact Rule.sound r (e := ⟨s, []⟩) h1

/-- What `checkMachineTla` reports as broken is true of the machine TypeScript runs: no completeness is needed. -/
theorem broken_sound {m : Machine} {t : TRec} (ht : TReach m.translate t) {f : TForm}
    (hf : f ∈ m.translate.invariants) (hb : f.eval ⟨t, []⟩ = some false) :
    ∃ s, Reach m s ∧ ∃ r ∈ m.invariants, r.ts ⟨s, []⟩ = false := by
  obtain ⟨s, hs, hse⟩ := reach_backward_sound ht
  subst hse
  obtain ⟨r, hr, hfr⟩ := List.mem_map.mp hf
  subst hfr
  exact ⟨s, hs, r, hr, Rule.sound r (e := ⟨s, []⟩) hb⟩

end ChiselTla
