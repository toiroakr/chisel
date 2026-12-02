import ChiselTla.Core
import ChiselTla.Equal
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
      | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [hr, h'] at h
      | arr _ => simp [hr, Val.enc] at h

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
  | length p =>
    simp only [Term.translate, TTerm.eval, Env.enc_read] at h
    cases hr : e.read p with
    | none => simp [hr] at h
    | some v =>
      cases v with
      | arr xs =>
        simp only [hr, Option.map, Val.enc, encList_eq, Option.some.injEq] at h
        exact ⟨.int xs.length, by simp [Term.ts, hr], by rw [← h]; simp [Val.enc]⟩
      | bool _ => simp [hr, Val.enc] at h
      | int _ => simp [hr, Val.enc] at h
      | tag _ => simp [hr, Val.enc] at h
      | null => simp [hr, Val.enc] at h
      | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [hr, h'] at h

/-- A defined order in TLA+ is between integers. -/
theorem tla_order (op : Op) (hop : op ≠ .eq ∧ op ≠ .ne) (a b : Val) {r : Bool}
    (h : op.tla a.enc b.enc = some r) : ∃ x y, a = .int x ∧ b = .int y := by
  cases op
  · exact absurd rfl hop.1
  · exact absurd rfl hop.2
  all_goals
    cases ha : a.enc <;> cases hb : b.enc <;> first
      | exact ⟨_, _, enc_eq_int a _ ha, enc_eq_int b _ hb⟩
      | (simp [Op.tla, ha, hb] at h)

/-- A defined comparison in TLA+ has the outcome TypeScript computes. -/
theorem Op.sound (op : Op) (a b : Val) {r : Bool} (h : op.tla a.enc b.enc = some r) :
    op.ts (ordering a b) (a.alike b) = r := by
  cases op
  · simp only [Op.tla] at h
    simp [Op.ts, same_sound a b h]
  · simp only [Op.tla] at h
    cases hs : TVal.same a.enc b.enc with
    | none => simp [hs] at h
    | some x =>
      simp only [hs, Option.map, Option.some.injEq] at h
      simp [Op.ts, same_sound a b hs, ← h]
  all_goals
    obtain ⟨x, y, rfl, rfl⟩ := tla_order _ ⟨(by intro hh; cases hh), (by intro hh; cases hh)⟩ a b h
    simp only [Val.enc, Op.tla, Option.some.injEq] at h
    subst h
    simp [Op.ts, ordering]
    try omega

theorem Env.enc_bind (e : Env) (n : String) (x : Val) : (e.bind n x).enc = e.enc.bind n x.enc := by
  simp [Env.enc, Env.bind, TEnv.bind, encFields]

theorem tAll_sound (f : TVal → Option Bool) (g : Val → Bool)
    (hfg : ∀ x b, f x.enc = some b → g x = b) :
    ∀ (xs : List Val) (b : Bool), tAll f (encList xs) = some b → xs.all g = b := by
  intro xs
  induction xs with
  | nil => intro b h; simp [encList, tAll] at h; simp [h]
  | cons x rest ih =>
    intro b h
    simp only [encList, tAll] at h
    cases hx : f x.enc with
    | none => simp [hx] at h
    | some a =>
      cases hr : tAll f (encList rest) with
      | none => simp [hx, hr] at h
      | some r =>
        simp only [hx, hr, Option.some.injEq] at h
        subst h
        simp [List.all_cons, hfg x a hx, ih r hr]

theorem tAny_sound (f : TVal → Option Bool) (g : Val → Bool)
    (hfg : ∀ x b, f x.enc = some b → g x = b) :
    ∀ (xs : List Val) (b : Bool), tAny f (encList xs) = some b → xs.any g = b := by
  intro xs
  induction xs with
  | nil => intro b h; simp [encList, tAny] at h; simp [h]
  | cons x rest ih =>
    intro b h
    simp only [encList, tAny] at h
    cases hx : f x.enc with
    | none => simp [hx] at h
    | some a =>
      cases hr : tAny f (encList rest) with
      | none => simp [hx, hr] at h
      | some r =>
        simp only [hx, hr, Option.some.injEq] at h
        subst h
        simp [List.any_cons, hfg x a hx, ih r hr]

theorem Rule.sound :
    ∀ (r : Rule) (e : Env) {b : Bool}, r.translate.eval e.enc = some b → r.ts e = b := by
  intro r
  induction r with
  | cmp op l r =>
    intro e b h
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
    intro e b h
    simp only [Rule.translate, TForm.eval] at h
    cases hx : r.translate.eval e.enc with
    | none => simp [hx] at h
    | some x => simp only [hx, Option.map, Option.some.injEq] at h; simp [Rule.ts, ih e hx, ← h]
  | and a b iha ihb =>
    intro e z h
    simp only [Rule.translate, TForm.eval] at h
    cases hx : a.translate.eval e.enc with
    | none => simp [hx] at h
    | some x =>
      cases hy : b.translate.eval e.enc with
      | none => simp [hx, hy] at h
      | some y =>
        simp [hx, hy] at h
        subst h
        simp [Rule.ts, iha e hx, ihb e hy]
  | or a b iha ihb =>
    intro e z h
    simp only [Rule.translate, TForm.eval] at h
    cases hx : a.translate.eval e.enc with
    | none => simp [hx] at h
    | some x =>
      cases hy : b.translate.eval e.enc with
      | none => simp [hx, hy] at h
      | some y =>
        simp [hx, hy] at h
        subst h
        simp [Rule.ts, iha e hx, ihb e hy]
  | all of n each ih =>
    intro e b h
    simp only [Rule.translate, TForm.eval] at h
    cases ho : of.translate.eval e.enc with
    | none => simp [ho] at h
    | some w =>
      obtain ⟨v, hv, hw⟩ := Term.sound ho
      cases v with
      | arr xs =>
        subst hw
        simp only [ho, Val.enc] at h
        simp only [Rule.ts, hv]
        exact tAll_sound _ _ (fun x b' hb => by
          rw [← Env.enc_bind] at hb
          exact ih (e.bind n x) hb) xs b h
      | bool _ => subst hw; simp [ho, Val.enc] at h
      | int _ => subst hw; simp [ho, Val.enc] at h
      | tag _ => subst hw; simp [ho, Val.enc] at h
      | null => subst hw; simp [ho, Val.enc] at h
      | obj fs => subst hw; rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [ho, h'] at h
  | any of n each ih =>
    intro e b h
    simp only [Rule.translate, TForm.eval] at h
    cases ho : of.translate.eval e.enc with
    | none => simp [ho] at h
    | some w =>
      obtain ⟨v, hv, hw⟩ := Term.sound ho
      cases v with
      | arr xs =>
        subst hw
        simp only [ho, Val.enc] at h
        simp only [Rule.ts, hv]
        exact tAny_sound _ _ (fun x b' hb => by
          rw [← Env.enc_bind] at hb
          exact ih (e.bind n x) hb) xs b h
      | bool _ => subst hw; simp [ho, Val.enc] at h
      | int _ => subst hw; simp [ho, Val.enc] at h
      | tag _ => subst hw; simp [ho, Val.enc] at h
      | null => subst hw; simp [ho, Val.enc] at h
      | obj fs => subst hw; rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [ho, h'] at h

theorem tMap_sound (f : TVal → Option TVal) (g : Val → Option Val)
    (hfg : ∀ x w, f x.enc = some w → ∃ v, g x = some v ∧ v.enc = w) :
    ∀ (xs : List Val) {ys : List TVal}, tMap f (encList xs) = some ys →
      ∃ zs, sMap g xs = some zs ∧ encList zs = ys := by
  intro xs
  induction xs with
  | nil => intro ys h; simp only [encList, tMap, Option.some.injEq] at h; exact ⟨[], rfl, h⟩
  | cons x rest ih =>
    intro ys h
    simp only [encList, tMap] at h
    cases hx : f x.enc with
    | none => simp [hx] at h
    | some a =>
      cases hr : tMap f (encList rest) with
      | none => simp [hx, hr] at h
      | some r =>
        simp only [hx, hr, Option.some.injEq] at h
        obtain ⟨v, hv, hva⟩ := hfg x a hx
        obtain ⟨zs, hzs, hzs'⟩ := ih hr
        exact ⟨v :: zs, by simp [sMap, hv, hzs], by rw [← h, ← hva, ← hzs']; simp [encList]⟩

theorem Expr.sound :
    ∀ (x : Expr) (e : Env) {w : TVal}, x.translate.eval e.enc = some w → ∃ v, x.ts e = some v ∧ v.enc = w := by
  intro x
  induction x with
  | term t => intro e w h; exact Term.sound h
  | choose c y n ihy ihn =>
    intro e w h
    simp only [Expr.translate, TExpr.eval] at h
    cases hc : c.translate.eval e.enc with
    | none => simp [hc] at h
    | some b =>
      have hts := Rule.sound c e hc
      cases b
      · simp only [hc] at h
        obtain ⟨v, hv, hw⟩ := ihn e h
        exact ⟨v, by simp [Expr.ts, hts, hv], hw⟩
      · simp only [hc] at h
        obtain ⟨v, hv, hw⟩ := ihy e h
        exact ⟨v, by simp [Expr.ts, hts, hv], hw⟩
  | bind n t b ih =>
    intro e w h
    simp only [Expr.translate, TExpr.eval] at h
    cases ht : t.translate.eval e.enc with
    | none => simp [ht] at h
    | some u =>
      obtain ⟨v, hv, hvu⟩ := Term.sound ht
      subst hvu
      simp only [ht] at h
      rw [← Env.enc_bind] at h
      obtain ⟨v', hv', hw⟩ := ih (e.bind n v) h
      exact ⟨v', by simp [Expr.ts, hv, hv'], hw⟩
  | arith op l r ihl ihr =>
    intro e w h
    simp only [Expr.translate, TExpr.eval] at h
    cases hl : l.translate.eval e.enc with
    | none => simp [hl] at h
    | some wl =>
      cases hr : r.translate.eval e.enc with
      | none => simp [hl, hr] at h
      | some wr =>
        simp only [hl, hr] at h
        obtain ⟨vl, hvl, hwl⟩ := ihl e hl
        obtain ⟨vr, hvr, hwr⟩ := ihr e hr
        subst hwl
        subst hwr
        cases hal : vl.enc with
        | int a =>
          cases har : vr.enc with
          | int b =>
            rw [enc_eq_int vl a hal] at hvl
            rw [enc_eq_int vr b har] at hvr
            simp only [hal, har] at h
            by_cases hz : tlcInt (op.apply a b) = true
            · simp only [hz, if_true, Option.some.injEq] at h
              have hs : safeInt (op.apply a b) = true := by
                simp only [tlcInt, safeInt, Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
                omega
              exact ⟨.int (op.apply a b), by simp [Expr.ts, hvl, hvr, hs], by rw [← h]; rfl⟩
            · simp [hz] at h
          | bool _ => simp [hal, har] at h
          | str _ => simp [hal, har] at h
          | emptySet => simp [hal, har] at h
          | emptyObject => simp [hal, har] at h
          | record _ => simp [hal, har] at h
          | seq _ => simp [hal, har] at h
        | bool _ => simp [hal] at h
        | str _ => simp [hal] at h
        | emptySet => simp [hal] at h
        | emptyObject => simp [hal] at h
        | record _ => simp [hal] at h
        | seq _ => simp [hal] at h
  | map of n b ih =>
    intro e w h
    simp only [Expr.translate, TExpr.eval] at h
    cases ho : of.translate.eval e.enc with
    | none => simp [ho] at h
    | some u =>
      obtain ⟨v, hv, hvu⟩ := Term.sound ho
      subst hvu
      cases v with
      | arr xs =>
        simp only [ho, Val.enc] at h
        cases hm : tMap (fun x => b.translate.eval (e.enc.bind n x)) (encList xs) with
        | none => simp [hm] at h
        | some ys =>
          simp only [hm, Option.map, Option.some.injEq] at h
          obtain ⟨zs, hzs, hzs'⟩ := tMap_sound _ (fun x => b.ts (e.bind n x))
            (fun x w' hx => by rw [← Env.enc_bind] at hx; exact ih (e.bind n x) hx) xs hm
          exact ⟨.arr zs, by simp [Expr.ts, hv, hzs], by rw [← h, ← hzs']; simp [Val.enc]⟩
      | bool _ => simp [ho, Val.enc] at h
      | int _ => simp [ho, Val.enc] at h
      | tag _ => simp [ho, Val.enc] at h
      | null => simp [ho, Val.enc] at h
      | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [ho, h'] at h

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
        obtain ⟨v, hv, hw⟩ := Expr.sound x e hx
        obtain ⟨r, hr1, hr2⟩ := ih hr
        exact ⟨(k, v) :: r, by simp [evalFields, hv, hr1], by rw [← h, ← hw, ← hr2]; rfl⟩

/-- Where TypeScript computes the next state of a reachable state, so does TLA+: what the translation validation checks of
every pair of a reachable state and a command. -/
def Machine.Complete (m : Machine) : Prop :=
  ∀ s, Reach m s → ∀ c ∈ m.commands, ∀ r, evalFields { state := s, command := c } m.update = some r →
    tevalFields { state := encFields s, command := encFields c } (m.translate).update = some (encFields r)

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
    obtain ⟨r, hr1, hr2⟩ := tevalFields_sound (e := { state := s, command := c0 }) m.update he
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
    (h : ∀ t, TReach m.translate t → ∀ f ∈ m.translate.invariants, f.eval { state := t, command := [] } = some true) :
    ∀ s, Reach m s → ∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true := by
  intro s hs r hr
  have h1 := h _ (reach_forward_complete hc hs) r.translate (List.mem_map_of_mem hr)
  exact Rule.sound r { state := s, command := [] } h1

/-- What `checkMachineTla` reports as broken is true of the machine TypeScript runs: no completeness is needed. -/
theorem broken_sound {m : Machine} {t : TRec} (ht : TReach m.translate t) {f : TForm}
    (hf : f ∈ m.translate.invariants) (hb : f.eval { state := t, command := [] } = some false) :
    ∃ s, Reach m s ∧ ∃ r ∈ m.invariants, r.ts { state := s, command := [] } = false := by
  obtain ⟨s, hs, hse⟩ := reach_backward_sound ht
  subst hse
  obtain ⟨r, hr, hfr⟩ := List.mem_map.mp hf
  subst hfr
  exact ⟨s, hs, r, hr, Rule.sound r { state := s, command := [] } hb⟩

end ChiselTla
