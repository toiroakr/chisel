import ChiselTla.Prove

/-!
# `proveMachine` of a machine with effects

With effects `proveMachine` quantifies every obligation over `\A r \in Outcomes(s, c)`: the outcome in which every effect succeeds, the
failure of each effect, and with `crashes` the process dying. The state of an outcome has to keep the invariants and the schema, every
command it emits has to be one the command schema allows, a transition holds of the state before and the state it leaves, and the
precondition of a command allows the change (and forces it, unless an effect failed or the process died, which may leave nothing written).

The states a run reaches are those that outcomes of any command the command schema allows lead to (`PReachE`), the way `PReach` is for
a machine without effects. The effects and the emission are read as the typed fragment reads an expression (`Expr.ty`, `Expr.fits`).
-/

namespace ChiselTla

/-- Every field an effect writes, on success and on failure, has a type. -/
def EffDecl.typed (Γ : Schema) (d : EffDecl) : Prop :=
  (∀ p ∈ d.after, ∃ t, p.2.ty Γ = some t) ∧ ∀ u, d.failure = some u → ∀ p ∈ u, ∃ t, p.2.ty Γ = some t

/-- Every field an effect writes is within the range the typed fragment reads (`Expr.fits`). -/
def EffDecl.fits (e : Env) (d : EffDecl) : Prop :=
  (∀ p ∈ d.after, p.2.fits e) ∧ ∀ u, d.failure = some u → ∀ p ∈ u, p.2.fits e

theorem evalFail_agree {Γ : Schema} {e : Env} (h : e.Typed Γ) (fl : Option (List (String × Expr)))
    (hty : ∀ u, fl = some u → ∀ p ∈ u, ∃ t, p.2.ty Γ = some t) (hfit : ∀ u, fl = some u → ∀ p ∈ u, p.2.fits e) :
    ∃ f, evalFail e fl = some f ∧
      tevalFail e.enc (fl.map (fun l => l.map (fun p => (p.1, p.2.translate)))) = some (f.map encFields) := by
  cases fl with
  | none => exact ⟨none, rfl, rfl⟩
  | some u =>
    obtain ⟨r, hr, hr'⟩ := evalFields_agree h u (hty u rfl) (hfit u rfl)
    exact ⟨some r, by simp [evalFail, hr], by simp [Option.map, tevalFail, hr']⟩

/-- The effects of a step have the same states on both sides. -/
theorem evalEffs_agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ ds : List EffDecl, (∀ d ∈ ds, d.typed Γ) → (∀ d ∈ ds, d.fits e) →
      ∃ rs, evalEffs e ds = some rs ∧ tevalEffs e.enc (ds.map EffDecl.translate) = some (rs.map encPair) := by
  intro ds
  induction ds with
  | nil => intro _ _; exact ⟨[], rfl, rfl⟩
  | cons d rest ih =>
    intro hty hfit
    obtain ⟨a, ha, ha'⟩ := evalFields_agree h d.after (hty d (List.mem_cons_self ..)).1 (hfit d (List.mem_cons_self ..)).1
    obtain ⟨f, hf, hf'⟩ := evalFail_agree h d.failure (hty d (List.mem_cons_self ..)).2 (hfit d (List.mem_cons_self ..)).2
    obtain ⟨rs, hrs, hrs'⟩ := ih (fun q hq => hty q (List.mem_cons_of_mem _ hq)) (fun q hq => hfit q (List.mem_cons_of_mem _ hq))
    exact ⟨(a, f) :: rs, by simp [evalEffs, ha, hf, hrs],
      by simp [List.map, tevalEffs, EffDecl.translate, ha', hf', hrs', encPair]⟩

/-- The list `touts` computes, which `touts_complete` reads as a set. -/
theorem touts_complete_list {m : Machine} {ds : List EffDecl} {Γ : Schema} {s c : Rec} (hef : m.effectsFor c = some ds)
    (htyped : Env.Typed Γ { state := s, command := c })
    (hd : ∀ d ∈ ds, d.typed Γ) (hf : ∀ d ∈ ds, d.fits { state := s, command := c })
    (hemit : ∃ ty, m.emit.ty Γ = some ty) (hfit : m.emit.fits { state := s, command := c })
    {os : List (Outcome Rec)} (hos : m.outcomes s c = some os) :
    m.translate.touts (encFields s) (encFields c) = some (os.map (Outcome.map encFields)) := by
  have hef' := translate_effectsFor m c
  have hemit' : m.translate.emit = m.emit.translate := rfl
  have hcr : m.translate.crashes = m.crashes := rfl
  have henc : (Env.enc { state := s, command := c } : TEnv) = { state := encFields s, command := encFields c, locals := [] } := rfl
  obtain ⟨rs, hrs, hrs'⟩ := evalEffs_agree htyped ds hd hf
  obtain ⟨ty, hty⟩ := hemit
  obtain ⟨v, hv, -, hev⟩ := Expr.agree htyped m.emit hty hfit
  rw [henc] at hrs' hev
  simp only [Machine.outcomes, hef, hrs, hv] at hos
  cases v with
  | arr xs =>
    cases hem : emittedOf xs with
    | none => simp [hem] at hos
    | some em =>
      simp only [hem, Option.map, Option.some.injEq] at hos
      subst hos
      have hxs : Val.enc (.arr xs) = .seq (encList xs) := rfl
      rw [hxs] at hev
      simp only [TMachine.touts, hef', hemit', hcr, hef, Option.map, hrs', hev, emittedOf_complete xs hem]
      rw [outcomesOf_map]
  | obj _ => simp at hos
  | bool _ => simp at hos
  | int _ => simp at hos
  | tag _ => simp at hos
  | null => simp at hos

/-- Where TypeScript computes the outcomes of a command, so does TLA+, when the effects and the emission are typed and fit (the range
premises `hf` and `hfit`: a typed linear term may leave the range of TLC's integers while TypeScript still computes it). `Outcomes(s, c)`
is a set in TLA+ and a list here, which repeats an outcome that two effects share, so the correspondence is stated as the same members. -/
theorem touts_complete {m : Machine} {ds : List EffDecl} {Γ : Schema} {s c : Rec} (hef : m.effectsFor c = some ds)
    (htyped : Env.Typed Γ { state := s, command := c })
    (hd : ∀ d ∈ ds, d.typed Γ) (hf : ∀ d ∈ ds, d.fits { state := s, command := c })
    (hemit : ∃ ty, m.emit.ty Γ = some ty) (hfit : m.emit.fits { state := s, command := c })
    {os : List (Outcome Rec)} (hos : m.outcomes s c = some os) :
    ∃ tos, m.translate.touts (encFields s) (encFields c) = some tos ∧
      ∀ o, o ∈ tos ↔ o ∈ os.map (Outcome.map encFields) :=
  ⟨_, touts_complete_list hef htyped hd hf hemit hfit hos, fun _ => Iff.rfl⟩

/-- The obligations `proveMachine` has tla-ts discharge for a machine with effects: over every record
the schemas allow and every outcome of a command there, the state it leaves keeps the schema and the invariants, the commands it emits are
commands of the schema, the transitions hold of the change it makes, and the precondition of the command allows the change, and forces it
unless an effect failed or the process died. -/
structure EffObligations (m : Machine) (S C : RecSchema) : Prop where
  init : ∀ t ∈ m.translate.initial, S.tok t ∧
    ∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true
  out : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ tos, m.translate.touts t c = some tos → ∀ o ∈ tos,
      (S.tok o.state ∧ ∀ f ∈ m.translate.invariants, f.eval { state := o.state, command := [], locals := [] } = some true) ∧
      ∀ e ∈ o.commands, C.tok e
  trans : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ tos, m.translate.touts t c = some tos → ∀ o ∈ tos, ∀ f ∈ m.translate.transitions,
      ∃ b, TVal.same (TVal.ofRec t) (TVal.ofRec o.state) = some b ∧
        (b = true ∨ f.eval { state := [], command := [], locals := [("before", TVal.ofRec t), ("after", TVal.ofRec o.state)] } = some true)
  requires : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ tos, m.translate.touts t c = some tos → ∀ o ∈ tos, ∀ r ∈ m.translate.requires,
      lookup c m.translate.discriminant = some (TVal.str r.1) →
        ∃ pre b, r.2.eval { state := t, command := c, locals := [] } = some pre ∧
          TVal.same (TVal.ofRec t) (TVal.ofRec o.state) = some b ∧ (pre = true ∨ b = true) ∧ (o.stopped = true ∨ pre = false ∨ b = false)

/-- The states a run of a machine with effects reaches when any command the command schema allows may be given. -/
inductive PReachE (m : Machine) (C : RecSchema) : Rec → Prop
  | init {s : Rec} : s ∈ m.initial → PReachE m C s
  | step {s c : Rec} {os : List (Outcome Rec)} {o : Outcome Rec} : PReachE m C s → C.sok c → m.outcomes s c = some os →
      o ∈ os → PReachE m C o.state

/-- Every command the command schema allows declares effects, each typed and fitting the states the schema allows. The effects may differ
by the command's tag (`Machine.shapes`). -/
def EffectsOk (m : Machine) (S C : RecSchema) : Prop :=
  ∀ c, C.sok c → ∃ ds, m.effectsFor c = some ds ∧ (∀ d ∈ ds, d.typed (gammaOf S C)) ∧
    ∀ s, S.sok s → ∀ d ∈ ds, d.fits { state := s, command := c }

/-- What the prover shows of an outcome of a command at a state that keeps the schema and the invariants is true of that outcome:
the state it leaves keeps them, the commands it emits are commands of the schema, and TypeScript holds the step to what `Machine.StepOk`
says (the effects of a command are those `Machine.effectsFor` gives, so they may differ by its tag). -/
theorem prove_eff_outcome {m : Machine} {S C : RecSchema} (ob : EffObligations m S C) (hS : S.Good) (hC : C.Good)
    (hef : EffectsOk m S C)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S RecSchema.empty) = true)
    (hemit : ∃ ty, m.emit.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitEmit : ∀ s c, S.sok s → C.sok c → m.emit.fits { state := s, command := c })
    {s c : Rec} (hsok : S.sok s) (hholds : ∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true) (hc : C.sok c)
    {os : List (Outcome Rec)} (hos : m.outcomes s c = some os) {o : Outcome Rec} (ho : o ∈ os) :
    (S.sok o.state ∧ ∀ r ∈ m.invariants, r.ts { state := o.state, command := [] } = true) ∧ (∀ e ∈ o.commands, C.sok e) ∧
      m.StepOk s o.state c o.stopped := by
  have hs := (RecSchema.sok_iff S hS s).mp hsok
  have hc' := (RecSchema.sok_iff C hC c).mp hc
  have hinvt : ∀ f ∈ m.translate.invariants, f.eval { state := encFields s, command := [], locals := [] } = some true :=
    fun f hf => by
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hf
      exact (invariant_iff hsok (hinv r0 hr0) (hfitInv _ hsok r0 hr0)).mpr (hholds r0 hr0)
  obtain ⟨ds, hefc, hds, hfitEff⟩ := hef c hc
  obtain ⟨tos, htouts, hiff⟩ := touts_complete hefc (gammaOf_typed hsok hc) hds (hfitEff s hsok) hemit (hfitEmit s c hsok hc) hos
  have hmem : Outcome.map encFields o ∈ tos := (hiff _).mpr (List.mem_map_of_mem ho)
  obtain ⟨⟨hsT, hinvT⟩, hcmd⟩ := ob.out _ _ hs hc' hinvt _ htouts _ hmem
  have hsok' := (RecSchema.sok_iff S hS o.state).mpr hsT
  refine ⟨⟨hsok', fun r0 hr0 => ?_⟩, fun e he => ?_, ?_⟩
  · exact (invariant_iff hsok' (hinv r0 hr0) (hfitInv _ hsok' r0 hr0)).mp (hinvT r0.translate (List.mem_map_of_mem hr0))
  · exact (RecSchema.sok_iff C hC e).mpr (hcmd (encFields e) (List.mem_map_of_mem he))
  · refine m.stepOk_of_tla s o.state c o.stopped
      (fun q hq => ob.trans _ _ hs hc' hinvt _ htouts _ hmem q hq) (fun q hq hl => ?_)
    obtain ⟨pre, b, hpre, hb, hallow, hforce⟩ := ob.requires _ _ hs hc' hinvt _ htouts _ hmem q hq hl
    refine ⟨pre, b, hpre, hb, ?_⟩
    have hisSome : m.translate.effectful = true := by rw [translate_effectful]; exact Machine.effectful_of_effectsFor hefc
    rw [hisSome]
    cases hst : o.stopped with
    | true =>
      simp only [Bool.true_and, if_true]
      intro hp
      rcases hallow with h | h
      · rw [hp] at h; exact absurd h (by simp)
      · exact h
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, if_false]
      have hf2 : o.stopped = true ∨ pre = false ∨ b = false := hforce
      rw [hst] at hf2
      cases pre <;> cases b <;> simp_all

/-- The prover's obligations are enough: what it shows of every record the schemas allow is true of every state a run of a machine with
effects reaches (the effects of a command are those `Machine.effectsFor` gives, so they may differ by its tag; every command of the schema declares some). -/
theorem prove_eff_sound {m : Machine} {S C : RecSchema} (ob : EffObligations m S C) (hS : S.Good) (hC : C.Good)
    (hef : EffectsOk m S C)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S RecSchema.empty) = true)
    (hemit : ∃ ty, m.emit.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitEmit : ∀ s c, S.sok s → C.sok c → m.emit.fits { state := s, command := c }) :
    ∀ s, PReachE m C s → S.sok s ∧ ∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true := by
  intro s hs
  induction hs with
  | init hmem =>
    obtain ⟨hok, hinvs⟩ := ob.init (encFields _) (List.mem_map_of_mem hmem)
    have hsok := (RecSchema.sok_iff S hS _).mpr hok
    refine ⟨hsok, fun r hr => ?_⟩
    exact (invariant_iff hsok (hinv r hr) (hfitInv _ hsok r hr)).mp (hinvs r.translate (List.mem_map_of_mem hr))
  | step hprev hc hos ho ih =>
    obtain ⟨hsok, hholds⟩ := ih
    exact (prove_eff_outcome ob hS hC hef hinv hemit hfitInv hfitEmit hsok hholds hc hos ho).1

end ChiselTla
