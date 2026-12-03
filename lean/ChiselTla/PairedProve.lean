import ChiselTla.Prove
import ChiselTla.PairedStep
import ChiselTla.PairedRecord

/-!
# Paired transitions in the inductive proof

`proveMachine` compiles a transition that pairs the elements of an array by a key (`each`/`by`) into the same obligation as a plain one:
`\A s, c: StateOK(s) /\ CommandOK(c) /\ Inv(s) => (s = Step(s, c).state \/ formula)`. `Machine` has no form for them, so they are kept as
a list beside it (`PairedMachine.lean`), and `PairedStepObligations` is the obligation over that list.

`proveMachine` currently accepts arrays of leaf values only (`FieldKind.arr` with a scalar element; its compiler refuses an array of objects), and those
elements have no key, while a pairing needs an array of records, so paired transitions are outside the schemas it takes. `prove_paired_sound` is then true
of every such machine, vacuously. It is stated for the schemas `proveMachine` will take once it accepts arrays of records, and `PairedRegular` stays a
hypothesis over the states the schema allows.
-/

namespace ChiselTla

/-- `\A s, c: StateOK(s) /\ CommandOK(c) /\ Inv(s) => (s = Step(s, c).state \/ Transition_i(s, Step(s, c).state))` for each paired transition. -/
structure PairedStepObligations (m : Machine) (ps : List PairedRule) (S C : RecSchema) : Prop where
  trans : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ t', tevalUpd { state := t, command := c, locals := [] } m.translate.update m.translate.carry = some t' →
      ∀ q ∈ ps, q.translate.clause t t'

/-- What the prover shows of a paired transition is true of every step from a state a run reaches: `refusedBy` accepts it. -/
theorem prove_paired_sound {m : Machine} {S C : RecSchema} {ps : List PairedRule} (ob : Obligations m S C) (hS : S.Good) (hC : C.Good)
    (pob : PairedStepObligations m ps S C)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S RecSchema.empty) = true)
    (hupdate : ∀ p ∈ m.update, ∃ ty, p.2.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitUpd : ∀ s c, S.sok s → C.sok c → ∀ p ∈ m.update, p.2.fits { state := s, command := c })
    (hreg : ∀ q ∈ ps, ∀ p s, S.sok p → S.sok s → ∃ bs as, PairedRegular q p s bs as)
    {s : Rec} (hs : PReach m C s) {c s' : Rec} (hc : C.sok c) (hev : evalUpd { state := s, command := c } m.update m.carry = some s') :
    ∀ q ∈ ps, q.ok s s' = true := by
  intro q hq
  obtain ⟨hsok, hholds⟩ := prove_sound ob hS hC hinv hupdate hfitInv hfitUpd s hs
  obtain ⟨hsok', -⟩ := prove_sound ob hS hC hinv hupdate hfitInv hfitUpd s' (PReach.step hs hc hev)
  have htyped := gammaOf_typed hsok hc
  obtain ⟨r, her, htr⟩ := evalUpd_agree htyped m.update m.carry hupdate (hfitUpd s c hsok hc)
  rw [her] at hev
  simp only [Option.some.injEq] at hev
  subst hev
  have hinvt : ∀ f ∈ m.translate.invariants, f.eval { state := encFields s, command := [], locals := [] } = some true :=
    fun f hf => by
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hf
      exact (invariant_iff hsok (hinv r0 hr0) (hfitInv _ hsok r0 hr0)).mpr (hholds r0 hr0)
  obtain ⟨bs, as, hreg'⟩ := hreg q hq s r hsok hsok'
  exact (paired_clause_iff hreg').mp
    (pob.trans (encFields s) (encFields c) ((RecSchema.sok_iff S hS s).mp hsok) ((RecSchema.sok_iff C hC c).mp hc) hinvt
      (encFields r) htr q hq)

/-- `\A s, c: StateOK(s) /\ CommandOK(c) /\ Inv(s) => (s = Step(s, c).state \/ Transition_i(s, Step(s, c).state))` for each transition paired over a record. -/
structure PairedRecObligations (m : Machine) (ps : List PairedRecRule) (S C : RecSchema) : Prop where
  trans : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ t', tevalUpd { state := t, command := c, locals := [] } m.translate.update m.translate.carry = some t' →
      ∀ q ∈ ps, q.translate.clause t t'

/-- `FieldKind` has no record kind, so no `RecSchema` it builds holds a `c.record` field and `hreg` cannot be met by those schemas yet: the theorem is stated for the schemas `proveMachine` takes now (`c.record`), as `prove_paired_sound` is for arrays of records. What the prover shows of a transition paired over a record is true of every step from a state a run reaches: `refusedBy` accepts it. -/
theorem prove_paired_rec_sound {m : Machine} {S C : RecSchema} {ps : List PairedRecRule} (ob : Obligations m S C) (hS : S.Good) (hC : C.Good)
    (pob : PairedRecObligations m ps S C)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S RecSchema.empty) = true)
    (hupdate : ∀ p ∈ m.update, ∃ ty, p.2.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitUpd : ∀ s c, S.sok s → C.sok c → ∀ p ∈ m.update, p.2.fits { state := s, command := c })
    (hreg : ∀ q ∈ ps, ∀ p s, S.sok p → S.sok s → ∃ bs as, PairedRecRegular q p s bs as)
    {s : Rec} (hs : PReach m C s) {c s' : Rec} (hc : C.sok c) (hev : evalUpd { state := s, command := c } m.update m.carry = some s') :
    ∀ q ∈ ps, q.ok s s' = true := by
  intro q hq
  obtain ⟨hsok, hholds⟩ := prove_sound ob hS hC hinv hupdate hfitInv hfitUpd s hs
  obtain ⟨hsok', -⟩ := prove_sound ob hS hC hinv hupdate hfitInv hfitUpd s' (PReach.step hs hc hev)
  have htyped := gammaOf_typed hsok hc
  obtain ⟨r, her, htr⟩ := evalUpd_agree htyped m.update m.carry hupdate (hfitUpd s c hsok hc)
  rw [her] at hev
  simp only [Option.some.injEq] at hev
  subst hev
  have hinvt : ∀ f ∈ m.translate.invariants, f.eval { state := encFields s, command := [], locals := [] } = some true :=
    fun f hf => by
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hf
      exact (invariant_iff hsok (hinv r0 hr0) (hfitInv _ hsok r0 hr0)).mpr (hholds r0 hr0)
  obtain ⟨bs, as, hreg'⟩ := hreg q hq s r hsok hsok'
  exact (paired_rec_clause_iff hreg').mp
    (pob.trans (encFields s) (encFields c) ((RecSchema.sok_iff S hS s).mp hsok) ((RecSchema.sok_iff C hC c).mp hc) hinvt
      (encFields r) htr q hq)

end ChiselTla
