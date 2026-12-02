import ChiselTla.Run
import ChiselTla.PairedStep

/-!
# Paired transitions of a machine

A machine's transitions that pair the elements of an array by a key (`each`/`by`) are kept here as a list of their own, beside
the machine, so that what is proved of the others is not touched. What TLC holds a configuration to is `clause`, and what
TypeScript holds a step to is `ok`.
-/

namespace ChiselTla

/-- Every pair of states of the machine meets what the two agree on (`PairedRegular`) for each paired transition. -/
def Machine.PairedRegularAll (m : Machine) (ps : List PairedRule) : Prop :=
  ∀ q ∈ ps, ∀ p ∈ m.states, ∀ s ∈ m.states, ∃ bs as, PairedRegular q p s bs as

theorem creach_mem {m : Machine} {maxc : Nat} (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    {s p : Rec} {qs : List Rec} {d : Nat} {st : Bool} {l : Rec} (h : CReach m maxc s p qs d st l) :
    s ∈ m.states ∧ p ∈ m.states := by
  induction h with
  | init hs => exact ⟨hinit _ hs, hinit _ hs⟩
  | start _ _ _ _ _ hs' _ ih => exact ⟨hs', ih.1⟩
  | next _ _ _ _ _ hs' _ ih => exact ⟨hs', ih.1⟩

/-- What `checkMachineTla` reports as held of the paired transitions is true of every step TypeScript makes. -/
theorem cheld_paired_sound {m : Machine} {maxc : Nat} {ps : List PairedRule} (hc : m.CComplete maxc)
    (hinit : ∀ s ∈ m.initial, s ∈ m.states) (hall : m.PairedRegularAll ps)
    (h : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → ∀ r ∈ ps, r.translate.clause tp t) :
    ∀ s p qs d st l, CReach m maxc s p qs d st l → ∀ r ∈ ps, r.ok p s = true := by
  intro s p qs d st l hs r hr
  obtain ⟨hsm, hpm⟩ := creach_mem hinit hs
  obtain ⟨bs, as, hreg⟩ := hall r hr p hpm s hsm
  exact (paired_clause_iff hreg).mp (h _ _ _ _ _ _ (creach_forward hc hs) r hr)

/-- What `checkMachineTla` reports as broken by a paired transition is true of the machine: a step that changed the state and
that `refusedBy` refuses. -/
theorem cbroken_paired_sound {m : Machine} {maxc : Nat} {ps : List PairedRule} (hacc : m.CAccepts maxc)
    (hinit : ∀ s ∈ m.initial, s ∈ m.states) (hall : m.PairedRegularAll ps)
    (hok : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → TypeOK m.translate t q)
    {t tp : TRec} {q : List TRec} {d : Nat} {st : Bool} {tl : TRec} (ht : TCReach m.translate maxc t tp q d st tl)
    {r : PairedRule} (hr : r ∈ ps)
    (hchanged : TVal.same (TVal.ofRec tp) (TVal.ofRec t) = some false)
    (hb : r.translate.eval (transEnvOf tp t) = some false) :
    ∃ s p qs d' st' l, CReach m maxc s p qs d' st' l ∧ r.ok p s = false := by
  obtain ⟨s, p, qs, l, hs, hse, hpe, _⟩ := creach_backward hacc hok ht
  subst hse
  subst hpe
  obtain ⟨hsm, hpm⟩ := creach_mem hinit hs
  obtain ⟨bs, as, hreg⟩ := hall r hr p hpm s hsm
  have hdeep : Val.deepEq (.obj p) (.obj s) = false := by
    have := hreg.states
    rw [hchanged] at this
    exact (Option.some.inj this).symm
  rcases paired_broken hreg hb with hf | hd
  · exact ⟨s, p, qs, d, st, l, hs, hf⟩
  · exact absurd hd (by simp [hdeep])

end ChiselTla
