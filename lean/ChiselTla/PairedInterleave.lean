import ChiselTla.PairedMachine

/-!
# Paired transitions in the interleavings

`Interleave.lean` proves what `checkInterleavingsTla` reports of the invariants and of the plain transitions. A transition that pairs
the elements of an array by a key (`each`/`by`) is compiled into the same module (`Trans_i == previous = state \/ formula`), so the
two theorems here say the same of it as `PairedMachine.lean` says of the run of one command: the pair of states a write leaves
(`prev`, `s`) is the pair `PairedRegular` is about.
-/

namespace ChiselTla

/-- Every state an interleaving reaches, and the state before the last write, is a state of the machine (`IReach.good`), so the
regularity of each pair of states of the machine covers the pair a write leaves. -/
theorem iheld_paired_sound {m : Machine} {cmds : List Rec} {ps : List PairedRule} (hreg : m.Regular)
    (hinit : ∀ s ∈ m.initial, s ∈ m.states) (hc : m.IComplete cmds) (hall : m.PairedRegularAll ps)
    (h : ∀ tc, TIReach m.translate (cmds.map encFields) tc → tc.unsupported = false →
      ∀ r ∈ ps, r.translate.clause tc.previous tc.state) :
    ∀ s v cs prev, IReach m cmds s v cs prev → ∀ r ∈ ps, r.ok prev s = true := by
  intro s v cs prev hs r hr
  obtain ⟨tc, htc, hs1, hp1, _, _, hu⟩ := ireach_forward hreg hinit hc hs
  obtain ⟨hsm, hpm, _⟩ := hs.good hinit
  obtain ⟨bs, as, hreg'⟩ := hall r hr prev hpm s hsm
  have := h tc htc hu r hr
  rw [hs1, hp1] at this
  exact (paired_clause_iff hreg').mp this

/-- What `checkInterleavingsTla` reports as broken by a paired transition is true of the machine: some interleaving writes a
state that is not the one before it and that `refusedBy` refuses. -/
theorem ibroken_paired_sound {m : Machine} {cmds : List Rec} {ps : List PairedRule} (hreg : m.Regular)
    (hinit : ∀ s ∈ m.initial, s ∈ m.states) (hall : m.PairedRegularAll ps)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate tc)
    {tc : TCfg} (ht : TIReach m.translate (cmds.map encFields) tc) (hu : tc.unsupported = false)
    {r : PairedRule} (hr : r ∈ ps)
    (hchanged : TVal.same (TVal.ofRec tc.previous) (TVal.ofRec tc.state) = some false)
    (hb : r.translate.eval (transEnvOf tc.previous tc.state) = some false) :
    ∃ s v cs prev, IReach m cmds s v cs prev ∧ r.ok prev s = false := by
  obtain ⟨s, v, cs, prev, hs, hs1, hp1, _⟩ := ireach_backward hreg hinit hok tc ht hu
  rw [hs1, hp1] at hb hchanged
  obtain ⟨hsm, hpm, _⟩ := hs.good hinit
  obtain ⟨bs, as, hreg'⟩ := hall r hr prev hpm s hsm
  have hdeep : Val.deepEq (.obj prev) (.obj s) = false := by
    have := hreg'.states
    rw [hchanged] at this
    exact (Option.some.inj this).symm
  rcases paired_broken hreg' hb with hf | hd
  · exact ⟨s, v, cs, prev, hs, hf⟩
  · exact absurd hd (by simp [hdeep])

end ChiselTla
