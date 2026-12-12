import ChiselTla.Run

/-!
# Reachability at command boundaries

The module asks TLC to keep the negation of a goal invariant. A violation gives a
witness. Absence of a witness requires the invariant at *every* configuration,
including the initial ones and those with commands still in the queue. Neither
result says anything about a state internal to a command.
-/
namespace ChiselTla

/-- A violation of the negated goal lifts to a runtime configuration with the same
state, pending commands, depth and stop flag. -/
theorem creached_sound {m : Machine} {maxc : Nat} (hacc : m.CAccepts maxc)
    (hok : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → TypeOK m.translate t q)
    {t tp : TRec} {q : List TRec} {d : Nat} {st : Bool} {tl : TRec}
    (ht : TCReach m.translate maxc t tp q d st tl)
    (goal : Rule) (hb : goal.not.translate.eval { state := t, command := [] } = some false) :
    ∃ s p qs l, CReach m maxc s p qs d st l ∧ encFields s = t ∧ qs.map encFields = q ∧
      goal.ts { state := s, command := [] } = true := by
  obtain ⟨s, p, qs, l, hs, hse, _, hqe, _⟩ := creach_backward hacc hok ht
  subst hse
  refine ⟨s, p, qs, l, hs, rfl, hqe, ?_⟩
  simpa [Rule.ts] using Rule.sound goal.not { state := s, command := [] } hb

/-- If every translated configuration satisfies the negated goal, no runtime
configuration reaches it within the same command budget. An undefined formula,
a partial search or an unchecked translation does not establish the premises. -/
theorem cunreached_sound {m : Machine} {maxc : Nat} (hc : m.CComplete maxc)
    (goal : Rule) (h : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl →
      goal.not.translate.eval { state := t, command := [] } = some true) :
    ∀ s p qs d st l, CReach m maxc s p qs d st l → goal.ts { state := s, command := [] } = false := by
  intro s p qs d st l hs
  have hb := h _ _ _ _ _ _ (creach_forward hc hs)
  simpa [Rule.ts] using Rule.sound goal.not { state := s, command := [] } hb

end ChiselTla
