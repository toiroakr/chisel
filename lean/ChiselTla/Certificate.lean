import ChiselTla.InterleaveClosure

/-! Finite obligations for generated completion proofs. The input table is
trusted. Lean checks its regularity, domain closure and command budget once
and instantiates the schedule theorems for every finite list of copies. -/
namespace ChiselTla

def recEq : DecidableEq Rec := fun a b =>
  letI := Closure.recordEq
  decidable_of_iff (encFields a = encFields b) ⟨encFields_inj a b, congrArg encFields⟩

local instance : DecidableEq Rec := recEq

namespace Certificate
open scoped List

def RegularTable (m : Machine) : Prop :=
  m.keys.Nodup ∧ (∀ s ∈ m.states, s ≠ [] ∧ s.map Prod.fst <+ m.keys) ∧
  ∀ s ∈ m.states, ∀ t ∈ m.states, ∀ k ∈ s.map Prod.fst,
    ∀ a ∈ (lookup s k).toList, ∀ b ∈ (lookup t k).toList,
      (b.deepEq a = true → [(k,b)] = [(k,a)]) ∧ (TVal.same b.enc a.enc).isSome = true

instance (m : Machine) : Decidable (RegularTable m) := by
  unfold RegularTable
  infer_instance

theorem regular {m : Machine} (h : RegularTable m) : m.Regular := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro s hs t ht k a b ha hb
  obtain ⟨eq, cmp⟩ := h.2.2 s hs t ht k (lookup_some_mem _ _ _ ha) a (by simp [ha]) b (by simp [hb])
  exact ⟨fun same => by simpa using eq same, cmp⟩

def RankedValid (m : Machine) (work : TRec → TRec → Nat) (limit : Nat) (allow : Bool) : Prop :=
  m.initial ≠ [] ∧ m.commands ≠ [] ∧ RegularTable m ∧
  (∀ s ∈ m.initial, s ∈ m.states) ∧
  (∀ c ∈ m.commands, ∀ s ∈ m.initial, work (encFields s) (encFields c) + 1 ≤ limit) ∧
  m.checkBegins allow = true ∧ Closure.Ranked m.translate work

instance (m : Machine) (work : TRec → TRec → Nat) (limit : Nat) (allow : Bool) :
    Decidable (RankedValid m work limit allow) := by
  unfold RankedValid
  infer_instance

def Valid (m : Machine) (reserve : TRec → Nat) (limit : Nat) (allow : Bool) : Prop :=
  m.initial ≠ [] ∧ m.commands ≠ [] ∧ RegularTable m ∧
  (∀ s ∈ m.initial, s ∈ m.states) ∧
  (∀ c ∈ m.commands, reserve (encFields c) + 1 ≤ limit) ∧
  m.checkBegins allow = true ∧ Closure.Closed m.translate reserve

instance (m : Machine) (reserve : TRec → Nat) (limit : Nat) (allow : Bool) :
    Decidable (Valid m reserve limit allow) := by
  unfold Valid
  infer_instance

def Guarantee (m : Machine) (limit : Nat) (allow : Bool) : Prop :=
  m.initial ≠ [] ∧ m.commands ≠ [] ∧
  ∀ cmds : List Rec, (∀ c ∈ cmds, c ∈ m.commands) →
    CompletionChecks m cmds limit allow ∧
    ∀ s ∈ m.initial,
      let src := SourceSchedule (m.fromStart s) cmds
      let tgt := TargetSchedule (m.fromStart s).translate (cmds.map encFields)
      (∃ ticks, FairSchedule src ticks ∧ FairSchedule tgt ticks) ∧
      (∀ ticks, FairSchedule src ticks ↔ FairSchedule tgt ticks) ∧
      ∀ ticks, FairSchedule src ticks ∨ FairSchedule tgt ticks →
        Completed (m.fromStart s) cmds allow ticks

theorem rankedSound {m work limit allow} (h : RankedValid m work limit allow) :
    Guarantee m limit allow := by
  obtain ⟨starts, commands, reg, init, bound, begins, closed⟩ := h
  refine ⟨starts, commands, ?_⟩
  intro cmds inputs
  have checks : CompletionChecks m cmds limit allow :=
    .ofRanked (regular reg) init (fun c hc => ⟨inputs c hc, bound c (inputs c hc)⟩) begins closed
  refine ⟨checks, ?_⟩
  intro s hs
  obtain ⟨ticks, src, tgt, _⟩ := ifair_exists_from_start checks hs
  exact ⟨⟨ticks, src, tgt⟩, ifair_from_start checks hs, fun _ => ifair_completion_from_start checks hs⟩

theorem sound {m reserve limit allow} (h : Valid m reserve limit allow) :
    Guarantee m limit allow := by
  obtain ⟨starts, commands, reg, init, bound, begins, closed⟩ := h
  exact rankedSound (work := fun _ => reserve)
    ⟨starts, commands, reg, init, fun c hc _ _ => bound c hc, begins, closed⟩

end Certificate
end ChiselTla
