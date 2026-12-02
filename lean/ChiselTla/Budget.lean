import ChiselTla.Run

/-!
# The budget

`Next` of the translated module runs the head of the queue only while `depth < MaxCommands`, and `Budget == pending = <<>> \/ depth < MaxCommands`
is checked as an invariant, so a configuration whose queue still holds a command after the budget is spent is reported (`checkMachineTla`
answers `undetermined`, never `held`). `follow` in `src/machine.ts` throws a `MachineLimitError` when `maxCommands` steps have run and a command is still queued (a run whose queue empties at exactly `maxCommands` steps finishes); `UReach` below is the run without that limit.

`UReach` is that unbounded run. `budget_exhaustive` shows that when TLC finds `Budget` kept at every configuration it reaches, the bounded
exploration left nothing out: every configuration of the unbounded run is one `CReach` has, so what `cheld_sound` and the other theorems say of
`CReach` is said of every run of the machine. `budget_exceeded` is the other direction: a `Budget` violation TLC reports is a configuration
the unbounded run reaches, so `undetermined` is not a false alarm.
-/

namespace ChiselTla

/-- The configurations the machine reaches when nothing bounds how many commands are run (`follow` without its `maxCommands` limit). -/
inductive UReach (m : Machine) : Rec → Rec → List Rec → Nat → Bool → Rec → Prop
  | init {s : Rec} : s ∈ m.initial → UReach m s s [] 0 false []
  | start {s p c : Rec} {os : List (Outcome Rec)} {o : Outcome Rec} {d : Nat} {st : Bool} {l : Rec} :
      UReach m s p [] d st l → c ∈ m.commands → m.outcomes s c = some os → m.PlanOk s c → o ∈ os → o.state ∈ m.states →
      (∀ e ∈ o.commands, e ∈ m.commands) → UReach m o.state s o.commands 1 o.stopped c
  | next {s p c : Rec} {rest : List Rec} {os : List (Outcome Rec)} {o : Outcome Rec} {d : Nat} {st : Bool} {l : Rec} :
      UReach m s p (c :: rest) d st l → m.outcomes s c = some os → m.PlanOk s c → o ∈ os → o.state ∈ m.states →
      (∀ e ∈ o.commands, e ∈ m.commands) →
      UReach m o.state s ((if o.died then [] else rest) ++ o.commands) (d + 1) o.stopped c

/-- `Budget`: the queue is empty or the budget is not spent. -/
def Budget (maxc : Nat) (q : List TRec) (d : Nat) : Prop := q = [] ∨ d < maxc

/-- If TLC finds `Budget` kept wherever it reaches, the exploration is exhaustive: every configuration of the unbounded run is one
the bounded run has. -/
theorem budget_exhaustive {m : Machine} {maxc : Nat} (hc : m.CComplete maxc)
    (hb : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → Budget maxc q d) :
    ∀ s p qs d st l, UReach m s p qs d st l → CReach m maxc s p qs d st l := by
  intro s p qs d st l h
  induction h with
  | init hs => exact CReach.init hs
  | start _ hcm he hpl ho hs' hcs ih => exact CReach.start ih hcm he hpl ho hs' hcs
  | @next s p c rest os o d st l _ he hpl ho hs' hcs ih =>
    have hbud := hb _ _ _ _ _ _ (creach_forward hc ih)
    rcases hbud with hnil | hlt
    · simp at hnil
    · exact CReach.next ih hlt he hpl ho hs' hcs

/-- Every configuration of a bounded run is one of the unbounded run. -/
theorem creach_ureach {m : Machine} {maxc : Nat} {s p : Rec} {qs : List Rec} {d : Nat} {st : Bool} {l : Rec}
    (h : CReach m maxc s p qs d st l) : UReach m s p qs d st l := by
  induction h with
  | init hs => exact UReach.init hs
  | start _ hcm he hpl ho hs' hcs ih => exact UReach.start ih hcm he hpl ho hs' hcs
  | next _ _ he hpl ho hs' hcs ih => exact UReach.next ih he hpl ho hs' hcs

/-- A `Budget` violation TLC reports (given `TypeOK` wherever it reaches) is a configuration the unbounded run reaches with a command
still queued and the budget spent. -/
theorem budget_exceeded {m : Machine} {maxc : Nat} (hacc : m.CAccepts maxc)
    (hok : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → TypeOK m.translate t q)
    {t tp : TRec} {q : List TRec} {d : Nat} {st : Bool} {tl : TRec}
    (h : TCReach m.translate maxc t tp q d st tl) (hv : ¬ Budget maxc q d) :
    ∃ s p qs l, UReach m s p qs d st l ∧ qs ≠ [] ∧ maxc ≤ d := by
  obtain ⟨s, p, qs, l, hr, -, -, hqe, -⟩ := creach_backward hacc hok h
  have hq : q ≠ [] := fun e => hv (Or.inl e)
  have hd : maxc ≤ d := Nat.le_of_not_lt fun e => hv (Or.inr e)
  have hne : qs ≠ [] := by
    intro e; subst e; exact hq hqe.symm
  exact ⟨s, p, qs, l, creach_ureach hr, hne, hd⟩

end ChiselTla
