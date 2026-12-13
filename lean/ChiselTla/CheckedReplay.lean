import ChiselTla.InterleaveReplay
import ChiselTla.Certificate

/-! Check all side conditions omitted by replaySchedule. No assumptions
about totality, regularity or closure are required to check one trace. -/
namespace ChiselTla

local instance : DecidableEq Rec := recEq

private def admissible (m : Machine) (limit : Nat) (cfg : SCfg) (p : Nat) (a : IAction) : Bool :=
  match cfg.copies[p]? with
  | some (.idle (c :: _) n) =>
    decide (n < limit) && match m.ians cfg.state c with
    | some (.now t em) => decide (t ∈ m.states ∧ patched m.keys cfg.state cfg.state t none ∈ m.states ∧
        ∀ d ∈ em, d ∈ m.commands)
    | some (.plan es em) => decide ((∀ d ∈ em, d ∈ m.commands) ∧ (∀ e ∈ es, e.state ∈ m.states) ∧
        ∀ e ∈ es, ∀ ws ∈ e.writes.toList, ∀ k ∈ ws, k ∈ m.keys)
    | none => false
  | some (.running plan pc seen _ _ _ _) =>
    match plan[pc]? with
    | some e => decide (a = .write → patched m.keys cfg.state seen e.state e.writes ∈ m.states)
    | none => false
  | _ => false

private def checkedStep (m : Machine) (limit : Nat) (cfg : SCfg) (x : Nat × IAction) :=
  if admissible m limit cfg x.1 x.2 then cfg.step m x else none

variable {m : Machine} {limit : Nat} {cmds : List Rec} {start : Rec}

private theorem step_sound {hist p a result} {cfg : SCfg}
    (run : IRun m limit cmds hist cfg.state cfg.version cfg.copies cfg.previous)
    (step : checkedStep m limit cfg (p,a) = some result) :
    IRun m limit cmds (⟨p,a,cfg⟩ :: hist) result.state result.version result.copies result.previous := by
  unfold checkedStep at step
  split at step
  next ok =>
    simp only [SCfg.step] at step
    split at step
    next c rest n get =>
      simp only [admissible, get, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨budget, ok⟩ := ok
      split at step
      next t em ans =>
        simp only [ans, decide_eq_true_eq] at ok
        cases step
        exact .now run get budget ans ok.2.2 ok.1 ok.2.1
      next em ans =>
        simp only [ans, decide_eq_true_eq] at ok
        cases step
        exact .empty run get budget ans ok.1
      next e es em ans =>
        simp only [ans, decide_eq_true_eq] at ok
        cases step
        exact .start run get budget ans ok.1 ok.2.1 (fun x hx ws hw => ok.2.2 x hx ws (by simp [hw]))
      next => contradiction
    next plan pc seen rv em q n get =>
      split at step
      next => contradiction
      next e he =>
        simp only [admissible, get, he, decide_eq_true_eq] at ok
        split at step
        next stale =>
          split at step
          next act => cases act; cases step; exact .refuse run get he stale.1 stale.2
          next => contradiction
        next allowed =>
          split at step
          next act => cases act; cases step; exact .write run get he allowed (ok rfl)
          next => contradiction
    next => contradiction
  next => contradiction

private theorem checked_complete {hist s v cs prev}
    (run : IRun m limit cmds hist s v cs prev) :
    ∃ x ∈ m.initial, (schedule hist).foldlM (checkedStep m limit) (SCfg.begin x cmds) =
      some ⟨s,v,cs,prev⟩ := by
  induction run with
  | init hs => exact ⟨_, hs, rfl⟩
  | start _ get budget ans em states known ih =>
    obtain ⟨_, hs, replay⟩ := ih
    refine ⟨_, hs, ?_⟩
    unfold schedule at *
    rw [List.map_cons, List.reverse_cons, List.foldlM_append, replay]
    simp [checkedStep, admissible, SCfg.step, get, ans, budget]
    simp only [List.forall_mem_cons] at known states
    exact ⟨em, states.1, states.2, known.1, known.2⟩
  | now _ get budget ans em st patch ih =>
    obtain ⟨_, hs, replay⟩ := ih
    refine ⟨_, hs, ?_⟩
    unfold schedule at *
    rw [List.map_cons, List.reverse_cons, List.foldlM_append, replay]
    simp [checkedStep, admissible, SCfg.step, get, ans, budget, st, patch]
    exact em
  | empty _ get budget ans em ih =>
    obtain ⟨_, hs, replay⟩ := ih
    refine ⟨_, hs, ?_⟩
    unfold schedule at *
    rw [List.map_cons, List.reverse_cons, List.foldlM_append, replay]
    simp [checkedStep, admissible, SCfg.step, get, ans, budget]
    exact em
  | refuse _ get he guard stale ih =>
    obtain ⟨_, hs, replay⟩ := ih
    refine ⟨_, hs, ?_⟩
    unfold schedule at *
    rw [List.map_cons, List.reverse_cons, List.foldlM_append, replay]
    simp [checkedStep, admissible, SCfg.step, get, he, guard, stale]
  | write _ get he allowed patch ih =>
    obtain ⟨_, hs, replay⟩ := ih
    refine ⟨_, hs, ?_⟩
    unfold schedule at *
    rw [List.map_cons, List.reverse_cons, List.foldlM_append, replay]
    simp [checkedStep, admissible, SCfg.step, get, he, allowed, patch]

/-- Validate a finite prefix, including the chosen start and input domain.
The result may still have pending copies. -/
def checkedReplay (m : Machine) (limit : Nat) (cmds : List Rec) (start : Rec)
    (xs : List (Nat × IAction)) : Option SCfg :=
  if start ∈ m.initial ∧ start ∈ m.states ∧ (∀ c ∈ cmds, c ∈ m.commands) then
    xs.foldlM (checkedStep m limit) (SCfg.begin start cmds)
  else none

theorem checkedReplay_iff {xs result} :
    checkedReplay m limit cmds start xs = some result ↔
      start ∈ m.initial ∧ start ∈ m.states ∧ (∀ c ∈ cmds, c ∈ m.commands) ∧
      ∃ hist, schedule hist = xs ∧ IRun (m.fromStart start) limit cmds hist
        result.state result.version result.copies result.previous := by
  unfold checkedReplay
  split
  next valid =>
    obtain ⟨hs, st, inputs⟩ := valid
    constructor
    · intro legal
      refine ⟨hs, st, inputs, ?_⟩
      rw [← List.reverse_reverse xs] at legal ⊢
      generalize xs.reverse = ys at legal ⊢
      induction ys generalizing result with
      | nil =>
        cases legal
        exact ⟨[], rfl, .init (List.mem_singleton.mpr rfl)⟩
      | cons x ys ih =>
        rw [List.reverse_cons, List.foldlM_append] at legal
        cases prev : ys.reverse.foldlM (checkedStep m limit) (SCfg.begin start cmds) with
        | none => simp [prev] at legal
        | some cfg =>
          obtain ⟨hist, eq, run⟩ := ih prev
          obtain ⟨p,a⟩ := x
          simp [prev] at legal
          refine ⟨⟨p,a,cfg⟩ :: hist, by simp [schedule] at eq ⊢; simp [eq], ?_⟩
          exact step_sound (cfg := cfg) run legal
    · rintro ⟨_, _, _, hist, rfl, run⟩
      obtain ⟨x, hx, eq⟩ := checked_complete run
      obtain rfl : x = start := List.mem_singleton.mp hx
      exact eq
  next bad =>
    exact iff_of_false (by simp) (fun h => bad ⟨h.1,h.2.1,h.2.2.1⟩)

end ChiselTla
