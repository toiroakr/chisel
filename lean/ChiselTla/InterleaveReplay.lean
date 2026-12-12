import ChiselTla.Completion

/-!
# Replaying an interleaving given its start and choices

Replay computes the result of a legal schedule. It checks the branch name
and the copy index. It does not revalidate schemas or command budgets, so a
successful replay alone is insufficient to prove that a run is legal.
-/

namespace ChiselTla

def SCfg.begin (s : Rec) (cmds : List Rec) : SCfg :=
  ⟨s, 0, cmds.map fun c => .idle [c] 0, s⟩

def SCfg.step (m : Machine) (cfg : SCfg) (choice : Nat × IAction) : Option SCfg :=
  let p := choice.1
  let replace := fun x => { cfg with copies := cfg.copies.set p x }
  let write (x : SCopy) (seen after : Rec) (writes : Option (List String)) : SCfg :=
    ⟨patched m.keys cfg.state seen after writes,
     cfg.version + if wrote m.keys seen after writes then 1 else 0,
     cfg.copies.set p x, cfg.state⟩
  match cfg.copies[p]? with
  | some (.idle (c :: q) n) =>
    match m.ians cfg.state c, choice.2 with
    | some (.now s em), .now => some (write (.after (q ++ em) (n + 1)) cfg.state s none)
    | some (.plan [] em), .empty => some (replace (.after (q ++ em) (n + 1)))
    | some (.plan (e :: es) em), .start =>
      some (replace (.running (e :: es) 0 cfg.state cfg.version em q (n + 1)))
    | _, _ => none
  | some (.running plan pc seen rv em q n) =>
    match plan[pc]? with
    | none => none
    | some e =>
      if e.ifUnchanged = true ∧ cfg.version ≠ rv then
        if choice.2 = .refuse then some (replace .refused) else none
      else if choice.2 = .write then
        let next := if pc + 1 = plan.length then SCopy.after (q ++ em) n
          else .running plan (pc + 1) e.state rv em q n
        some (write next seen e.state e.writes)
      else none
  | _ => none

def replaySchedule (m : Machine) (cmds : List Rec) (s : Rec) (xs : List (Nat × IAction)) :=
  xs.foldlM (SCfg.step m) (SCfg.begin s cmds)

private theorem replay_step {m cmds s} {hist : List (IFrame SCfg)} {cfg}
    (ih : replaySchedule m cmds s (schedule hist) = some cfg)
    {frame : IFrame SCfg} {result}
    (step : SCfg.step m cfg (frame.copy, frame.action) = some result) :
    replaySchedule m cmds s (schedule (frame :: hist)) = some result := by
  unfold replaySchedule schedule at *
  rw [List.map_cons, List.reverse_cons, List.foldlM_append, ih]
  simp [List.foldlM_cons, step]

theorem IRun.replays {m : Machine} {cmds maxc hist s v cs prev}
    (h : IRun m maxc cmds hist s v cs prev) :
    ∃ start ∈ m.initial, replaySchedule m cmds start (schedule hist) = some ⟨s, v, cs, prev⟩ := by
  induction h with
  | init hs => exact ⟨_, hs, rfl⟩
  | now _ get _ ha _ _ _ ih
  | empty _ get _ ha _ ih
  | start _ get _ ha _ _ _ ih =>
    obtain ⟨_, hs, replay⟩ := ih
    exact ⟨_, hs, replay_step replay (by simp [SCfg.step, get, ha])⟩
  | refuse _ get he guard stale ih =>
    obtain ⟨_, hs, replay⟩ := ih
    exact ⟨_, hs, replay_step replay (by simp [SCfg.step, get, he, guard, stale])⟩
  | write _ get he allowed _ ih =>
    obtain ⟨_, hs, replay⟩ := ih
    exact ⟨_, hs, replay_step replay (by simp [SCfg.step, get, he, allowed])⟩

/-- Once the initial state is fixed, the choices determine the complete
source configuration independently of the sufficient budget used. -/
theorem IRun.deterministic {m : Machine} {start cmds n n' hist hist' s v cs prev s' v' cs' prev'}
    (a : IRun (m.fromStart start) n cmds hist s v cs prev)
    (b : IRun (m.fromStart start) n' cmds hist' s' v' cs' prev')
    (eq : schedule hist = schedule hist') :
    (⟨s, v, cs, prev⟩ : SCfg) = ⟨s', v', cs', prev'⟩ := by
  obtain ⟨x, hx, ha⟩ := a.replays
  obtain ⟨y, hy, hb⟩ := b.replays
  obtain rfl : x = start := List.mem_singleton.mp hx
  obtain rfl : y = x := List.mem_singleton.mp hy
  rw [eq] at ha
  exact Option.some.inj (ha.symm.trans hb)

/-- Each target trace from the selected start replays to a related source
configuration, including all active copy queues, plans and read versions. -/
theorem tireplay_from_start {m : Machine} {start cmds maxc allowRefusal th tc}
    (h : CompletionChecks m cmds maxc allowRefusal) (hs : start ∈ m.initial)
    (target : TIRun (m.fromStart start).translate (cmds.map encFields) th tc) :
    ∃ result, replaySchedule (m.fromStart start) cmds start (schedule th) = some result ∧
      CfgRel result.state result.version result.copies result.previous tc := by
  have one := h.fromStart hs
  obtain ⟨s, v, cs, prev, _, run, trace, rel⟩ := irun_backward one.regular one.initial one.ok tc target
  obtain ⟨x, hx, replay⟩ := run.replays
  have eq : x = start := List.mem_singleton.mp hx
  rw [eq, trace.schedule_eq] at replay
  exact ⟨⟨s, v, cs, prev⟩, replay, rel⟩

end ChiselTla
