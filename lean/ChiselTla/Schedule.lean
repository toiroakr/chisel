import ChiselTla.Interleave

/-!
# Interleaving schedules

A schedule records the copy and the branch taken at each step, in execution order.
A finite source run without a fixed command limit has some sufficient limit (for
example, its length). We quantify over all such limits. If the translated Budget
holds everywhere, replaying a prefix at the checked limit always leaves room for
the next Begin. No scheduler policy is needed.
-/

namespace ChiselTla

variable {m : Machine} {cmds : List Rec} {maxc : Nat}

def schedule {α : Type} (hist : List (IFrame α)) : List (Nat × IAction) :=
  (hist.map fun f => (f.copy, f.action)).reverse

theorem TraceRel.schedule_eq {xs ys} (h : TraceRel xs ys) : schedule xs = schedule ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [schedule, List.map_cons, List.reverse_cons] at *; rw [ih]

/-- All reachable idle copies have another command slot, even on a path that the
native breadth-first search would have merged with an earlier path. -/
private theorem slot (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds)
    (budget : ∀ tc, TIReach m.translate (cmds.map encFields) tc →
      ∀ c ∈ tc.copies, ¬ (c.status = "idle" ∧ maxc ≤ c.started))
    {hist s v cs prev} {p : Nat} {q : List Rec} {n : Nat} (run : IRun m maxc cmds hist s v cs prev)
    (idle : cs[p]? = some (SCopy.idle q n)) : n < maxc := by
  obtain ⟨tc, _, ht, _, _, _, _, rel⟩ := irun_forward hreg hinit hc run
  obtain ⟨c, get, status, _, started⟩ := rel.get idle
  exact Nat.lt_of_not_le fun ge => budget tc ⟨_, ht⟩ c (List.mem_of_getElem? get) ⟨status, by rwa [started]⟩

/-- The same source history and result fit the checked limit, for any original limit. -/
theorem irun_budget_exhaustive (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds)
    (budget : ∀ tc, TIReach m.translate (cmds.map encFields) tc →
      ∀ c ∈ tc.copies, ¬ (c.status = "idle" ∧ maxc ≤ c.started))
    {limit hist s v cs prev} (h : IRun m limit cmds hist s v cs prev) :
    IRun m maxc cmds hist s v cs prev := by
  induction h with
  | init hs => exact .init hs
  | now _ get _ ha hem hs hp ih => exact .now ih get (slot hreg hinit hc budget ih get) ha hem hs hp
  | empty _ get _ ha hem ih => exact .empty ih get (slot hreg hinit hc budget ih get) ha hem
  | start _ get _ ha hem hs hw ih => exact .start ih get (slot hreg hinit hc budget ih get) ha hem hs hw
  | refuse _ get e guard stale ih => exact .refuse ih get e guard stale
  | write _ get e guard hp ih => exact .write ih get e guard hp

def SourceSchedule (m : Machine) (cmds : List Rec) (choices : List (Nat × IAction)) : Prop :=
  ∃ limit hist s v cs prev, IRun m limit cmds hist s v cs prev ∧ schedule hist = choices

def TargetSchedule (tm : TMachine) (cmds : List TRec) (choices : List (Nat × IAction)) : Prop :=
  ∃ hist tc, TIRun tm cmds hist tc ∧ schedule hist = choices

/-- Every finite schedule is possible on one side exactly when possible on the other.
Neither the command bound nor the length of a schedule appears in the conclusion. -/
theorem ischedule_iff (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc)
    (choices : List (Nat × IAction)) :
    SourceSchedule m cmds choices ↔ TargetSchedule m.translate (cmds.map encFields) choices := by
  constructor
  · rintro ⟨_, _, _, _, _, _, run, rfl⟩
    have bounded := irun_budget_exhaustive hreg hinit hc (fun t h => (hok t h).budget) run
    obtain ⟨_, _, ht, trace, _⟩ := irun_forward hreg hinit hc bounded
    exact ⟨_, _, ht, trace.schedule_eq.symm⟩
  · rintro ⟨_, tc, run, rfl⟩
    obtain ⟨_, _, _, _, _, hs, trace, _⟩ := irun_backward hreg hinit hok tc run
    exact ⟨_, _, _, _, _, _, hs, trace.schedule_eq⟩

/-- A maximal schedule has no legal next copy and action. This is about the
set of runs from the given starts, including any nondeterministic initial choice. -/
def MaximalSchedule {α : Type} (allowed : List (Nat × α) → Prop) (xs : List (Nat × α)) : Prop :=
  allowed xs ∧ ∀ next, ¬ allowed (xs ++ [next])

theorem imaximal_iff (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc)
    (xs : List (Nat × IAction)) :
    MaximalSchedule (SourceSchedule m cmds) xs ↔
      MaximalSchedule (TargetSchedule m.translate (cmds.map encFields)) xs := by
  simp only [MaximalSchedule, ischedule_iff hreg hinit hc hok]

/-! ## Progress of actual steps

Charge each command slot for one Begin and the longest declared plan. Starting
a plan consumes the slot and credits only the effects of that plan. Every Run
consumes at least one effect, including a refusal or a write of the same value.
-/

private def planSize (ds : Option (List EffDecl)) := (ds.getD []).length

private def longest : List (String × Option (List EffDecl)) → Nat
  | [] => 0
  | (_, ds) :: tail => max (planSize ds) (longest tail)

def Machine.maxEffects (m : Machine) := max (planSize m.effects) (longest m.shapes)

private theorem lookup_size (shapes : List (String × Option (List EffDecl))) (k : String)
    (fallback : Option (List EffDecl)) :
    planSize ((lookup shapes k).getD fallback) ≤ max (planSize fallback) (longest shapes) := by
  induction shapes with
  | nil => simp [lookup, longest]
  | cons head tail ih =>
    obtain ⟨key, ds⟩ := head
    by_cases eq : key = k
    · simp [lookup, eq, longest]; omega
    · simp only [lookup, eq, ite_false, longest]; omega

private theorem effects_size (m : Machine) (c : Rec) :
    planSize (m.effectsFor c) ≤ m.maxEffects := by
  unfold Machine.effectsFor Machine.maxEffects
  split
  · apply lookup_size
  · exact Nat.le_max_left _ _

private theorem ieffs_size (ds : List EffDecl) (rs : List (Rec × Option Rec)) :
    (ieffsOf ds rs).length ≤ ds.length := by
  induction ds generalizing rs with
  | nil => simp [ieffsOf]
  | cons d ds ih => cases rs <;> simp [ieffsOf, ih]

private theorem plan_size {s c es em} (h : m.ians s c = some (.plan es em)) :
    es.length ≤ m.maxEffects := by
  obtain ⟨key, _, h⟩ := Option.bind_eq_some_iff.mp h
  have bound := effects_size m key
  unfold Machine.iansFor at h
  split at h
  · split at h <;> simp [Option.map_eq_some_iff] at h
  · rename_i ds hd
    rw [hd] at bound
    split at h
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      exact Nat.le_trans (ieffs_size ds _) bound
    · contradiction

/-- One step per command plus at most one step per declared effect. -/
def Machine.stepBound (m : Machine) (maxc : Nat) (cmds : List Rec) :=
  cmds.length * (maxc * (m.maxEffects + 1))

private def fuel (m : Machine) (maxc : Nat) : SCopy → Nat
  | .idle _ n => (maxc - n) * (m.maxEffects + 1)
  | .running plan pc _ _ _ _ n => (maxc - n) * (m.maxEffects + 1) + (plan.length - pc)
  | .finished | .refused => 0

private theorem after_fuel (m : Machine) (maxc n : Nat) (q : List Rec) :
    fuel m maxc (.after q n) ≤ (maxc - n) * (m.maxEffects + 1) := by
  cases q <;> simp [SCopy.after, fuel]

private theorem slot_fuel (m : Machine) {n : Nat} (hn : n < maxc) :
    (maxc - n) * (m.maxEffects + 1) =
    (maxc - (n + 1)) * (m.maxEffects + 1) + (m.maxEffects + 1) := by
  rw [show maxc - n = maxc - (n + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]

private theorem fuel_set (f : SCopy → Nat) {cs : List SCopy} {p : Nat} {old new : SCopy}
    (get : cs[p]? = some old) (lt : f new < f old) :
    ((cs.set p new).map f).sum < (cs.map f).sum := by
  induction cs generalizing p with
  | nil => simp at get
  | cons c cs ih =>
    cases p with
    | zero => simp at get; subst c; simpa using lt
    | succ p => simpa using ih (p := p) (by simpa using get)

private theorem init_fuel (m : Machine) (maxc : Nat) (cmds : List Rec) :
    ((cmds.map fun c => SCopy.idle [c] 0).map (fuel m maxc)).sum = m.stepBound maxc cmds := by
  induction cmds with
  | nil => simp [Machine.stepBound]
  | cons c cmds ih =>
    simp only [List.map_cons, List.sum_cons, ih, Machine.stepBound, List.length_cons, Nat.add_mul, fuel]
    simp [Nat.add_comm]

private theorem run_fuel {hist s v cs prev} (run : IRun m maxc cmds hist s v cs prev) :
    hist.length + (cs.map (fuel m maxc)).sum ≤ m.stepBound maxc cmds := by
  induction run with
  | init => rw [init_fuel]; simp
  | @now _ _ _ _ _ _ _ rest n _ em _ get hn _ _ _ _ ih
  | @empty _ _ _ _ _ _ _ rest n em _ get hn _ _ ih =>
    have dec := fuel_set (fuel m maxc) (new := .after (rest ++ em) (n + 1)) get (by
      have := after_fuel m maxc (n + 1) (rest ++ em)
      simp only [fuel, slot_fuel m hn] at *
      omega)
    simp only [List.length_cons]; omega
  | @start _ s v cs _ p _ rest n e es em _ get hn ha _ _ _ ih =>
    have dec := fuel_set (fuel m maxc) (new := .running (e :: es) 0 s v em rest (n + 1)) get (by
      have bound := plan_size ha
      simp only [fuel, slot_fuel m hn, Nat.sub_zero]
      omega)
    simp only [List.length_cons]; omega
  | refuse _ get he _ _ ih =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp he
    have dec := fuel_set (fuel m maxc) (new := .refused) get (by simp only [fuel]; omega)
    simp only [List.length_cons]; omega
  | @write _ _ _ _ _ _ plan pc _ rv em q n e _ get he _ _ ih =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp he
    have dec := fuel_set (fuel m maxc)
      (new := if pc + 1 = plan.length then .after (q ++ em) n else .running plan (pc + 1) e.state rv em q n)
      get (by
        have := after_fuel m maxc n (q ++ em)
        simp only [fuel] at this
        split <;> simp only [fuel] <;> omega)
    simp only [List.length_cons]; omega


/-- A bound for the native model alone, independent of the translation. -/
theorem irun_length {hist s v cs prev} (run : IRun m maxc cmds hist s v cs prev) :
    hist.length ≤ m.stepBound maxc cmds :=
  Nat.le_trans (Nat.le_add_right _ _) (run_fuel run)

/-- Once the target checks hold, both models have a common bound on the number
of real actions, even if the source is allowed any command limit. -/
theorem ischedule_length (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc)
    {choices : List (Nat × IAction)}
    (run : SourceSchedule m cmds choices ∨ TargetSchedule m.translate (cmds.map encFields) choices) :
    choices.length ≤ m.stepBound maxc cmds := by
  have src := run.elim id (ischedule_iff hreg hinit hc hok choices).mpr
  obtain ⟨_, _, _, _, _, _, h, rfl⟩ := src
  simpa [schedule] using irun_length (irun_budget_exhaustive hreg hinit hc (fun t ht => (hok t ht).budget) h)

/-- An infinite stream of scheduler decisions has a finite prefix impossible
in both models. Stuttering steps outside Begin and Run are not decisions. -/
theorem ischedule_finite (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc)
    (stream : Nat → Nat × IAction) :
    ∃ n, ¬ SourceSchedule m cmds ((List.range n).map stream) ∧
      ¬ TargetSchedule m.translate (cmds.map encFields) ((List.range n).map stream) := by
  refine ⟨m.stepBound maxc cmds + 1, ?_⟩
  apply not_or.mp
  intro h
  have := ischedule_length hreg hinit hc hok h
  simp at this
  omega

/-! ## Weak fairness over observable schedules

A tick can be idle. A copy is enabled at a prefix if the schedule language
admits a one-action extension for it. For multiple starts this quantifies
over all starts compatible with that prefix. Use one initial state for a
claim about a particular start. A maximal prefix can end in deadlock.
-/

abbrev ITimeline := Nat → Option (Nat × IAction)

def decisions {α : Type} (ticks : Nat → Option (Nat × α)) (n : Nat) := (List.range n).filterMap ticks

def FairSchedule {α : Type} (allowed : List (Nat × α) → Prop) (ticks : Nat → Option (Nat × α)) : Prop :=
  (∀ n, allowed (decisions ticks n)) ∧
  ∀ p n, (∀ k ≥ n, ∃ a, allowed (decisions ticks k ++ [(p, a)])) →
    ∃ k ≥ n, ∃ a, ticks k = some (p, a)

theorem ifair_iff (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc)
    (ticks : ITimeline) :
    FairSchedule (SourceSchedule m cmds) ticks ↔
      FairSchedule (TargetSchedule m.translate (cmds.map encFields)) ticks := by
  simp only [FairSchedule, ischedule_iff hreg hinit hc hok]

private theorem peak (f : Nat → Nat) (b : Nat) (h : ∀ n, f n ≤ b) :
    ∃ n, ∀ k, f k ≤ f n := by
  induction b with
  | zero => exact ⟨0, fun k => Nat.le_trans (h k) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases hits : ∃ n, f n = b + 1
    · obtain ⟨n, hn⟩ := hits
      exact ⟨n, fun k => by rw [hn]; exact h k⟩
    · exact ih fun n => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h n) fun eq => hits ⟨n, eq⟩)

private theorem stable {ticks : ITimeline} {n : Nat}
    (h : ∀ k, (decisions ticks k).length ≤ (decisions ticks n).length) :
    ∀ k ≥ n, decisions ticks k = decisions ticks n ∧ ticks k = none := by
  have idle (k) (eq : decisions ticks k = decisions ticks n) : ticks k = none := by
    have le := h (k + 1)
    rw [← eq] at le
    cases e : ticks k with
    | none => rfl
    | some a => simp [decisions, List.range_succ, e] at le; omega
  intro k hk
  induction hk with
  | refl => exact ⟨rfl, idle n rfl⟩
  | @step k _ ih =>
    have eq : decisions ticks (k + 1) = decisions ticks n := by
      rw [← ih.1]
      simp [decisions, List.range_succ, ih.2]
    exact ⟨eq, idle _ eq⟩

/-- Fair timelines eventually stutter at a common maximal schedule. The bound
controls the number of decisions, not the number of ticks before quiescence. -/
theorem ifair_maximal (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc)
    {ticks : ITimeline}
    (fair : FairSchedule (SourceSchedule m cmds) ticks ∨
      FairSchedule (TargetSchedule m.translate (cmds.map encFields)) ticks) :
    ∃ n, (∀ k ≥ n, ticks k = none) ∧ MaximalSchedule (SourceSchedule m cmds) (decisions ticks n) ∧
      MaximalSchedule (TargetSchedule m.translate (cmds.map encFields)) (decisions ticks n) := by
  obtain ⟨legal, progress⟩ := fair.elim id (ifair_iff hreg hinit hc hok ticks).mpr
  obtain ⟨n, best⟩ := peak (fun k => (decisions ticks k).length) (m.stepBound maxc cmds)
    (fun k => ischedule_length hreg hinit hc hok (.inl (legal k)))
  have tail := stable (ticks := ticks) (n := n) best
  have last : MaximalSchedule (SourceSchedule m cmds) (decisions ticks n) := by
    refine ⟨legal n, ?_⟩
    rintro ⟨p, a⟩ more
    obtain ⟨k, hk, _, step⟩ := progress p n fun k hk => ⟨a, by rwa [(tail k hk).1]⟩
    rw [(tail k hk).2] at step
    contradiction
  exact ⟨n, fun k hk => (tail k hk).2, last, (imaximal_iff hreg hinit hc hok _).mp last⟩

/- Two identical copies finish in reverse index order. This checks that both
definitions retain the actual copy order, including state-preserving steps. -/
namespace ScheduleExample

private def flag : Rec := [("flag", .bool true)]

private def keep : Machine where
  states := [flag]
  keys := ["flag"]
  commands := [[]]
  initial := [flag]
  update := []
  carry := ["flag"]
  invariants := []

example : SourceSchedule keep [[], []] [(1, .now), (0, .now)] := by
  have h0 := IRun.init (m := keep) (maxc := 1) (cmds := [[], []]) (s := flag) (by simp [keep])
  have h1 := IRun.now (p := 1) (c := []) (rest := []) (n := 0) (s' := flag) (em := [])
    h0 rfl (by decide) rfl (by simp) (by simp [keep]) (List.Mem.head _)
  have h2 := IRun.now (p := 0) (c := []) (rest := []) (n := 0) (s' := flag) (em := [])
    h1 rfl (by decide) rfl (by simp) (by simp [keep]) (List.Mem.head _)
  exact ⟨_, _, _, _, _, _, h2, rfl⟩

example : TargetSchedule keep.translate ([[], []].map encFields) [(1, .now), (0, .now)] := by
  let idle : TCopy := ⟨"idle", 0, encFields flag, [], 0, [[]], [], 0⟩
  have h0 := TIRun.init (tm := keep.translate) (cmds := [[], []].map encFields)
    (t := encFields flag) (List.Mem.head _)
  have h1 := TIRun.now (p := 1) (tc := idle) (c := []) (rest := []) (t' := encFields flag)
    (em := []) (b := true) h0 rfl rfl rfl rfl rfl
  have h2 := TIRun.now (p := 0) (tc := idle) (c := []) (rest := []) (t' := encFields flag)
    (em := []) (b := true) h1 rfl rfl rfl rfl rfl
  exact ⟨_, _, h2, rfl⟩

end ScheduleExample

end ChiselTla
