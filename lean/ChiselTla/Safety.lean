import ChiselTla.Certificate
import ChiselTla.InterleaveReplay

/-! Safety for arbitrary interleavings. Forget the queue and let any copy
read at any reachable state. A guarded write still requires the original
state. This overapproximation also admits crashes, retries, failures and
explicit environment steps, without making a progress assumption. -/
namespace ChiselTla.Safety

open scoped List
local instance : DecidableEq Rec := recEq

/-- Each write is paired with the snapshot used to infer its changed fields.
Even the second guard compares versions with the original read. -/
def writes (m : Machine) (s c : Rec) : List (Rec × IEff) :=
  match m.ians s c with
  | some (.now t _) => [(s, ⟨t, none, true⟩)]
  | some (.plan es _) => (s :: es.map IEff.state).zip es
  | none => []

/-- The sequential runner replaces the whole state on success or declared
failure. A crash or an undeclared failure preserves the last committed state. -/
def outcomes (m : Machine) (s c : Rec) : List Rec :=
  (do
    let key ← m.planKey s c
    let ds ← m.effectsFor key
    let rs ← evalEffs { state := s, command := c } ds
    pure (rs.flatMap fun (r : Rec × Option Rec) => r.1 :: r.2.toList)).getD []

abbrev Environment := List (Rec × Rec)

inductive Reach (m : Machine) (env : Environment) : Rec → Prop
  | init {s} : s ∈ m.initial → Reach m env s
  | interrupt {s} : Reach m env s → Reach m env s
  | external {s t} : Reach m env s → (s, t) ∈ env → Reach m env t
  | replace {s c t} : Reach m env s → c ∈ m.commands → t ∈ outcomes m s c → Reach m env t
  | commit {s now c seen e} : Reach m env s → Reach m env now → c ∈ m.commands →
      (seen, e) ∈ writes m s c → (e.ifUnchanged = true → now = s) →
      Reach m env (patched m.keys now seen e.state e.writes)

def Holds (m : Machine) (s : Rec) : Prop :=
  (∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true) ∧
  (∀ f ∈ m.translate.invariants, f.eval { state := encFields s, command := [] } = some true)

def Stable (m : Machine) (region : List Rec) (s : Rec) (w : Rec × IEff) : Prop :=
  ∀ now ∈ region, (w.2.ifUnchanged = true → now = s) →
    let t := patched m.keys now w.1 w.2.state w.2.writes
    t ∈ region ∧ (wrote m.keys w.1 w.2.state w.2.writes = false → t = now)

instance (m s) : Decidable (Holds m s) := by unfold Holds; infer_instance

instance (m region s w) : Decidable (Stable m region s w) := by
  unfold Stable
  infer_instance

def Valid (m : Machine) (env : Environment) (region : List Rec) : Prop :=
  m.initial ≠ [] ∧ m.commands ≠ [] ∧ m.invariants ≠ [] ∧
  (∀ s ∈ m.initial, s ∈ m.states ∧ s ∈ region) ∧ m.checkBegins true = true ∧
  (∀ p ∈ env, p.1 ∈ region → p.2 ∈ region) ∧
  ∀ s ∈ region, s ∈ m.states ∧ Holds m s ∧
    ∀ c ∈ m.commands, (∀ t ∈ outcomes m s c, t ∈ region) ∧
      ∀ w ∈ writes m s c, Stable m region s w

instance (m env region) : Decidable (Valid m env region) := by
  unfold Valid
  infer_instance

variable {m : Machine} {env : Environment} {region : List Rec} {s t : Rec}

theorem closed (h : Valid m env region) (hs : Reach m env s) : s ∈ region := by
  obtain ⟨_, _, _, initial, _, ext, step⟩ := h
  induction hs with
  | init hi => exact (initial _ hi).2
  | interrupt _ ih => exact ih
  | external _ he ih => exact ext _ he ih
  | replace _ hc ht ih => exact ((step _ ih).2.2 _ hc).1 _ ht
  | commit _ _ hc hw guard read now => exact (((step _ read).2.2 _ hc).2 _ hw _ now guard).1

private theorem paired {α β : Type} {xs : List α} {ys : List β} {i : Nat} {x : α} {y : β}
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) : (x, y) ∈ xs.zip ys := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  have lt : i < (xs.zip ys).length := by simp only [List.length_zip]; omega
  exact List.getElem_zip (h := lt) ▸ List.getElem_mem lt

/-- Remember where a running copy read its plan, even across intervening writes. -/
private def Tracks (m : Machine) (env : Environment) (s : Rec) (v : Nat) : SCopy → Prop
  | .running plan pc seen rv em _ _ =>
      ∃ origin c, Reach m env origin ∧ c ∈ m.commands ∧
        m.ians origin c = some (.plan plan em) ∧
        (origin :: plan.map IEff.state)[pc]? = some seen ∧ rv ≤ v ∧ (v = rv → s = origin)
  | _ => True

private theorem after {q n v} : Tracks m env s v (.after q n) := by cases q <;> trivial

private theorem shift {v d : Nat} {x : SCopy} (hx : Tracks m env s v x)
    (same : d = 0 → t = s) : Tracks m env t (v + d) x := by
  cases x with
  | running _ _ _ rv _ _ _ =>
    obtain ⟨o, c, reach, hc, ha, seen, le, eq⟩ := hx
    exact ⟨o, c, reach, hc, ha, seen, by omega, fun h => (same (by omega)).trans (eq (by omega))⟩
  | _ => trivial

private theorem commit {origin c seen now} {e : IEff}
    (h : Valid m env region) (read : Reach m env origin) (cur : Reach m env now)
    (hc : c ∈ m.commands) (hw : (seen, e) ∈ writes m origin c)
    (guard : e.ifUnchanged = true → now = origin) :
    let t := patched m.keys now seen e.state e.writes
    Reach m env t ∧ ((if wrote m.keys seen e.state e.writes then 1 else 0 : Nat) = 0 → t = now) := by
  have step := h.2.2.2.2.2.2
  have stable := ((step _ (closed h read)).2.2 _ hc).2 _ hw _ (closed h cur) guard
  exact ⟨.commit read cur hc hw guard, fun zero => stable.2 (by simpa using zero)⟩

private theorem trackedCommit {v rv n : Nat} {plan : List IEff} {pc : Nat} {seen em q} {e : IEff}
    (h : Valid m env region) (cur : Reach m env s)
    (track : Tracks m env s v (.running plan pc seen rv em q n)) (he : plan[pc]? = some e)
    (enabled : ¬ (e.ifUnchanged = true ∧ v ≠ rv)) :
    let t := patched m.keys s seen e.state e.writes
    Reach m env t ∧ ((if wrote m.keys seen e.state e.writes then 1 else 0 : Nat) = 0 → t = s) := by
  obtain ⟨origin, c, read, hc, ha, snap, _, fresh⟩ := track
  have hw : (seen, e) ∈ writes m origin c := by
    simp only [writes, ha]
    exact paired snap he
  have guard : e.ifUnchanged = true → s = origin :=
    fun g => fresh (Decidable.byContradiction fun stale => enabled ⟨g, stale⟩)
  exact commit h read cur hc hw guard

/-- Every concrete source prefix is included, including in-flight writes. -/
private theorem tracks (h : Valid m env region) {cmds : List Rec} (inputs : ∀ c ∈ cmds, c ∈ m.commands)
    {limit hist s v cs prev} (run : IRun m limit cmds hist s v cs prev) :
    Reach m env s ∧ ∀ x ∈ cs, Tracks m env s v x := by
  have hi : ∀ s ∈ m.initial, s ∈ m.states := fun _ hs => (h.2.2.2.1 _ hs).1
  have total := h.2.2.2.2.1
  induction run with
  | init hs =>
    refine ⟨.init hs, fun x hx => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    trivial
  | @now _ s v cs _ p c rest n t em run get _ ha _ _ _ ih =>
    have hc := run.idle_input hi inputs total get
    have hw : (s, ⟨t, none, true⟩) ∈ writes m s c := by simp [writes, ha]
    obtain ⟨next, same⟩ := commit h ih.1 ih.1 hc hw (fun _ => rfl)
    refine ⟨next, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with old | rfl
    · exact shift (ih.2 _ old) same
    · exact after
  | empty _ _ _ _ _ ih =>
    refine ⟨ih.1, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with old | rfl
    · exact ih.2 _ old
    · exact after
  | start run get _ ha _ _ _ ih =>
    refine ⟨ih.1, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with old | rfl
    · exact ih.2 _ old
    · exact ⟨_, _, ih.1, run.idle_input hi inputs total get, ha, rfl, Nat.le_refl _, fun _ => rfl⟩
  | refuse _ _ _ _ _ ih =>
    refine ⟨ih.1, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with old | rfl
    · exact ih.2 _ old
    · trivial
  | @write _ s v cs _ p plan pc seen rv em q n e _ get he enabled _ ih =>
    have track := ih.2 _ (List.mem_of_getElem? get)
    obtain ⟨next, same⟩ := trackedCommit h ih.1 track he enabled
    refine ⟨next, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with old | rfl
    · exact shift (ih.2 _ old) same
    · by_cases last : pc + 1 = plan.length <;> simp only [last, ite_true, ite_false]
      · exact after
      · obtain ⟨origin, c, read, hc, ha, _, le, fresh⟩ := track
        refine ⟨origin, c, read, hc, ha, ?_, by omega, fun eq => ?_⟩
        · simp [he]
        · exact (same (by omega)).trans (fresh (by omega))

theorem covers (h : Valid m env region) {cmds : List Rec} (inputs : ∀ c ∈ cmds, c ∈ m.commands)
    {limit s v cs prev} (r : IReach m limit cmds s v cs prev) : Reach m env s := by
  obtain ⟨_, run⟩ := r
  exact (tracks h inputs run).1

/-- A target Begin must be admissible on the source side, including
emissions and planned states that are not themselves committed. -/
def AnswerOk (m : Machine) : IAns → Prop
  | .now t em => t ∈ m.states ∧ ∀ x ∈ em, x ∈ m.commands
  | .plan es em => (∀ x ∈ em, x ∈ m.commands) ∧ (∀ e ∈ es, e.state ∈ m.states) ∧
      ∀ e ∈ es, ∀ ws ∈ e.writes.toList, ∀ k ∈ ws, k ∈ m.keys

instance (m a) : Decidable (AnswerOk m a) := by
  cases a <;> unfold AnswerOk <;> infer_instance

def Answers (m : Machine) : Prop :=
  ∀ s ∈ m.states, ∀ c ∈ m.commands, ∀ a ∈ (m.ians s c).toList, AnswerOk m a

instance (m) : Decidable (Answers m) := by unfold Answers; infer_instance

private theorem backwardChecks (h : Valid m env region) (answers : Answers m)
    {cmds : List Rec} (inputs : ∀ c ∈ cmds, c ∈ m.commands) (limit : Nat) :
    BackwardChecks m limit cmds := by
  have hi : ∀ s ∈ m.initial, s ∈ m.states := fun _ hs => (h.2.2.2.1 _ hs).1
  have begin {hist s v cs prev} {p : Nat} {c rest n a} (run : IRun m limit cmds hist s v cs prev)
      (get : cs[p]? = some (.idle (c :: rest) n)) (ha : m.ians s c = some a) : AnswerOk m a :=
    answers _ (IReach.good hi ⟨_, run⟩).1 _ (run.idle_input hi inputs h.2.2.2.2.1 get) _ (by simp [ha])
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ run get ha
    exact begin run get ha
  · intro _ _ _ _ _ _ _ _ _ _ _ run get ha
    obtain ⟨emits, states, fields⟩ := begin run get ha
    exact ⟨emits, states, fun e he ws hw => fields e he ws (by simp [hw])⟩
  · intro hist s v cs prev p pc plan seen rv em q n e run get he enabled
    obtain ⟨cur, copies⟩ := tracks h inputs run
    have next := (trackedCommit h cur (copies _ (List.mem_of_getElem? get)) he enabled).1
    exact (h.2.2.2.2.2.2 _ (closed h next)).1

/-- Successful-effect prefixes match in both directions. The reverse
budget is local to the prefix, even for a cycle with no finite reserve. -/
def Correspondence (m : Machine) (env : Environment) : Prop :=
  (∀ s, Reach m env s → Holds m s) ∧
  ∀ cmds : List Rec, (∀ c ∈ cmds, c ∈ m.commands) →
    (∀ limit hist s v cs prev, IRun m limit cmds hist s v cs prev →
      Holds m s ∧ ∃ tc th, TIRun m.translate (cmds.map encFields) th tc ∧
        TraceRel hist th ∧ CfgRel s v cs prev tc) ∧
    (∀ th tc, TIRun m.translate (cmds.map encFields) th tc →
      (∀ f ∈ m.translate.invariants, f.eval { state := tc.state, command := [] } = some true) ∧
      ∃ s v cs prev hist, IRun m th.length cmds hist s v cs prev ∧ TraceRel hist th ∧ CfgRel s v cs prev tc) ∧
    SourceSchedule m cmds = TargetSchedule m.translate (cmds.map encFields)

private theorem correspondence (regular : Certificate.RegularTable m) (h : Valid m env region) (answers : Answers m) :
    Correspondence m env := by
  have ok : ∀ s, Reach m env s → Holds m s :=
    fun _ hs => (h.2.2.2.2.2.2 _ (closed h hs)).2.1
  refine ⟨ok, ?_⟩
  intro cmds inputs
  have hi : ∀ s ∈ m.initial, s ∈ m.states := fun _ hs => (h.2.2.2.1 _ hs).1
  have forward {limit hist s v cs prev} (run : IRun m limit cmds hist s v cs prev) :=
    irun_forward (Certificate.regular regular) hi (iready_of_check hi inputs h.2.2.2.2.1) run
  have backward {th tc} (run : TIRun m.translate (cmds.map encFields) th tc) :=
    irun_backward_checked (Certificate.regular regular) hi run
      (.inr ⟨backwardChecks h answers inputs th.length, Nat.le_refl _⟩)
  refine ⟨fun _ _ _ _ _ _ run => ⟨ok _ (covers h inputs ⟨_, run⟩), forward run⟩, ?_, ?_⟩
  · intro th tc run
    obtain ⟨s, v, cs, prev, hist, src, trace, rel⟩ := backward run
    refine ⟨?_, s, v, cs, prev, hist, src, trace, rel⟩
    rw [rel.1]
    exact (ok _ (covers h inputs ⟨_, src⟩)).2
  · funext choices
    apply propext
    constructor
    · rintro ⟨_, _, _, _, _, _, run, rfl⟩
      obtain ⟨_, _, tgt, trace, _⟩ := forward run
      exact ⟨_, _, tgt, trace.schedule_eq.symm⟩
    · rintro ⟨_, _, run, rfl⟩
      obtain ⟨_, _, _, _, _, src, trace, _⟩ := backward run
      exact ⟨_, _, _, _, _, _, src, trace.schedule_eq⟩

/-- Fixing the start prevents a schedule from matching only by switching to
a different initial state. -/
structure Guarantee (m : Machine) (env : Environment) : Prop where
  allStarts : Correspondence m env
  fromStart : ∀ start ∈ m.initial, Correspondence (m.fromStart start) env

theorem sound (regular : Certificate.RegularTable m) (h : Valid m env region) (answers : Answers m) :
    Guarantee m env := by
  refine ⟨correspondence regular h answers, ?_⟩
  intro start hs
  refine correspondence (m := m.fromStart start) (region := region) regular ?_ answers
  refine ⟨List.cons_ne_nil _ _, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro x hx
  obtain rfl : x = start := List.mem_singleton.mp hx
  exact h.2.2.2.1 _ hs

theorem replay_from_start (h : Guarantee m env) {start cmds th tc}
    (hs : start ∈ m.initial) (inputs : ∀ c ∈ cmds, c ∈ m.commands)
    (target : TIRun (m.fromStart start).translate (cmds.map encFields) th tc) :
    ∃ result, replaySchedule (m.fromStart start) cmds start (schedule th) = some result ∧
      CfgRel result.state result.version result.copies result.previous tc := by
  obtain ⟨_, s, v, cs, prev, _, run, trace, rel⟩ := ((h.fromStart start hs).2 cmds inputs).2.1 th tc target
  obtain ⟨x, hx, replay⟩ := run.replays
  have eq : x = start := List.mem_singleton.mp hx
  rw [eq, trace.schedule_eq] at replay
  exact ⟨⟨s, v, cs, prev⟩, replay, rel⟩

theorem fair_iff (h : Correspondence m env) {cmds : List Rec} (inputs : ∀ c ∈ cmds, c ∈ m.commands)
    (ticks : ITimeline) : FairSchedule (SourceSchedule m cmds) ticks ↔
      FairSchedule (TargetSchedule m.translate (cmds.map encFields)) ticks := by
  rw [(h.2 cmds inputs).2.2]

theorem maximal_iff (h : Correspondence m env) {cmds : List Rec} (inputs : ∀ c ∈ cmds, c ∈ m.commands)
    (xs : List (Nat × IAction)) : MaximalSchedule (SourceSchedule m cmds) xs ↔
      MaximalSchedule (TargetSchedule m.translate (cmds.map encFields)) xs := by
  rw [(h.2 cmds inputs).2.2]

end ChiselTla.Safety
