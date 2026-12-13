import ChiselTla.Certificate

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

def Valid (m : Machine) (env : Environment) (region : List Rec) : Prop :=
  m.initial ≠ [] ∧ m.commands ≠ [] ∧ m.invariants ≠ [] ∧
  (∀ s ∈ m.initial, s ∈ m.states ∧ s ∈ region) ∧ m.checkBegins true = true ∧
  (∀ p ∈ env, p.1 ∈ region → p.2 ∈ region) ∧
  ∀ s ∈ region, s ∈ m.states ∧ Holds m s ∧
    ∀ c ∈ m.commands, (∀ t ∈ outcomes m s c, t ∈ region) ∧
      ∀ w ∈ writes m s c, Stable m region s w

instance (m env region) : Decidable (Valid m env region) := by
  unfold Valid Holds Stable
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

/-- Every concrete source prefix is included, including in-flight writes. -/
theorem covers (h : Valid m env region) {cmds : List Rec} (inputs : ∀ c ∈ cmds, c ∈ m.commands)
    {limit s v cs prev} (r : IReach m limit cmds s v cs prev) : Reach m env s := by
  obtain ⟨hist, run⟩ := r
  have hi : ∀ s ∈ m.initial, s ∈ m.states := fun _ hs => (h.2.2.2.1 _ hs).1
  have total := h.2.2.2.2.1
  suffices Reach m env s ∧ ∀ x ∈ cs, Tracks m env s v x from this.1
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
    obtain ⟨origin, c, read, hc, ha, snap, le, fresh⟩ := ih.2 _ (List.mem_of_getElem? get)
    have hw : (seen, e) ∈ writes m origin c := by
      simp only [writes, ha]
      exact paired snap he
    have guard : e.ifUnchanged = true → s = origin :=
      fun g => fresh (Decidable.byContradiction fun stale => enabled ⟨g, stale⟩)
    obtain ⟨next, same⟩ := commit h read ih.1 hc hw guard
    refine ⟨next, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with old | rfl
    · exact shift (ih.2 _ old) same
    · by_cases last : pc + 1 = plan.length <;> simp only [last, ite_true, ite_false]
      · exact after
      · refine ⟨origin, c, read, hc, ha, ?_, by omega, fun eq => ?_⟩
        · simp [he]
        · exact (same (by omega)).trans (fresh (by omega))

/-- The successful-effect schedule model additionally preserves the copy,
action and state of each step in the translated history. -/
def Guarantee (m : Machine) (env : Environment) : Prop :=
  (∀ s, Reach m env s → Holds m s) ∧
  ∀ cmds : List Rec, (∀ c ∈ cmds, c ∈ m.commands) →
    ∀ limit hist s v cs prev, IRun m limit cmds hist s v cs prev →
      Holds m s ∧ ∃ tc th, TIRun m.translate (cmds.map encFields) th tc ∧
        TraceRel hist th ∧ CfgRel s v cs prev tc

theorem sound (regular : Certificate.RegularTable m) (h : Valid m env region) : Guarantee m env := by
  have ok : ∀ s, Reach m env s → Holds m s :=
    fun _ hs => (h.2.2.2.2.2.2 _ (closed h hs)).2.1
  refine ⟨ok, ?_⟩
  intro cmds inputs limit hist s v cs prev run
  have hi : ∀ s ∈ m.initial, s ∈ m.states := fun _ hs => (h.2.2.2.1 _ hs).1
  exact ⟨ok _ (covers h inputs ⟨_, run⟩),
    irun_forward (Certificate.regular regular) hi (iready_of_check hi inputs h.2.2.2.2.1) run⟩

end ChiselTla.Safety
