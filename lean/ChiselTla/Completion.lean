import ChiselTla.Schedule

/-!
# From finite command checks to completion

Check target definedness over the listed state and command domains. The
existing reverse evaluator theorem then identifies the result of every
ready command. No decidable equality on nested records is needed.

A guarded write can legitimately refuse its copy. Set `allowRefusal` to
false to require statically unguarded plans and prove actual completion.
-/

namespace ChiselTla

variable {m : Machine} {cmds : List Rec} {maxc : Nat} {allowRefusal : Bool}

/-- A direct command must also admit the equality test used to bump the version. -/
def TIAns.canBegin (s : TRec) (allowRefusal : Bool) : TIAns → Bool
  | .now t _ => (TVal.same (TVal.ofRec t) (TVal.ofRec s)).isSome
  | .plan es _ => allowRefusal || es.all (fun e => !e.ifUnchanged)

/-- Check every pair, including states outside the reachable graph. Failure
of this sufficient check does not imply a reachable error. -/
def Machine.checkBegins (m : Machine) (allowRefusal : Bool) : Bool :=
  m.states.all fun s => m.commands.all fun c =>
    match m.translate.tians (encFields s) (encFields c) with
    | none => false
    | some a => a.canBegin (encFields s) allowRefusal

private theorem begin_answer (total : m.checkBegins allowRefusal = true)
    {s c} (hs : s ∈ m.states) (hc : c ∈ m.commands) :
    ∃ a, m.translate.tians (encFields s) (encFields c) = some a ∧
      a.canBegin (encFields s) allowRefusal = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp total s hs) c hc
  cases eq : m.translate.tians (encFields s) (encFields c) with
  | none => simp [eq] at h
  | some a => exact ⟨a, rfl, by simpa [eq] using h⟩

private theorem begin_agrees (total : m.checkBegins allowRefusal = true)
    {s c a} (hs : s ∈ m.states) (hc : c ∈ m.commands) (ha : m.ians s c = some a) :
    m.translate.tians (encFields s) (encFields c) = some a.enc ∧
      a.enc.canBegin (encFields s) allowRefusal = true := by
  obtain ⟨ta, ht, ok⟩ := begin_answer total hs hc
  obtain ⟨a', ha', rfl⟩ := tians_sound ht
  have := Option.some.inj (ha'.symm.trans ha)
  subst a'
  exact ⟨ht, ok⟩

private def Queued (m : Machine) (q : List Rec) := ∀ c ∈ q, c ∈ m.commands

private theorem Queued.append {q r} (a : Queued m q) (b : Queued m r) : Queued m (q ++ r) :=
  fun c h => (List.mem_append.mp h).elim (a c) (b c)

private theorem Queued.tail {c q} (a : Queued m (c :: q)) : Queued m q :=
  fun x h => a x (List.mem_cons_of_mem _ h)

/-- A pending copy cannot have an empty input or a program counter past
its last effect. All commands, including pending emissions, are in scope. -/
private def Pending (m : Machine) (allowRefusal : Bool) : SCopy → Prop
  | .idle q _ => q ≠ [] ∧ Queued m q
  | .running plan pc _ _ em q _ => pc < plan.length ∧ Queued m em ∧ Queued m q ∧
      (∀ e ∈ plan, allowRefusal = true ∨ e.ifUnchanged = false)
  | .finished => True
  | .refused => allowRefusal = true

private theorem pending_after {q n} (h : Queued m q) : Pending m allowRefusal (.after q n) := by
  cases q with
  | nil => trivial
  | cons c q => exact ⟨List.cons_ne_nil _ _, h⟩

private theorem pending_set {cs : List SCopy} {p : Nat} {x : SCopy}
    (h : ∀ c ∈ cs, Pending m allowRefusal c) (hx : Pending m allowRefusal x) :
    ∀ c ∈ cs.set p x, Pending m allowRefusal c := by
  intro c mem
  rcases List.mem_or_eq_of_mem_set mem with a | rfl
  · exact h _ a
  · exact hx

private theorem pending (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (inputs : Queued m cmds) (total : m.checkBegins allowRefusal = true)
    {hist s v cs prev} (run : IRun m maxc cmds hist s v cs prev) :
    ∀ x ∈ cs, Pending m allowRefusal x := by
  induction run with
  | init =>
    intro x mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    refine ⟨by simp, ?_⟩
    intro e he
    simp at he
    exact he ▸ inputs c hc
  | now _ get _ _ hem _ _ ih
  | empty _ get _ _ hem ih =>
    obtain ⟨_, q⟩ := ih _ (List.mem_of_getElem? get)
    exact pending_set ih (pending_after (q.tail.append hem))
  | start hr get _ ha hem _ _ ih =>
    obtain ⟨_, q⟩ := ih _ (List.mem_of_getElem? get)
    have hs := (IReach.good hinit ⟨_, hr⟩).1
    have ok := (begin_agrees total hs (q _ (List.mem_cons_self ..)) ha).2
    refine pending_set ih ⟨by simp, hem, q.tail, ?_⟩
    intro e he
    simp only [IAns.enc, TIAns.canBegin, Bool.or_eq_true] at ok
    exact ok.imp_right fun h => by simpa [IEff.enc] using List.all_eq_true.mp h e.enc (List.mem_map_of_mem he)
  | refuse _ get he guard _ ih =>
    obtain ⟨_, _, _, guards⟩ := ih _ (List.mem_of_getElem? get)
    exact pending_set ih ((guards _ (List.mem_of_getElem? he)).resolve_right (by simp [guard]))
  | write _ get _ _ _ ih =>
    obtain ⟨lt, em, q, guards⟩ := ih _ (List.mem_of_getElem? get)
    apply pending_set ih
    split
    · exact pending_after (q.append em)
    · exact ⟨by omega, em, q, guards⟩

/-- A command about to start is a listed input or a validated emission. -/
theorem IRun.idle_input (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (inputs : ∀ c ∈ cmds, c ∈ m.commands) (total : m.checkBegins allowRefusal = true)
    {hist s v cs prev} {p : Nat} {c rest n} (run : IRun m maxc cmds hist s v cs prev)
    (get : cs[p]? = some (.idle (c :: rest) n)) : c ∈ m.commands := by
  obtain ⟨_, q⟩ := pending hinit inputs total run _ (List.mem_of_getElem? get)
  exact q c (List.mem_cons_self ..)

/-- A successful finite check discharges the ready-command premise of
the schedule proofs for every copy list drawn from the command domain. -/
theorem iready_of_check (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (inputs : ∀ c ∈ cmds, c ∈ m.commands) (total : m.checkBegins allowRefusal = true) :
    m.IReadyComplete maxc cmds := by
  rintro s v cs prev ⟨_, run⟩ p c rest n a get _ ha
  exact (begin_agrees total (IReach.good hinit ⟨_, run⟩).1 (run.idle_input hinit inputs total get) ha).1

/-- The global checks used below. The finite table is evaluated just once
for all starts. The target safety checks still concern reachable states. -/
structure CompletionChecks (m : Machine) (cmds : List Rec) (maxc : Nat) (allowRefusal : Bool) : Prop where
  regular : m.Regular
  initial : ∀ s ∈ m.initial, s ∈ m.states
  inputs : ∀ c ∈ cmds, c ∈ m.commands
  begins : m.checkBegins allowRefusal = true
  ok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc

theorem CompletionChecks.ready (h : CompletionChecks m cmds maxc allowRefusal) {limit : Nat} :
    m.IReadyComplete limit cmds :=
  iready_of_check h.initial h.inputs h.begins

/-- Restrict the initial nondeterminism before reasoning about enabledness.
The transition rules, domains, copy list and budget are unchanged. -/
def Machine.fromStart (m : Machine) (s : Rec) : Machine := { m with initial := [s] }

theorem CompletionChecks.fromStart (h : CompletionChecks m cmds maxc allowRefusal)
    {s} (hs : s ∈ m.initial) : CompletionChecks (m.fromStart s) cmds maxc allowRefusal := by
  refine ⟨h.regular, ?_, h.inputs, h.begins, ?_⟩
  · intro x hx
    obtain rfl : x = s := List.mem_singleton.mp hx
    exact h.initial _ hs
  · rintro tc ⟨hist, run⟩
    suffices lifted : TIRun m.translate (cmds.map encFields) hist tc by
      have ok := h.ok tc ⟨hist, lifted⟩
      exact ⟨ok.state, ok.plan, ok.queue, ok.budget⟩
    induction run with
    | init ht =>
      obtain rfl := List.mem_singleton.mp (show _ ∈ [encFields s] from ht)
      exact .init (List.mem_map_of_mem hs)
    | now _ get status q ha same ih => exact .now ih get status q ha same
    | empty _ get status q ha ih => exact .empty ih get status q ha
    | start _ get status q ha ne ih => exact .start ih get status q ha ne
    | refuse _ get status plan guard stale ih => exact .refuse ih get status plan guard stale
    | write _ get status plan guard seen hp hw ih => exact .write ih get status plan guard seen hp hw

/-- The same timeline is legal and weakly fair from the same chosen start.
A legal extension from another initial state cannot enable a copy here. -/
theorem ifair_from_start (h : CompletionChecks m cmds maxc allowRefusal)
    {s} (hs : s ∈ m.initial) (ticks : ITimeline) :
    FairSchedule (SourceSchedule (m.fromStart s) cmds) ticks ↔
      FairSchedule (TargetSchedule (m.fromStart s).translate (cmds.map encFields)) ticks := by
  have one := h.fromStart hs
  exact ifair_iff one.regular one.initial one.ready one.ok ticks

private theorem no_next {tm : TMachine} {inputs hist tc}
    (last : MaximalSchedule (TargetSchedule tm inputs) (schedule hist))
    {p a tc'} (step : TIRun tm inputs (⟨p, a, tc⟩ :: hist) tc') : False :=
  last.2 (p, a) ⟨_, _, step, by simp [schedule]⟩

/-- At a maximal schedule each source copy is finished, or explicitly
refused if guards were permitted. No copy is stuck mid-command. -/
def SCopy.settled (allowRefusal : Bool) (x : SCopy) : Prop :=
  x = .finished ∨ (allowRefusal = true ∧ x = .refused)

def TCopy.settled (allowRefusal : Bool) (x : TCopy) : Prop :=
  x.status = "finished" ∨ (allowRefusal = true ∧ x.status = "refused")

private theorem settled_of_related (h : CompletionChecks m cmds maxc allowRefusal)
    {limit hist s v cs prev th tc}
    (run : IRun m limit cmds hist s v cs prev)
    (target : TIRun m.translate (cmds.map encFields) th tc)
    (rel : CfgRel s v cs prev tc)
    (last : MaximalSchedule (TargetSchedule m.translate (cmds.map encFields)) (schedule th)) :
    ∀ x ∈ cs, SCopy.settled allowRefusal x := by
  intro x mem
  have valid := pending h.initial h.inputs h.begins run x mem
  have good := IReach.good h.initial ⟨_, run⟩
  obtain ⟨p, get⟩ := List.getElem?_of_mem mem
  obtain ⟨tcp, atp, related⟩ := rel.2.2.2.get get
  cases x with
  | finished => exact .inl rfl
  | refused => exact .inr ⟨valid, rfl⟩
  | idle q n =>
    obtain ⟨ne, queued⟩ := valid
    cases q with
    | nil => contradiction
    | cons c rest =>
      obtain ⟨status, queue, _⟩ := related
      obtain ⟨a, answer, ok⟩ := begin_answer h.begins good.1 (queued c (List.mem_cons_self ..))
      rw [← rel.1] at answer ok
      rw [List.map_cons] at queue
      exfalso
      cases a with
      | now t em =>
        obtain ⟨b, same⟩ := Option.isSome_iff_exists.mp ok
        exact no_next last (.now target atp status queue answer same)
      | plan es em =>
        cases es with
        | nil => exact no_next last (.empty target atp status queue answer)
        | cons e es => exact no_next last (.start target atp status queue answer (List.cons_ne_nil _ _))
  | running plan pc seen rv em q n =>
    obtain ⟨lt, _⟩ := valid
    obtain ⟨status, hp, hpc, _, observed, _⟩ := related
    let e := plan[pc]'lt
    have atEffect : tcp.plan[tcp.pc]? = some e.enc := by
      rw [hp, hpc, List.getElem?_map, List.getElem?_eq_getElem lt]
      rfl
    exfalso
    by_cases stale : e.enc.ifUnchanged = true ∧ tc.version ≠ tcp.readVersion
    · exact no_next last (.refuse target atp status atEffect stale.1 stale.2)
    · obtain ⟨hs, states⟩ := good.2.2 _ mem
      have he := states e (List.getElem_mem lt)
      have cmp : Comparable seen e.state := fun k a b ha hb => ((h.regular.agree hs he) k a b ha hb).2
      obtain ⟨patch, wrote⟩ := tpatched_enc seen e.state e.writes cmp s m.keys
      rw [← rel.1] at patch
      exact no_next last (.write target atp status atEffect stale observed patch wrote)

/-- For a maximal schedule the conclusion holds for every witnessing run,
even if several different initial states admit the same choices. -/
def SettledSchedule (m : Machine) (cmds : List Rec) (allowRefusal : Bool)
    (xs : List (Nat × IAction)) : Prop :=
  (∀ limit hist s v cs prev, IRun m limit cmds hist s v cs prev → schedule hist = xs →
    ∀ x ∈ cs, SCopy.settled allowRefusal x) ∧
  (∀ th tc, TIRun m.translate (cmds.map encFields) th tc → schedule th = xs →
    ∀ x ∈ tc.copies, TCopy.settled allowRefusal x)

theorem imaximal_settled (h : CompletionChecks m cmds maxc allowRefusal)
    {xs} (last : MaximalSchedule (TargetSchedule m.translate (cmds.map encFields)) xs) :
    SettledSchedule m cmds allowRefusal xs := by
  constructor
  · rintro limit hist s v cs prev run rfl
    obtain ⟨_, _, target, trace, rel⟩ := irun_forward h.regular h.initial h.ready run
    rw [trace.schedule_eq] at last
    exact settled_of_related h run target rel last
  · rintro th tc target rfl x hx
    obtain ⟨_, _, _, _, _, run, _, rel⟩ := irun_backward h.regular h.initial h.ok tc target
    obtain ⟨p, get⟩ := List.getElem?_of_mem hx
    obtain ⟨src, get', related⟩ := rel.2.2.2.get' get
    rcases settled_of_related h run target rel last src (List.mem_of_getElem? get') with rfl | ⟨ok, rfl⟩
    · exact .inl related
    · exact .inr ⟨ok, related⟩

/-- Both models admit the final prefix and all their copies have settled.
With allowRefusal = false, every copy finished. -/
def Completed (m : Machine) (cmds : List Rec) (allowRefusal : Bool) (ticks : ITimeline) : Prop :=
  ∃ n, (∀ k ≥ n, ticks k = none) ∧
    MaximalSchedule (SourceSchedule m cmds) (decisions ticks n) ∧
    MaximalSchedule (TargetSchedule m.translate (cmds.map encFields)) (decisions ticks n) ∧
    SettledSchedule m cmds allowRefusal (decisions ticks n)

theorem ifair_completion (h : CompletionChecks m cmds maxc allowRefusal)
    {ticks : ITimeline} (fair : FairSchedule (SourceSchedule m cmds) ticks ∨
      FairSchedule (TargetSchedule m.translate (cmds.map encFields)) ticks) :
    Completed m cmds allowRefusal ticks := by
  obtain ⟨n, tail, src, tgt⟩ := ifair_maximal h.regular h.initial h.ready h.ok fair
  exact ⟨n, tail, src, tgt, imaximal_settled h tgt⟩

theorem ifair_completion_from_start (h : CompletionChecks m cmds maxc allowRefusal)
    {s} (hs : s ∈ m.initial) {ticks : ITimeline}
    (fair : FairSchedule (SourceSchedule (m.fromStart s) cmds) ticks ∨
      FairSchedule (TargetSchedule (m.fromStart s).translate (cmds.map encFields)) ticks) :
    Completed (m.fromStart s) cmds allowRefusal ticks :=
  ifair_completion (h.fromStart hs) fair


/-! ## Existence

A conditional completion theorem alone could hold because there is no fair
timeline. Starting at any listed state, extend the empty schedule until no
action remains. The length bound makes this a finite construction.
-/

private theorem extend_schedule {allowed : List (Nat × IAction) → Prop} {bound : Nat}
    (bounded : ∀ xs, allowed xs → xs.length ≤ bound)
    (remaining : Nat) (xs : List (Nat × IAction)) (room : bound ≤ xs.length + remaining)
    (legal : ∀ k, allowed (xs.take k)) :
    ∃ ys, MaximalSchedule allowed ys ∧ ∀ k, allowed (ys.take k) := by
  have here : allowed xs := by simpa using legal xs.length
  induction remaining generalizing xs with
  | zero =>
    refine ⟨xs, ⟨here, fun a ha => ?_⟩, legal⟩
    have := bounded _ ha
    simp at this
    omega
  | succ n ih =>
    by_cases more : ∃ a, allowed (xs ++ [a])
    · obtain ⟨a, ha⟩ := more
      apply ih (xs ++ [a]) _ _ ha
      · simp; omega
      · intro k
        by_cases short : k ≤ xs.length
        · rw [List.take_append_of_le_length short]
          exact legal k
        · rwa [List.take_of_length_le (by simp; omega)]
    · exact ⟨xs, ⟨here, fun a ha => more ⟨a, ha⟩⟩, legal⟩

private theorem decisions_list (xs : List (Nat × IAction)) (k : Nat) :
    decisions (fun i => xs[i]?) k = xs.take k := by
  induction k with
  | zero => simp [decisions]
  | succ k ih =>
    unfold decisions at *
    rw [List.range_succ, List.filterMap_append, ih, List.take_add_one]
    cases e : xs[k]? <;> simp [e]

/-- All chosen starts admit at least one fair timeline common to both models.
Every such timeline settles, by ifair_completion_from_start. -/
theorem ifair_exists_from_start (h : CompletionChecks m cmds maxc allowRefusal)
    {s} (hs : s ∈ m.initial) :
    ∃ ticks, FairSchedule (SourceSchedule (m.fromStart s) cmds) ticks ∧
      FairSchedule (TargetSchedule (m.fromStart s).translate (cmds.map encFields)) ticks ∧
      Completed (m.fromStart s) cmds allowRefusal ticks := by
  have one := h.fromStart hs
  have bounded (xs) (hx : SourceSchedule (m.fromStart s) cmds xs) :=
    ischedule_length one.regular one.initial one.ready one.ok (.inl hx)
  have init : SourceSchedule (m.fromStart s) cmds [] :=
    ⟨maxc, _, _, _, _, _, IRun.init (s := s) (List.mem_singleton.mpr rfl), rfl⟩
  obtain ⟨ys, last, legal⟩ := extend_schedule bounded ((m.fromStart s).stepBound maxc cmds)
    [] (by simp) (fun _ => by simpa using init)
  have fair : FairSchedule (SourceSchedule (m.fromStart s) cmds) (fun i => ys[i]?) := by
    refine ⟨fun k => by rw [decisions_list]; exact legal k, ?_⟩
    intro p n enabled
    obtain ⟨a, ha⟩ := enabled (n + ys.length) (by omega)
    rw [decisions_list, List.take_of_length_le (by omega)] at ha
    exact False.elim (last.2 (p, a) ha)
  exact ⟨_, fair, (ifair_from_start h hs _).mp fair, ifair_completion one (.inl fair)⟩

end ChiselTla
