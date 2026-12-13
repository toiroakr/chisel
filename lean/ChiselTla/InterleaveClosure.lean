import ChiselTla.Completion

/-!
# Checking interleaving safety without exploring schedules

For each listed state and command, check the answer, including each effect
patched against every pair of observed and current states. Assign a reserve
to each command for the work it emits, including transitive emissions.
Reserves may depend on state. Every update must preserve or decrease the
reserve of any other pending command, even on a different copy.
Induction on target histories gives the domain and budget facts in TOk.
Use CompletionChecks.ofClosed to combine this with the definedness check.
-/

namespace ChiselTla

namespace Closure

-- Domain membership needs literal record equality, including field order.
mutual
  private def same : TVal → TVal → Bool
    | .bool a, .bool b => a == b
    | .int a, .int b => a == b
    | .str a, .str b => a == b
    | .null, .null | .emptyObject, .emptyObject => true
    | .record xs, .record ys => fields xs ys
    | .seq xs, .seq ys => items xs ys
    | _, _ => false
  private def fields : TRec → TRec → Bool
    | [], [] => true
    | (k,v) :: xs, (l,w) :: ys => k == l && same v w && fields xs ys
    | _, _ => false
  private def items : List TVal → List TVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => same x y && items xs ys
    | _, _ => false
end

mutual
  private theorem same_iff (a b : TVal) : same a b = true ↔ a = b := by
    cases a <;> cases b <;> simp [same]
    · exact fields_iff _ _
    · exact items_iff _ _
  private theorem fields_iff (a b : TRec) : fields a b = true ↔ a = b := by
    cases a with
    | nil => cases b <;> simp [fields]
    | cons x xs =>
      obtain ⟨k,v⟩ := x
      cases b with
      | nil => simp [fields]
      | cons y ys =>
        obtain ⟨l,w⟩ := y
        simp [fields, same_iff v w, fields_iff xs ys, and_assoc]
  private theorem items_iff (a b : List TVal) : items a b = true ↔ a = b := by
    cases a with
    | nil => cases b <;> simp [items]
    | cons x xs =>
      cases b with
      | nil => simp [items]
      | cons y ys => simp [items, same_iff x y, items_iff xs ys]
end

def recordEq : DecidableEq TRec := fun x y => decidable_of_iff _ (fields_iff x y)

variable (tm : TMachine) (reserve : TRec → Nat) (maxc : Nat)

/-- Each pending command takes one slot itself, plus its reserve for emissions. -/
def cost (q : List TRec) := (q.map fun c => reserve c + 1).sum

variable (work : TRec → TRec → Nat)

/-- A step cannot increase any pending command's reserve. -/
def Decreases (s t : TRec) := ∀ c ∈ tm.commands, work t c ≤ work s c

def EffectOk (e : TIEff) : Prop :=
  e.state ∈ tm.states ∧
  (∀ ws ∈ e.writes.toList, ∀ k ∈ ws, k ∈ tm.keys) ∧
  ∀ seen ∈ tm.states, ∀ now ∈ tm.states,
    ∀ t ∈ (tpatched seen e.state e.writes now tm.keys).toList,
      t ∈ tm.states ∧ Decreases tm work now t

/-- A direct step can pay for children with the drop in reserve. A plan
must afford them immediately, before it performs any of its writes. -/
def AnswerOk (s c : TRec) : TIAns → Prop
  | .now t em => t ∈ tm.states ∧ Decreases tm work s t ∧ (∀ x ∈ em, x ∈ tm.commands) ∧
      cost (work t) em ≤ work s c
  | .plan es em => (∀ e ∈ es, EffectOk tm work e) ∧ (∀ x ∈ em, x ∈ tm.commands) ∧
      cost (work s) em ≤ work s c

/-- Check defined answers only. A missing answer or patch cannot generate
a target step. Completion separately requires checkBegins and Regular. -/
def Ranked : Prop :=
  ∀ s ∈ tm.states, ∀ c ∈ tm.commands, ∀ a ∈ (tm.tians s c).toList, AnswerOk tm work s c a

abbrev Closed := Ranked tm (fun _ => reserve)

private structure Safe (s : TRec) (c : TCopy) : Prop where
  snap : c.snap ∈ tm.states
  plan : ∀ e ∈ c.plan, EffectOk tm work e
  queue : ∀ x ∈ c.queue, x ∈ tm.commands
  emits : ∀ x ∈ c.emits, x ∈ tm.commands
  idle : c.status = "idle" → c.queue ≠ []
  bound : c.started + cost (work s) c.queue + cost (work s) c.emits ≤ maxc

variable {tm reserve maxc work} {s t : TRec}

private theorem cost_append (a b : List TRec) :
    cost reserve (a ++ b) = cost reserve a + cost reserve b := by simp [cost]

private theorem cost_cons (a : TRec) (b : List TRec) :
    cost reserve (a :: b) = reserve a + 1 + cost reserve b := by simp [cost]

private theorem cheaper (drop : Decreases tm work s t) {q} (hq : ∀ c ∈ q, c ∈ tm.commands) :
    cost (work t) q ≤ cost (work s) q := by
  induction q with
  | nil => exact Nat.le_refl _
  | cons c q ih =>
    obtain ⟨hc, hq⟩ := List.forall_mem_cons.mp hq
    rw [cost_cons, cost_cons]
    exact Nat.add_le_add (Nat.add_le_add_right (drop c hc) _) (ih hq)

private theorem Safe.shift {c : TCopy} (h : Safe tm maxc work s c) (drop : Decreases tm work s t) :
    Safe tm maxc work t c := by
  exact ⟨h.snap, h.plan, h.queue, h.emits, h.idle,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (cheaper drop h.queue) _) (cheaper drop h.emits)) h.bound⟩

private theorem Safe.advance {c : TCopy} (h : Safe tm maxc work s c) :
    Safe tm maxc work s c.advance := by
  unfold TCopy.advance
  split
  · refine ⟨h.snap, h.plan, ?_, by simp, ?_, ?_⟩
    · exact List.forall_mem_append.mpr ⟨h.queue, h.emits⟩
    · simp [TCopy.settle]
    · simpa [TCopy.settle, cost, Nat.add_assoc] using h.bound
  · exact ⟨h.snap, h.plan, h.queue, h.emits, h.idle, h.bound⟩

private theorem Safe.settle {c : TCopy} (h : Safe tm maxc work s c)
    {cmd rest em} (q : c.queue = cmd :: rest) (valid : ∀ x ∈ em, x ∈ tm.commands)
    (drop : Decreases tm work s t) (budget : cost (work t) em ≤ work s cmd) :
    Safe tm maxc work t (c.settle (rest ++ em) (c.started + 1)) := by
  have hq := h.queue
  have hb := h.bound
  rw [q] at hq hb
  rw [cost_cons] at hb
  refine ⟨h.snap, h.plan, ?_, h.emits, ?_, ?_⟩
  · exact List.forall_mem_append.mpr ⟨(List.forall_mem_cons.mp hq).2, valid⟩
  · simp [TCopy.settle]
  · have := cheaper drop (List.forall_mem_cons.mp hq).2
    have := cheaper drop h.emits
    simp only [TCopy.settle, cost_append]
    omega

private theorem Safe.seen {c : TCopy} (h : Safe tm maxc work s c) {seen}
    (hs : c.seen = some seen) : seen ∈ tm.states := by
  unfold TCopy.seen at hs
  split at hs
  · exact Option.some.inj hs ▸ h.snap
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact (h.plan e (List.mem_of_getElem? he)).1

private theorem safe_set {cs : List TCopy} {p x}
    (all : ∀ c ∈ cs, Safe tm maxc work s c) (hx : Safe tm maxc work s x) :
    ∀ c ∈ cs.set p x, Safe tm maxc work s c := by
  intro c hc
  rcases List.mem_or_eq_of_mem_set hc with h | rfl
  · exact all _ h
  · exact hx

private theorem answer {s c rest a} {tc : TCopy} (closed : Ranked tm work)
    (hs : s ∈ tm.states) (h : Safe tm maxc work s tc) (q : tc.queue = c :: rest)
    (ha : tm.tians s c = some a) : AnswerOk tm work s c a := by
  apply closed s hs c (h.queue c (by simp [q])) a
  simp [ha]

private theorem safe_run (closed : Ranked tm work)
    (initial : ∀ s ∈ tm.initial, s ∈ tm.states) {cmds}
    (inputs : ∀ c ∈ cmds, c ∈ tm.commands ∧ ∀ u ∈ tm.initial, work u c + 1 ≤ maxc)
    {hist cfg} (run : TIRun tm cmds hist cfg) :
    cfg.state ∈ tm.states ∧ ∀ c ∈ cfg.copies, Safe tm maxc work cfg.state c := by
  induction run with
  | init hs =>
    refine ⟨initial _ hs, ?_⟩
    simp only [List.forall_mem_map]
    intro cmd hc
    obtain ⟨dom, bound⟩ := inputs cmd hc
    exact ⟨initial _ hs, by simp, by simpa using dom, by simp, by simp, by simpa [cost] using bound _ hs⟩
  | now _ get _ q ha _ ih =>
    have h := ih.2 _ (List.mem_of_getElem? get)
    obtain ⟨st, drop, valid, budget⟩ := answer closed ih.1 h q ha
    exact ⟨st, safe_set (fun c hc => (ih.2 c hc).shift drop) (h.settle q valid drop budget)⟩
  | empty _ get _ q ha ih =>
    have h := ih.2 _ (List.mem_of_getElem? get)
    obtain ⟨_, valid, budget⟩ := answer closed ih.1 h q ha
    exact ⟨ih.1, safe_set ih.2 (h.settle q valid (fun _ _ => Nat.le_refl _) budget)⟩
  | start _ get _ q ha _ ih =>
    have h := ih.2 _ (List.mem_of_getElem? get)
    obtain ⟨plan, valid, budget⟩ := answer closed ih.1 h q ha
    have hb := h.bound
    have hq := h.queue
    rw [q, cost_cons] at hb
    rw [q] at hq
    refine ⟨ih.1, safe_set ih.2 ⟨ih.1, plan, (List.forall_mem_cons.mp hq).2, valid, by simp, ?_⟩⟩
    dsimp
    omega
  | refuse _ get _ _ _ _ ih =>
    have h := ih.2 _ (List.mem_of_getElem? get)
    refine ⟨ih.1, safe_set ih.2 ⟨h.snap, h.plan, by simp, by simp, by simp, ?_⟩⟩
    have := h.bound
    simp [cost]
    omega
  | write _ get _ he _ hs hp _ ih =>
    have h := ih.2 _ (List.mem_of_getElem? get)
    have e := h.plan _ (List.mem_of_getElem? he)
    obtain ⟨st, drop⟩ := e.2.2 _ (h.seen hs) _ ih.1 _ (by rw [hp]; exact List.mem_cons_self ..)
    exact ⟨st, safe_set (fun c hc => (ih.2 c hc).shift drop) (h.advance.shift drop)⟩

/-- The input budget is per copy. An effect can delay emissions until its
last write, so Safe counts both the queue and the active plan's emissions. -/
theorem ranked_target_ok (closed : Ranked tm work)
    (initial : ∀ s ∈ tm.initial, s ∈ tm.states) {cmds}
    (inputs : ∀ c ∈ cmds, c ∈ tm.commands ∧ ∀ u ∈ tm.initial, work u c + 1 ≤ maxc)
    (cfg) (reach : TIReach tm cmds cfg) : TOk tm maxc cfg := by
  obtain ⟨_, run⟩ := reach
  obtain ⟨st, all⟩ := safe_run closed initial inputs run
  refine ⟨st, ?_, fun c hc => ⟨(all c hc).queue, (all c hc).emits⟩, ?_⟩
  · intro c hc e he
    have ok := (all c hc).plan e he
    exact ⟨ok.1, fun ws hw => ok.2.1 ws (by simp [hw])⟩
  · rintro c hc ⟨idle, spent⟩
    have h := all c hc
    have hb := h.bound
    have ne := h.idle idle
    cases eq : c.queue with
    | nil => exact ne eq
    | cons => rw [eq, cost_cons] at hb; omega

theorem target_ok (closed : Closed tm reserve)
    (initial : ∀ s ∈ tm.initial, s ∈ tm.states) {cmds}
    (inputs : ∀ c ∈ cmds, c ∈ tm.commands ∧ reserve c + 1 ≤ maxc) :
    ∀ cfg, TIReach tm cmds cfg → TOk tm maxc cfg :=
  ranked_target_ok closed initial (fun c hc => ⟨(inputs c hc).1, fun _ _ => (inputs c hc).2⟩)

local instance : DecidableEq TRec := recordEq

instance (tm : TMachine) (work : TRec → TRec → Nat) (s t : TRec) :
    Decidable (Decreases tm work s t) := by unfold Decreases; infer_instance

instance (tm : TMachine) (work : TRec → TRec → Nat) (e : TIEff) :
    Decidable (EffectOk tm work e) := by unfold EffectOk; infer_instance

instance (tm : TMachine) (work : TRec → TRec → Nat) (s c : TRec) (a : TIAns) :
    Decidable (AnswerOk tm work s c a) := by
  cases a <;> unfold AnswerOk <;> infer_instance

instance (tm : TMachine) (work : TRec → TRec → Nat) : Decidable (Ranked tm work) := by
  unfold Ranked
  infer_instance

end Closure

theorem CompletionChecks.ofRanked {m : Machine} {cmds maxc allowRefusal} {work : TRec → TRec → Nat}
    (reg : m.Regular) (init : ∀ s ∈ m.initial, s ∈ m.states)
    (inputs : ∀ c ∈ cmds, c ∈ m.commands ∧ ∀ s ∈ m.initial, work (encFields s) (encFields c) + 1 ≤ maxc)
    (begins : m.checkBegins allowRefusal = true)
    (closed : Closure.Ranked m.translate work) : CompletionChecks m cmds maxc allowRefusal := by
  refine ⟨reg, init, fun c hc => (inputs c hc).1, begins, Closure.ranked_target_ok closed ?_ ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact List.mem_map_of_mem (init s hs)
  · intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    refine ⟨List.mem_map_of_mem (inputs c hc).1, ?_⟩
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (inputs c hc).2 s hs

/-- A finite alternative to supplying a proof over reachable configurations. -/
theorem CompletionChecks.ofClosed {m : Machine} {cmds maxc allowRefusal} {reserve : TRec → Nat}
    (reg : m.Regular) (init : ∀ s ∈ m.initial, s ∈ m.states)
    (inputs : ∀ c ∈ cmds, c ∈ m.commands ∧ reserve (encFields c) + 1 ≤ maxc)
    (begins : m.checkBegins allowRefusal = true)
    (closed : Closure.Closed m.translate reserve) : CompletionChecks m cmds maxc allowRefusal := by
  exact .ofRanked reg init (fun c hc => ⟨(inputs c hc).1, fun _ _ => (inputs c hc).2⟩) begins closed

end ChiselTla
