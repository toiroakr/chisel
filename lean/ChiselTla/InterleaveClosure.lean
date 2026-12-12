import ChiselTla.Completion

/-!
# Checking interleaving safety without exploring schedules

For each listed state and command, check the answer, including each effect
patched against every pair of observed and current states. Assign a reserve
to each command for the work it emits, including transitive emissions.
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

private def recordEq : DecidableEq TRec := fun x y => decidable_of_iff _ (fields_iff x y)

variable (tm : TMachine) (reserve : TRec → Nat) (maxc : Nat)

/-- Each pending command takes one slot itself, plus its reserve for emissions. -/
def cost (q : List TRec) := (q.map fun c => reserve c + 1).sum

def EffectOk (e : TIEff) : Prop :=
  e.state ∈ tm.states ∧
  (∀ ws ∈ e.writes.toList, ∀ k ∈ ws, k ∈ tm.keys) ∧
  ∀ seen ∈ tm.states, ∀ now ∈ tm.states,
    ∀ t ∈ (tpatched seen e.state e.writes now tm.keys).toList, t ∈ tm.states

def AnswerOk (c : TRec) : TIAns → Prop
  | .now t em => t ∈ tm.states ∧ (∀ x ∈ em, x ∈ tm.commands) ∧ cost reserve em ≤ reserve c
  | .plan es em => (∀ e ∈ es, EffectOk tm e) ∧ (∀ x ∈ em, x ∈ tm.commands) ∧ cost reserve em ≤ reserve c

/-- Check defined answers only. A missing answer or patch cannot generate
a target step. Completion separately requires checkBegins and Regular. -/
def Closed : Prop :=
  ∀ s ∈ tm.states, ∀ c ∈ tm.commands, ∀ a ∈ (tm.tians s c).toList, AnswerOk tm reserve c a

private structure Safe (c : TCopy) : Prop where
  snap : c.snap ∈ tm.states
  plan : ∀ e ∈ c.plan, EffectOk tm e
  queue : ∀ x ∈ c.queue, x ∈ tm.commands
  emits : ∀ x ∈ c.emits, x ∈ tm.commands
  idle : c.status = "idle" → c.queue ≠ []
  bound : c.started + cost reserve c.queue + cost reserve c.emits ≤ maxc

variable {tm reserve maxc}

private theorem cost_append (a b : List TRec) :
    cost reserve (a ++ b) = cost reserve a + cost reserve b := by simp [cost]

private theorem cost_cons (a : TRec) (b : List TRec) :
    cost reserve (a :: b) = reserve a + 1 + cost reserve b := by simp [cost]

private theorem Safe.advance {c : TCopy} (h : Safe tm reserve maxc c) :
    Safe tm reserve maxc c.advance := by
  unfold TCopy.advance
  split
  · refine ⟨h.snap, h.plan, ?_, by simp, ?_, ?_⟩
    · exact List.forall_mem_append.mpr ⟨h.queue, h.emits⟩
    · simp [TCopy.settle]
    · simpa [TCopy.settle, cost, Nat.add_assoc] using h.bound
  · exact ⟨h.snap, h.plan, h.queue, h.emits, h.idle, h.bound⟩

private theorem Safe.settle {c : TCopy} (h : Safe tm reserve maxc c)
    {cmd rest em} (q : c.queue = cmd :: rest) (valid : ∀ x ∈ em, x ∈ tm.commands)
    (budget : cost reserve em ≤ reserve cmd) :
    Safe tm reserve maxc (c.settle (rest ++ em) (c.started + 1)) := by
  have hq := h.queue
  have hb := h.bound
  rw [q] at hq hb
  rw [cost_cons] at hb
  refine ⟨h.snap, h.plan, ?_, h.emits, ?_, ?_⟩
  · exact List.forall_mem_append.mpr ⟨(List.forall_mem_cons.mp hq).2, valid⟩
  · simp [TCopy.settle]
  · simp only [TCopy.settle, cost_append]
    omega

private theorem Safe.seen {c : TCopy} (h : Safe tm reserve maxc c) {s}
    (hs : c.seen = some s) : s ∈ tm.states := by
  unfold TCopy.seen at hs
  split at hs
  · exact Option.some.inj hs ▸ h.snap
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact (h.plan e (List.mem_of_getElem? he)).1

private theorem safe_set {cs : List TCopy} {p x}
    (all : ∀ c ∈ cs, Safe tm reserve maxc c) (hx : Safe tm reserve maxc x) :
    ∀ c ∈ cs.set p x, Safe tm reserve maxc c := by
  intro c hc
  rcases List.mem_or_eq_of_mem_set hc with h | rfl
  · exact all _ h
  · exact hx

private theorem answer {s c rest a} {tc : TCopy} (closed : Closed tm reserve)
    (hs : s ∈ tm.states) (h : Safe tm reserve maxc tc) (q : tc.queue = c :: rest)
    (ha : tm.tians s c = some a) : AnswerOk tm reserve c a := by
  apply closed s hs c (h.queue c (by simp [q])) a
  simp [ha]

private theorem safe_run (closed : Closed tm reserve)
    (initial : ∀ s ∈ tm.initial, s ∈ tm.states) {cmds}
    (inputs : ∀ c ∈ cmds, c ∈ tm.commands ∧ reserve c + 1 ≤ maxc)
    {hist cfg} (run : TIRun tm cmds hist cfg) :
    cfg.state ∈ tm.states ∧ ∀ c ∈ cfg.copies, Safe tm reserve maxc c := by
  induction run with
  | init hs =>
    refine ⟨initial _ hs, ?_⟩
    simp only [List.forall_mem_map]
    intro cmd hc
    obtain ⟨dom, bound⟩ := inputs cmd hc
    exact ⟨initial _ hs, by simp, by simpa using dom, by simp, by simp, by simpa [cost] using bound⟩
  | now _ get _ q ha _ ih =>
    have h := ih.2 _ (List.mem_of_getElem? get)
    obtain ⟨st, valid, budget⟩ := answer closed ih.1 h q ha
    exact ⟨st, safe_set ih.2 (h.settle q valid budget)⟩
  | empty _ get _ q ha ih =>
    have h := ih.2 _ (List.mem_of_getElem? get)
    obtain ⟨_, valid, budget⟩ := answer closed ih.1 h q ha
    exact ⟨ih.1, safe_set ih.2 (h.settle q valid budget)⟩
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
    exact ⟨e.2.2 _ (h.seen hs) _ ih.1 _ (by simp [hp]), safe_set ih.2 h.advance⟩

/-- The input budget is per copy. An effect can delay emissions until its
last write, so Safe counts both the queue and the active plan's emissions. -/
theorem target_ok (closed : Closed tm reserve)
    (initial : ∀ s ∈ tm.initial, s ∈ tm.states) {cmds}
    (inputs : ∀ c ∈ cmds, c ∈ tm.commands ∧ reserve c + 1 ≤ maxc)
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

local instance : DecidableEq TRec := recordEq

instance (tm : TMachine) (e : TIEff) : Decidable (EffectOk tm e) := by
  unfold EffectOk
  infer_instance

instance (tm : TMachine) (reserve : TRec → Nat) (c : TRec) (a : TIAns) :
    Decidable (AnswerOk tm reserve c a) := by
  cases a <;> unfold AnswerOk <;> infer_instance

instance (tm : TMachine) (reserve : TRec → Nat) : Decidable (Closed tm reserve) := by
  unfold Closed
  infer_instance

end Closure

/-- A finite alternative to supplying a proof over reachable configurations. -/
theorem CompletionChecks.ofClosed {m : Machine} {cmds maxc allowRefusal} {reserve : TRec → Nat}
    (reg : m.Regular) (init : ∀ s ∈ m.initial, s ∈ m.states)
    (inputs : ∀ c ∈ cmds, c ∈ m.commands ∧ reserve (encFields c) + 1 ≤ maxc)
    (begins : m.checkBegins allowRefusal = true)
    (closed : Closure.Closed m.translate reserve) : CompletionChecks m cmds maxc allowRefusal := by
  refine ⟨reg, init, fun c hc => (inputs c hc).1, begins, Closure.target_ok closed ?_ ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact List.mem_map_of_mem (init s hs)
  · intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact ⟨List.mem_map_of_mem (inputs c hc).1, (inputs c hc).2⟩

end ChiselTla
