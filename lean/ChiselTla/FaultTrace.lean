import ChiselTla.Safety
import ChiselTla.RuntimeOutcomes

/-! A scheduler chooses a queue and a fault point at each command boundary.
Each command runs with the whole-state semantics of runMachine. Other queues
cannot write between two effects of the selected command. -/
namespace ChiselTla.FaultTrace

open scoped List
local instance : DecidableEq Rec := recEq
local instance : DecidableEq TRec := Closure.recordEq
local instance : DecidableEq (Outcome TRec) := by
  intro x y
  exact decidable_of_iff (x.state = y.state ∧ x.commands = y.commands ∧
    x.stopped = y.stopped ∧ x.died = y.died) (by cases x; cases y; simp)

/-- The source runner explores choice tapes, including the crash after
the last effect and before enqueuing the emitted commands. -/
def source (m : Machine) (s c : Rec) : List (Outcome Rec) :=
  (do
    let key ← m.planKey s c
    match m.effectsFor key with
    | none =>
      let (t, em) ← m.step s c
      pure [Outcome.mk t em false false]
    | some ds =>
      let e : Env := { state := s, command := c }
      let rs ← evalEffs e ds
      let .arr xs ← m.emit.ts e | none
      let em ← emittedOf xs
      pure (tsOutcomes true s rs em)).getD []

/-- Read the translated effect and failure expressions by index. Align the
TLA+ outcome cases with the runner's decisions: success, then crash before
effect i and failure of effect i in turn, then the final crash. -/
def target (tm : TMachine) (s c : TRec) : List (Outcome TRec) :=
  (do
    let key ← tm.planKey s c
    match tm.effectsFor key with
    | none =>
      let (t, em) ← tm.tstep s c
      pure [Outcome.mk t em false false]
    | some ds =>
      let e : TEnv := { state := s, command := c }
      let rs ← tevalEffs e ds
      let .seq xs ← tm.emit.eval e | none
      let em ← temittedOf xs
      let os := byIndex true s rs em
      if rs.isEmpty then pure os
      else
        -- byIndex lists the failures first, followed by all crash points.
        let n := rs.length
        let faults := (List.range n).flatMap fun i => [n + 1 + i, i + 1]
        (0 :: faults ++ [2 * n + 1]).mapM fun i => os[i]?).getD []

/-- Empty answers would make a comparison pass vacuously. -/
def Rows (m : Machine) (region : List Rec) : Prop :=
  ∀ s ∈ region, ∀ c ∈ m.commands,
    let os := source m s c
    os.isEmpty = false ∧ target m.translate (encFields s) (encFields c) = os.map (Outcome.map encFields) ∧
    ∀ o ∈ os, o.state ∈ region ∧ (∀ d ∈ o.commands, d ∈ m.commands) ∧
      (o.stopped = true → o.commands = [])

instance (m region) : Decidable (Rows m region) := by unfold Rows; infer_instance

structure Config (α : Type) where
  state : α
  queues : List (List α)
  history : List (Outcome α) -- newest first

/-- Zero-based queue and outcome indices, in runMachineOutcomes order. -/
abbrev Choice := Nat × Nat

structure Runner (α : Type) where
  answers : α → α → List (Outcome α)
  pending : List α → Outcome α → List α

-- follow clears pending on death, then emits only on success.
def native (m : Machine) : Runner Rec :=
  ⟨source m, fun rest o => (if o.died then [] else rest) ++ (if o.stopped then [] else o.commands)⟩

-- Next appends the outcome's commands unconditionally (TCReach.next).
def translated (tm : TMachine) : Runner TRec :=
  ⟨target tm, fun rest o => (if o.died then [] else rest) ++ o.commands⟩

def encode (x : Config Rec) : Config TRec :=
  ⟨encFields x.state, x.queues.map (List.map encFields), x.history.map (Outcome.map encFields)⟩

/-- Only death discards the pending siblings. Failed commands have no
emissions. Successful commands append their emissions after the siblings. -/
def advance {α} (runner : Runner α) (x : Config α) (i : Nat) (rest : List α) (o : Outcome α) : Config α :=
  ⟨o.state, x.queues.set i (runner.pending rest o), o :: x.history⟩

def step {α} (runner : Runner α) (x : Config α) (choice : Choice) : Option (Config α) := do
  let some (c :: rest) := x.queues[choice.1]? | none
  let o ← (runner.answers x.state c)[choice.2]?
  pure (advance runner x choice.1 rest o)

def replay {α} (runner : Runner α) (x : Config α) : List Choice → Option (Config α)
  | [] => some x
  | a :: rest => (step runner x a).bind fun y => replay runner y rest

variable {m : Machine} {region : List Rec}

def Good (m : Machine) (region : List Rec) (x : Config Rec) : Prop :=
  x.state ∈ region ∧ ∀ q ∈ x.queues, ∀ c ∈ q, c ∈ m.commands

private theorem advance_enc (m : Machine) (x : Config Rec) (i : Nat) (rest : List Rec) (o : Outcome Rec)
    (stop : o.stopped = true → o.commands = []) :
    advance (translated m.translate) (encode x) i (rest.map encFields) (o.map encFields) =
      encode (advance (native m) x i rest o) := by
  have eq : (if o.stopped then [] else o.commands) = o.commands := by split <;> simp_all
  cases h : o.died <;> simp [advance, native, translated, encode, Outcome.map, h, eq, List.map_set]

private theorem step_ok (rows : Rows m region) (x : Config Rec) (hx : Good m region x) (a : Choice) :
    step (translated m.translate) (encode x) a = (step (native m) x a).map encode ∧
    ∀ y, step (native m) x a = some y → Good m region y := by
  cases get : x.queues[a.1]? with
  | none => simp [step, encode, get]
  | some q =>
    have known := hx.2 q (List.mem_of_getElem? get)
    cases q with
    | nil => simp [step, encode, get]
    | cons c rest =>
      obtain ⟨_, agree, inside⟩ := rows _ hx.1 c (known _ List.mem_cons_self)
      simp only [step, native, translated, encode, List.getElem?_map, get, Option.map_some, List.map_cons, agree]
      cases pick : (source m x.state c)[a.2]? with
      | none => simp
      | some o =>
        obtain ⟨state, emitted, stop⟩ := inside o (List.mem_of_getElem? pick)
        refine ⟨congrArg some (advance_enc m x a.1 rest o stop), ?_⟩
        intro y hy
        obtain rfl := Option.some.inj hy
        refine ⟨state, ?_⟩
        intro q hq d hd
        rcases List.mem_or_eq_of_mem_set hq with old | rfl
        · exact hx.2 _ old _ hd
        · simp only [List.mem_append] at hd
          rcases hd with here | new
          · split at here
            · contradiction
            · exact known _ (List.mem_cons_of_mem _ here)
          · split at new
            · contradiction
            · exact emitted _ new

private theorem replay_ok (rows : Rows m region) (x : Config Rec) (hx : Good m region x)
    (choices : List Choice) :
    replay (translated m.translate) (encode x) choices = (replay (native m) x choices).map encode ∧
    ∀ y, replay (native m) x choices = some y → Good m region y := by
  induction choices generalizing x with
  | nil => exact ⟨rfl, fun _ h => Option.some.inj h ▸ hx⟩
  | cons a rest ih =>
    obtain ⟨agree, good⟩ := step_ok rows x hx a
    rw [replay, replay, agree]
    cases h : step (native m) x a with
    | none => simp
    | some y => exact ih y (good y h)

/-- Every region state is a legal restart point. The equalities also cover
invalid choices, which both runners reject. Keeping the result in the
region lets the next segment start there with any valid retry queues. -/
def Guarantee (m : Machine) (region : List Rec) : Prop :=
  (∀ s ∈ m.initial, s ∈ region) ∧
  ∀ s ∈ region, ∀ queues : List (List Rec), (∀ q ∈ queues, ∀ c ∈ q, c ∈ m.commands) →
    ∀ choices : List Choice,
      let start : Config Rec := ⟨s, queues, []⟩
      let result := replay (native m) start choices
      replay (translated m.translate) (encode start) choices = result.map encode ∧
      ∀ y, result = some y → Good m region y ∧ Safety.Holds m y.state

theorem sound {env} (valid : Safety.Valid m env region) (rows : Rows m region) : Guarantee m region := by
  refine ⟨fun s hs => (valid.2.2.2.1 s hs).2, ?_⟩
  intro s hs queues known choices
  obtain ⟨agree, good⟩ := replay_ok rows ⟨s, queues, []⟩ ⟨hs, known⟩ choices
  exact ⟨agree, fun y hy => ⟨good y hy, (valid.2.2.2.2.2.2 _ (good y hy).1).2.1⟩⟩

end ChiselTla.FaultTrace
