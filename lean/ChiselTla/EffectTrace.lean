import ChiselTla.Safety

/-! One choice per Begin or effect. Keep the original read across switches.
A failure with a declared recovery state commits that whole state. Without
one, the current shared state survives. A crash loses only local work. -/
namespace ChiselTla.EffectTrace
open scoped List
local instance : DecidableEq Rec := recEq
local instance : DecidableEq TRec := Closure.recordEq

inductive Action where
  | direct | read | write | refused | failed | crashed | writeCrash | external
  deriving DecidableEq

structure Move (α : Type) where
  action : Action
  state : α
  wrote : Bool
  more : Bool
  emits : List α
  deriving DecidableEq

def Move.enc (a : Move Rec) : Move TRec :=
  ⟨a.action, encFields a.state, a.wrote, a.more, a.emits.map encFields⟩

-- Slot zero starts the command. Slot i+1 executes effect i. A stale
-- snapshot is only used by a copy that has already started its plan.
abbrev Table (α : Type) := List (List (Move α))
abbrev Runner (α : Type) := α → α → α → Bool → Option (Table α)

private def beginMoves {α} (s : α) (stale more : Bool) (em : List α) : List (Move α) :=
  if stale then [] else [⟨.read, s, false, more, if more then [] else em⟩]

private def choices {α} (now : α) (stale guard last : Bool) (failure : Option α)
    (em : List α) (patch : Unit → Option (α × Bool)) : Option (List (Move α)) := do
  let crash : Move α := ⟨.crashed, now, false, false, []⟩
  if stale && guard then return [⟨.refused, now, false, false, []⟩, crash]
  let (next, wrote) ← patch ()
  let failed : Move α := ⟨.failed, failure.getD now, failure.isSome, false, []⟩
  let success : Move α := ⟨.write, next, wrote, !last, if last then em else []⟩
  return [success, crash, failed] ++ (if last then [⟨.writeCrash, next, wrote, false, []⟩] else [])

-- Walk the two lists in lockstep. The first effect sees the original
-- read, subsequent effects see the preceding planned state. A missing
-- or extra recovery entry invalidates the whole table.
private def slotsFor {α ε} (after : ε → α)
    (slot : α → ε → Bool → Option α → Option (List (Move α))) :
    α → List ε → List (α × Option α) → Option (Table α)
  | _, [], [] => some []
  | seen, e :: es, r :: rs => do
    let here ← slot seen e es.isEmpty r.2
    return here :: (← slotsFor after slot (after e) es rs)
  | _, _, _ => none

def source (m : Machine) : Runner Rec := fun origin c now stale => do
  match ← m.ians origin c with
  | .now t em =>
    return [if stale then [] else [⟨.direct, t, !(Val.deepEq (.obj t) (.obj now)), false, em⟩]]
  | .plan es em =>
    let key ← m.planKey origin c
    let ds ← m.effectsFor key
    let rs ← evalEffs { state := origin, command := c } ds
    let slots ← slotsFor IEff.state (fun seen e last failure =>
      choices now stale e.ifUnchanged last failure em fun _ =>
        some (patched m.keys now seen e.state e.writes, wrote m.keys seen e.state e.writes)) origin es rs
    return beginMoves origin stale (!es.isEmpty) em :: slots

def target (tm : TMachine) : Runner TRec := fun origin c now stale => do
  match ← tm.tians origin c with
  | .now t em =>
    if stale then return [[]]
    let same ← TVal.same (TVal.ofRec t) (TVal.ofRec now)
    return [[⟨.direct, t, !same, false, em⟩]]
  | .plan es em =>
    let key ← tm.planKey origin c
    let ds ← tm.effectsFor key
    let rs ← tevalEffs { state := origin, command := c } ds
    let slots ← slotsFor TIEff.state (fun seen e last failure =>
      choices now stale e.ifUnchanged last failure em fun _ => do
        let t ← tpatched seen e.state e.writes now tm.keys
        let w ← twrote seen e.state e.writes tm.keys
        return (t, w)) origin es rs
    return beginMoves origin stale (!es.isEmpty) em :: slots

def ValidMove (m : Machine) (region : List Rec) (now : Rec) (a : Move Rec) : Prop :=
  a.state ∈ region ∧ (a.wrote = false → a.state = now) ∧ ∀ d ∈ a.emits, d ∈ m.commands

def Row (m : Machine) (region : List Rec) (s c now : Rec) (stale : Bool) : Prop :=
  let rows := source m s c now stale
  rows.isSome = true ∧
  target m.translate (encFields s) (encFields c) (encFields now) stale =
    rows.map (List.map (List.map Move.enc)) ∧
  ∀ table ∈ rows.toList, ∀ slot ∈ table, ∀ a ∈ slot, ValidMove m region now a

def Rows (m : Machine) (region : List Rec) : Prop :=
  ∀ s ∈ region, ∀ c ∈ m.commands,
    Row m region s c s false ∧ ∀ now ∈ region, Row m region s c now true

instance (m region now a) : Decidable (ValidMove m region now a) := by
  unfold ValidMove
  infer_instance

instance (m region s c now stale) : Decidable (Row m region s c now stale) := by
  unfold Row
  infer_instance

instance (m region) : Decidable (Rows m region) := by
  unfold Rows
  infer_instance

structure Copy (α : Type) where
  queue : List α -- keep the active command at the head until it ends
  origin : α
  version : Nat
  pc : Nat

structure Config (α : Type) where
  state : α
  version : Nat
  copies : List (Copy α)
  history : List (Move α)

def Copy.enc (x : Copy Rec) : Copy TRec :=
  ⟨x.queue.map encFields, encFields x.origin, x.version, x.pc⟩

def Config.enc (x : Config Rec) : Config TRec :=
  ⟨encFields x.state, x.version, x.copies.map Copy.enc, x.history.map Move.enc⟩

abbrev Choice := Nat × Nat

def advance {α} (x : Config α) (p : Nat) (q : List α) (rest : List α)
    (origin : α) (v pc : Nat) (a : Move α) : Config α :=
  let next : Copy α :=
    if a.more then ⟨q, origin, v, pc + 1⟩
    else
      let drop := a.action == .crashed || a.action == .writeCrash || a.action == .refused
      ⟨if drop then [] else rest ++ a.emits, a.state, 0, 0⟩
  ⟨a.state, x.version + (if a.wrote then 1 else 0), x.copies.set p next, a :: x.history⟩

def step {α} (r : Runner α) (x : Config α) (choice : Choice) : Option (Config α) := do
  let cp ← x.copies[choice.1]?
  let c :: rest := cp.queue | none
  let s := if cp.pc == 0 then x.state else cp.origin
  let v := if cp.pc == 0 then x.version else cp.version
  let table ← r s c x.state (v != x.version)
  let slot ← table[cp.pc]?
  let a ← slot[choice.2]?
  return advance x choice.1 cp.queue rest s v cp.pc a

def replay {α} (r : Runner α) (x : Config α) : List Choice → Option (Config α)
  | [] => some x
  | a :: rest => (step r x a).bind fun y => replay r y rest

def Ready (m : Machine) (region : List Rec) (s : Rec) (v : Nat) (cp : Copy Rec) : Prop :=
  (∀ c ∈ cp.queue, c ∈ m.commands) ∧ cp.origin ∈ region ∧ cp.version ≤ v ∧
    (cp.version = v → cp.origin = s)

def Good (m : Machine) (region : List Rec) (x : Config Rec) : Prop :=
  x.state ∈ region ∧ ∀ cp ∈ x.copies, Ready m region x.state x.version cp

variable {m : Machine} {region : List Rec}

private theorem advance_enc (x : Config Rec) (p : Nat) (q rest : List Rec) (s : Rec) (v pc : Nat)
    (a : Move Rec) :
    advance x.enc p (q.map encFields) (rest.map encFields) (encFields s) v pc a.enc =
      (advance x p q rest s v pc a).enc := by
  cases h : a.more <;> simp [advance, Config.enc, Move.enc, Copy.enc, List.map_set, h]
  split <;> simp

private theorem advance_good (x : Config Rec) (hx : Good m region x)
    (p : Nat) (c : Rec) (rest : List Rec) (s : Rec) (v pc : Nat) (a : Move Rec)
    (known : ∀ d ∈ c :: rest, d ∈ m.commands)
    (hs : s ∈ region) (le : v ≤ x.version) (eq : v = x.version → s = x.state)
    (ok : ValidMove m region x.state a) :
    Good m region (advance x p (c :: rest) rest s v pc a) := by
  obtain ⟨inside, same, emits⟩ := ok
  have shift {u : Nat} {t : Rec} (lt : u ≤ x.version) (fresh : u = x.version → t = x.state)
      (h : u = x.version + (if a.wrote then 1 else 0)) : t = a.state := by
    cases hw : a.wrote <;> simp [hw] at h
    · exact (fresh h).trans (same hw).symm
    · omega
  refine ⟨inside, ?_⟩
  intro y hy
  rcases List.mem_or_eq_of_mem_set hy with old | rfl
  · obtain ⟨q, orig, lt, fresh⟩ := hx.2 _ old
    exact ⟨q, orig, Nat.le_trans lt (Nat.le_add_right _ _), shift lt fresh⟩
  · cases a.more <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ready]
    · refine ⟨?_, inside, Nat.zero_le _, fun _ => rfl⟩
      intro d hd
      split at hd
      · contradiction
      · rcases List.mem_append.mp hd with prev | new
        · exact known d (List.mem_cons_of_mem _ prev)
        · exact emits d new
    · exact ⟨known, hs, Nat.le_trans le (Nat.le_add_right _ _), shift le eq⟩

private theorem bindSome {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

private theorem step_ok (rows : Rows m region) (x : Config Rec) (hx : Good m region x) (a : Choice) :
    step (target m.translate) x.enc a = (step (source m) x a).map Config.enc ∧
    ∀ y, step (source m) x a = some y → Good m region y := by
  cases get : x.copies[a.1]? with
  | none => simp [step, Config.enc, get]
  | some cp =>
    obtain ⟨known, orig, le, fresh⟩ := hx.2 cp (List.mem_of_getElem? get)
    cases hq : cp.queue with
    | nil => simp [step, Config.enc, get, Copy.enc, hq]
    | cons c rest =>
      rw [hq] at known
      let s := if cp.pc == 0 then x.state else cp.origin
      let v := if cp.pc == 0 then x.version else cp.version
      have hs : s ∈ region := by unfold s; split; exact hx.1; exact orig
      have hv : v ≤ x.version := by unfold v; split; exact Nat.le_refl _; exact le
      have eq : v = x.version → s = x.state := by unfold s v; split; exact fun _ => rfl; exact fresh
      have checks := rows s hs c (known _ List.mem_cons_self)
      have row : Row m region s c x.state (v != x.version) := by
        by_cases h : v = x.version
        · simp only [h, bne_self_eq_false]
          exact (eq h) ▸ checks.1
        · rw [show (v != x.version) = true from bne_iff_ne.mpr h]
          exact checks.2 _ hx.1
      obtain ⟨_, agree, inside⟩ := row
      simp only [step, Config.enc, Copy.enc, List.getElem?_map, get, Option.map_some, hq, List.map_cons,
        bindSome, ← apply_ite encFields]
      dsimp [s, v] at agree
      rw [agree]
      cases ht : source m s c x.state (v != x.version) with
      | none => simp
      | some table =>
        cases hp : table[cp.pc]? with
        | none => simp [hp]
        | some slot =>
          cases hm : slot[a.2]? with
          | none => simp [hp, hm]
          | some move =>
            have ok := inside table (by simp [ht]) slot (List.mem_of_getElem? hp) move (List.mem_of_getElem? hm)
            simp only [Option.map_some, bindSome, List.getElem?_map, hp, hm]
            exact ⟨congrArg some (advance_enc x a.1 (c :: rest) rest s v cp.pc move),
              fun y hy => Option.some.inj hy ▸ advance_good x hx a.1 c rest s v cp.pc move known hs hv eq ok⟩

private theorem replay_ok (rows : Rows m region) (x : Config Rec) (hx : Good m region x)
    (choices : List Choice) :
    replay (target m.translate) x.enc choices = (replay (source m) x choices).map Config.enc ∧
    ∀ y, replay (source m) x choices = some y → Good m region y := by
  induction choices generalizing x with
  | nil => exact ⟨rfl, fun _ h => Option.some.inj h ▸ hx⟩
  | cons a rest ih =>
    obtain ⟨agree, good⟩ := step_ok rows x hx a
    rw [replay, replay, agree]
    cases h : step (source m) x a with
    | none => simp
    | some y => exact ih y (good y h)

def initial (s : Rec) (queues : List (List Rec)) : Config Rec :=
  ⟨s, 0, queues.map (fun q => ⟨q, s, 0, 0⟩), []⟩

/-- Equal results include matching rejection of invalid decisions, the version,
every copy's retained snapshot and remaining commands, and all prior moves. -/
def Guarantee (m : Machine) (region : List Rec) : Prop :=
  (∀ s ∈ m.initial, s ∈ region) ∧
  ∀ s ∈ region, ∀ qs : List (List Rec), (∀ q ∈ qs, ∀ c ∈ q, c ∈ m.commands) →
    ∀ choices : List Choice,
      let start := initial s qs
      let result := replay (source m) start choices
      replay (target m.translate) start.enc choices = result.map Config.enc ∧
      ∀ y, result = some y → Good m region y ∧ Safety.Holds m y.state

private theorem initial_good {s : Rec} {qs : List (List Rec)} (hs : s ∈ region)
    (known : ∀ q ∈ qs, ∀ c ∈ q, c ∈ m.commands) : Good m region (initial s qs) := by
  refine ⟨hs, ?_⟩
  intro cp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨known q hq, hs, Nat.le_refl _, fun _ => rfl⟩

theorem sound {env} (valid : Safety.Valid m env region) (rows : Rows m region) : Guarantee m region := by
  refine ⟨fun s hs => (valid.2.2.2.1 s hs).2, ?_⟩
  intro s hs qs known choices
  have start := initial_good hs known
  obtain ⟨agree, good⟩ := replay_ok rows _ start choices
  exact ⟨agree, fun y hy => ⟨good y hy, (valid.2.2.2.2.2.2 _ (good y hy).1).2.1⟩⟩

def allowed {α} (r : Runner α) (x : Config α) (choices : List Choice) : Prop :=
  (replay r x choices).isSome = true

/-- For a fixed start, both models admit the same finite prefixes, hence
the same maximal traces and weakly fair timelines, including idle ticks.
Fairness schedules copies. It does not demand successful writes. -/
theorem schedules (h : Guarantee m region) {s : Rec} {qs : List (List Rec)} (hs : s ∈ region)
    (known : ∀ q ∈ qs, ∀ c ∈ q, c ∈ m.commands) :
    let src := allowed (source m) (initial s qs)
    let tgt := allowed (target m.translate) (initial s qs).enc
    src = tgt ∧ (∀ xs, MaximalSchedule src xs ↔ MaximalSchedule tgt xs) ∧
      (∀ ticks, FairSchedule src ticks ↔ FairSchedule tgt ticks) := by
  have eq : allowed (source m) (initial s qs) = allowed (target m.translate) (initial s qs).enc := by
    funext choices
    simp only [allowed, (h.2 s hs qs known choices).1, Option.isSome_map]
  exact ⟨eq, fun _ => by rw [eq], fun _ => by rw [eq]⟩

/-! Interference by a supplied environment. Each event selects a copy's
decision or the index of a permitted atomic write. External writes have
no queue and always advance the version, even if the value is unchanged. -/

inductive Event where
  | localStep (choice : Choice)
  | external (index : Nat)

abbrev Edges (α : Type) := List (α × α)

def encEdges (env : Safety.Environment) : Edges TRec :=
  env.map fun (s, t) => (encFields s, encFields t)

def matchesSource (s t : Rec) : Option Bool := some (decide (s = t))

def matchesTarget (s t : TRec) : Option Bool :=
  TVal.same (TVal.ofRec s) (TVal.ofRec t)

def Compatible (env : Safety.Environment) (region : List Rec) : Prop :=
  ∀ s ∈ region, ∀ e ∈ env,
    matchesTarget (encFields s) (encFields e.1) = matchesSource s e.1

instance (env region) : Decidable (Compatible env region) := by
  unfold Compatible
  infer_instance

def interfere {α} (x : Config α) (t : α) : Config α :=
  ⟨t, x.version + 1, x.copies, ⟨.external, t, true, false, []⟩ :: x.history⟩

def eventStep {α} (r : Runner α) (same : α → α → Option Bool) (env : Edges α)
    (x : Config α) : Event → Option (Config α)
  | .localStep a => step r x a
  | .external i => do
    let e ← env[i]?
    if ← same x.state e.1 then some (interfere x e.2) else none

def mixedSource (m : Machine) (env : Safety.Environment) :=
  eventStep (source m) matchesSource env

def mixedTarget (tm : TMachine) (env : Edges TRec) :=
  eventStep (target tm) matchesTarget env

variable {env : Safety.Environment}

private theorem event_ok (valid : Safety.Valid m env region) (rows : Rows m region)
    (compat : Compatible env region) (x : Config Rec) (hx : Good m region x) (a : Event) :
    mixedTarget m.translate (encEdges env) x.enc a =
      (mixedSource m env x a).map Config.enc ∧
    ∀ y, mixedSource m env x a = some y → Good m region y := by
  cases a with
  | localStep a => exact step_ok rows x hx a
  | external i =>
    cases get : env[i]? with
    | none => simp [mixedTarget, mixedSource, eventStep, encEdges, get]
    | some e =>
      have member := List.mem_of_getElem? get
      have eq := compat _ hx.1 _ member
      simp only [mixedTarget, mixedSource, eventStep, encEdges, Config.enc, List.getElem?_map,
        get, Option.map_some, bindSome, eq, matchesSource]
      by_cases h : x.state = e.1
      · have inside := valid.2.2.2.2.2.1 e member (h ▸ hx.1)
        simp [h, interfere, Config.enc, Move.enc]
        refine ⟨inside, ?_⟩
        intro cp hp
        obtain ⟨known, origin, le, _⟩ := hx.2 cp hp
        exact ⟨known, origin, Nat.le_succ_of_le le,
          fun he => (Nat.ne_of_lt (Nat.lt_succ_of_le le) he).elim⟩
      · simp [h]

/-- Includes rejection of out-of-range edge indices and writes whose
precondition is false. There is no obligation to schedule an external write. -/
def MixedGuarantee (m : Machine) (env : Safety.Environment) (region : List Rec) : Prop :=
  (∀ s ∈ m.initial, s ∈ region) ∧
  ∀ s ∈ region, ∀ qs : List (List Rec), (∀ q ∈ qs, ∀ c ∈ q, c ∈ m.commands) →
    ∀ events : List Event,
      let start := initial s qs
      let result := events.foldlM (mixedSource m env) start
      events.foldlM (mixedTarget m.translate (encEdges env)) start.enc = result.map Config.enc ∧
      ∀ y, result = some y → Good m region y ∧ Safety.Holds m y.state

theorem mixed_sound (valid : Safety.Valid m env region) (rows : Rows m region)
    (compat : Compatible env region) : MixedGuarantee m env region := by
  refine ⟨fun s hs => (valid.2.2.2.1 s hs).2, ?_⟩
  intro s hs qs known events
  have good := initial_good hs known
  generalize initial s qs = x at good ⊢
  induction events generalizing x with
  | nil =>
    exact ⟨rfl, fun y hy => Option.some.inj hy ▸ ⟨good, (valid.2.2.2.2.2.2 _ good.1).2.1⟩⟩
  | cons a rest ih =>
    obtain ⟨agree, ready⟩ := event_ok valid rows compat x good a
    simp only [List.foldlM_cons, agree]
    cases h : mixedSource m env x a with
    | none => simp
    | some y => exact ih y (ready y h)

def admits {α} (drive : Config α → Event → Option (Config α)) (x : Config α)
    (events : List Event) : Prop :=
  (events.foldlM drive x).isSome = true

/-- An idle tick has no event. Only local steps can discharge the fairness
obligation of a continuously enabled copy. External inputs are optional. -/
def FairMixed (legal : List Event → Prop) (ticks : Nat → Option Event) : Prop :=
  let eventsAt := fun n => (List.range n).filterMap ticks
  (∀ n, legal (eventsAt n)) ∧
  ∀ p n, (∀ k ≥ n, ∃ a, legal (eventsAt k ++ [.localStep (p, a)])) →
    ∃ k ≥ n, ∃ a, ticks k = some (.localStep (p, a))

theorem mixed_schedules (h : MixedGuarantee m env region) {s : Rec} {qs : List (List Rec)}
    (hs : s ∈ region) (known : ∀ q ∈ qs, ∀ c ∈ q, c ∈ m.commands) :
    let src := admits (mixedSource m env) (initial s qs)
    let tgt := admits (mixedTarget m.translate (encEdges env)) (initial s qs).enc
    src = tgt ∧ (∀ ticks, FairMixed src ticks ↔ FairMixed tgt ticks) := by
  have eq : admits (mixedSource m env) (initial s qs) =
      admits (mixedTarget m.translate (encEdges env)) (initial s qs).enc := by
    funext events
    simp only [admits, (h.2 s hs qs known events).1, Option.isSome_map]
  exact ⟨eq, fun _ => by rw [eq]⟩

end ChiselTla.EffectTrace
