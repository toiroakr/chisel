import ChiselTla.Json
import ChiselTla.CheckedReplay
import ChiselTla.InterleaveClosure
import ChiselTla.Safety
import ChiselTla.FaultTrace
import ChiselTla.EffectTrace
import ChiselTla.RuntimeOutcomes
import ChiselTla.RuntimeRun
import ChiselTla.Round

/-!
# Does the model compute what chisel computes?

The proofs of this development are about the semantics written in `ChiselTla/Core.lean`. This program checks that those semantics
are the ones `src/rule.ts` has: it reads vectors made by `conformance/generate.ts`, each a rule, a state, a command and the answer
the real `holds` gave, and evaluates the rule with `Rule.ts`. Vectors of kind `outcomes` are another sort: the outcomes the real `runMachineOutcomes` listed
for one command, compared in order with `tsOutcomes` of `ChiselTla/RuntimeOutcomes.lean`.

    lake exe conformance vectors.json [--standalone]
-/
open Lean (Json)
open ChiselTla

partial def valEq : Val → Val → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .tag a, .tag b => a == b
  | .null, .null => true
  | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun (x, y) => valEq x y
  | .obj fs, .obj gs => fs.length == gs.length && fs.all fun (k, v) => match lookup gs k with | some w => valEq v w | none => false
  | _, _ => false

/-- What the model says of a vector, and what chisel and (where the translator wrote the rule) Manyan say. -/
structure Verdict where
  model : Bool
  chisel : Bool
  /-- The model of TLA+ on the translated rule, and Manyan on the text the translator wrote (`none` where Manyan cannot evaluate). -/
  tla : Option (Option Bool × Option Bool)

/-- A vector of an expression: chisel's `interpret` gave a value or threw (`failed`), and the model gives `some` value or `none`. -/
def checkExprVector (j : Json) : Except String Verdict := do
  let e ← Json.expr (← Json.field j "expr")
  let st ← Json.fields (← Json.val (← Json.field j "state"))
  let cmd ← Json.fields (← Json.val (← Json.field j "command"))
  let failed ← Json.bool (← Json.field j "failed")
  let env : Env := { state := st, command := cmd }
  let result := e.ts env
  let expected ← if failed then pure none else some <$> Json.val (← Json.field j "expected")
  let model := match result, expected with
    | some a, some b => valEq a b
    | none, none => true
    | _, _ => false
  let tla ← match j.getObjVal? "tla" with
    | .error _ => pure none
    | .ok b => do
      let observed := match e.translate.eval env.enc, expected with
        | some v, some x => v.same x.enc
        | _, _ => none
      let said ← match b with
        | .null => pure none
        | _ => some <$> Json.bool b
      pure (some (observed, said))
  pure { model := model, chisel := true, tla := tla }

/-- Two outcomes are the same when each of their parts is. -/
def outcomeEq (a b : Outcome Int) : Bool := a.state == b.state && a.commands == b.commands && a.stopped == b.stopped && a.died == b.died

/-- A vector of `runMachineOutcomes`: the outcomes the real function listed, in its order, are the ones `tsOutcomes` lists (`model` says so). -/
def checkOutcomesVector (j : Json) : Except String Verdict := do
  let crashes ← Json.bool (← Json.field j "crashes")
  let s ← Json.int (← Json.field j "state")
  let ds ← (← Json.arr (← Json.field j "effects")).toList.mapM fun e => do
    let after ← Json.int (← Json.field e "after")
    let failure ← match e.getObjVal? "failure" with
      | .ok f => some <$> Json.int f
      | .error _ => pure none
    pure (after, failure)
  let em ← (← Json.arr (← Json.field j "emitted")).toList.mapM Json.int
  let expected ← (← Json.arr (← Json.field j "expected")).toList.mapM fun o => do
    pure (Outcome.mk (← Json.int (← Json.field o "state")) (← (← Json.arr (← Json.field o "commands")).toList.mapM Json.int)
      (← Json.bool (← Json.field o "stopped")) (← Json.bool (← Json.field o "died")))
  let model := tsOutcomes crashes s ds em
  -- the commands a step emits are run by the real function as steps of their own, so a stopped outcome lists none of them
  pure { model := model.length == expected.length && (model.zip expected).all fun (a, b) => outcomeEq a b, chisel := true, tla := none }

/-- One outcome of the real `runMachineOutcomes` of a vector of kind `run`: `{ error: "failure" | "state" | "limit" }` or `{ state, steps: [{ command, after, stopped, died }] }`. -/
def readEnd (o : Json) : Except String TsEnd := do
  match o.getObjVal? "error" with
  | .ok (.str "failure") => pure .failure
  | .ok (.str "limit") => pure .limit
  | .ok (.str "state") => pure .state
  | .ok _ => throw "an error of a vector is neither \"failure\", \"state\" nor \"limit\""
  | .error _ =>
    let steps ← (← Json.arr (← Json.field o "steps")).toList.mapM fun st => do
      pure (TsStep.mk (← Json.int (← Json.field st "command")) (← Json.int (← Json.field st "after"))
        (← Json.bool (← Json.field st "stopped")) (← Json.bool (← Json.field st "died")))
    pure (.ok (← Json.int (← Json.field o "state")) steps)

/-- A vector of `run`: the machine as a table (what each command declares), the options of `runMachineOutcomes`, and what the real function listed, in order. -/
def checkRunVector (j : Json) : Except String Verdict := do
  let crashes ← Json.bool (← Json.field j "crashes")
  let maxCommands ← (← Json.field j "maxCommands").getNat?
  let maxOutcomes ← (← Json.field j "maxOutcomes").getNat?
  if maxCommands == 0 || maxOutcomes == 0 then throw "a vector of kind run has a limit that is not positive, which runMachineOutcomes refuses (positiveLimit)"
  let s ← Json.int (← Json.field j "state")
  let c ← Json.int (← Json.field j "command")
  let decls ← (← Json.arr (← Json.field j "decls")).toList.mapM fun d => do
    let effects ← match d.getObjVal? "effects" with
      | .ok es => some <$> (← Json.arr es).toList.mapM fun e => do
        let after ← Json.int (← Json.field e "after")
        let failure ← match e.getObjVal? "failure" with
          | .ok f => some <$> Json.int f
          | .error _ => pure none
        pure (after, failure)
      | .error _ => pure none
    let direct ← match effects, d.getObjVal? "state" with
      | none, .ok n => Json.int n
      | none, .error e => throw s!"a declaration without effects has no state: {e}"
      | some _, _ => pure 0
    pure (TsDecl.mk effects direct (← (← Json.arr (← Json.field d "emitted")).toList.mapM Json.int))
  let expected ← (← Json.arr (← Json.field j "expected")).toList.mapM readEnd
  let model := tsRunOutcomes ⟨decls, 0, 999⟩ crashes maxCommands maxOutcomes s c
  pure { model := model == expected, chisel := true, tla := none }

def roundingOf (s : String) : Except String Rounding := match s with
  | "half-up" => pure .halfUp
  | "half-down" => pure .halfDown
  | "half-even" => pure .halfEven
  | "up" => pure .up
  | "down" => pure .down
  | "ceiling" => pure .ceiling
  | "floor" => pure .floor
  | o => throw s!"unknown rounding {o}"

/-- A vector of `roundedAt`: the units of `scale` places that `n / d` rounds to (or the refusal of a zero `d`), against the model of the source and
the formula the translator writes for TLC (`ChiselTla/Round.lean`). -/
def checkRoundVector (j : Json) : Except String Verdict := do
  let mode ← roundingOf (← Json.str (← Json.field j "mode"))
  let n ← Json.int (← Json.field j "n")
  let d ← Json.int (← Json.field j "d")
  let scale ← Json.int (← Json.field j "scale")
  let expected : Option Int ← if (← Json.bool (← Json.field j "failed")) then pure none else some <$> Json.int (← Json.field j "expected")
  if scale < 0 then throw s!"a round vector has a negative scale: {scale}"
  let scaled := n * 10 ^ scale.toNat
  pure { model := roundOfFraction mode scaled d == expected && roundTla mode scaled d == expected, chisel := true, tla := none }

namespace Interleaving

private def state (n : Int) (b : Bool) : Rec := [("n", .int n), ("flag", .bool b)]
private def cmd (name : String) : Rec := [("type", .tag name)]
private def isCmd (name : String) : Rule := .cmp .eq (.pos ⟨.command, ["type"]⟩) (.lit (.tag name))
private def emit (xs : List String) : Expr := .term (.lit (.arr (xs.map fun x => .obj (cmd x))))

/-- The two-copy fixture in conformance/interleavings.ts, evaluated using the same
command and effect semantics as the schedule proofs. -/
private def fixture (guarded : Bool) : Machine where
  states := [state 0 false, state 0 true, state 1 false, state 1 true]
  initial := [state 0 false, state 1 true]
  keys := ["n", "flag"]
  commands := [cmd "plan", cmd "empty", cmd "reset"]
  update := [("n", .term (.lit (.int 0))), ("flag", .term (.lit (.bool false)))]
  shapes := [("plan", some [
    { after := [("n", .term (.lit (.int 1))), ("flag", .term (.pos ⟨.state, ["flag"]⟩))],
      failure := none, ifUnchanged := guarded },
    { after := [("n", .term (.lit (.int 1))), ("flag", .term (.lit (.bool true)))],
      failure := none, writes := some ["flag"] }]), ("empty", some [])]
  emit := .choose (isCmd "plan") (emit ["empty", "reset"])
    (.choose (isCmd "empty") (emit ["reset"]) (emit []))
  invariants := []

-- A fresh read of zero may set the flag. A reset can change the number
-- between read and commit. Only a guarded write preserves flag ⇒ n = 0.
private def protectedWrite (guarded : Bool) : Machine :=
  { fixture false with
    initial := [state 0 false]
    commands := [cmd "plan", cmd "reset"]
    update := [("n", .term (.lit (.int 1))), ("flag", .term (.lit (.bool false)))]
    interleaveSelector := some (.choose (isCmd "plan")
      (.choose (.cmp .eq (.pos ⟨.state, ["n"]⟩) (.lit (.int 0)))
        (.term (.lit (.tag "plan"))) (.term (.lit (.tag "empty"))))
      (.term (.lit (.tag "reset"))))
    shapes := [("plan", some [
      { after := [("n", .term (.lit (.int 0))), ("flag", .term (.lit (.bool true)))],
        failure := none, ifUnchanged := guarded, writes := some ["flag"] }]), ("empty", some [])]
    emit := emit []
    invariants := [.or (.cmp .eq (.pos ⟨.state, ["flag"]⟩) (.lit (.bool false)))
      (.cmp .eq (.pos ⟨.state, ["n"]⟩) (.lit (.int 0)))] }

private def safeStates := [state 0 false, state 0 true, state 1 false]
example : Safety.Guarantee (protectedWrite true) [] :=
  Safety.sound (region := safeStates) (by decide) (by decide) (by decide)
-- Repeated emissions admit no fixed command budget. Compare the schedules
-- at each individual start, including for an infinite, weakly fair timeline.
private def cycle : Machine :=
  { protectedWrite true with initial := [state 0 false, state 1 false], emit := emit ["reset"] }
private theorem cycleSafe : Safety.Guarantee cycle [] :=
  Safety.sound (region := safeStates) (by decide) (by decide) (by decide)

example {s} (hs : s ∈ cycle.initial) (ticks : ITimeline) :
    FairSchedule (SourceSchedule (cycle.fromStart s) [cmd "reset"]) ticks ↔
      FairSchedule (TargetSchedule (cycle.fromStart s).translate [encFields (cmd "reset")]) ticks :=
  Safety.fair_iff (cycleSafe.fromStart s hs) (cmds := [cmd "reset"])
    (by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) ticks

example : FaultTrace.Guarantee cycle safeStates :=
  FaultTrace.sound (env := []) (region := safeStates) (by decide) (by decide)

-- A two-effect plan emits two commands on success. A failed second
-- effect preserves pending siblings. A crash kills only its own queue.
private def scheduled (xs : List FaultTrace.Choice) :=
  FaultTrace.replay (FaultTrace.native (fixture false))
    ⟨state 0 false, [[cmd "plan", cmd "reset"], [cmd "empty"]], []⟩ xs

example : (scheduled [(0, 0)]).map (·.queues) =
    some [[cmd "reset", cmd "empty", cmd "reset"], [cmd "empty"]] := by rfl
example : (scheduled [(0, 4)]).map (·.queues) =
    some [[cmd "reset"], [cmd "empty"]] := by rfl
example : (scheduled [(0, 4)]).map (·.state) = some (state 1 false) := by rfl
example : (scheduled [(0, 5)]).map (·.state) = some (state 1 true) := by rfl
example : (scheduled [(0, 5), (1, 0)]).map (·.queues) = some [[], [cmd "reset"]] := by rfl
example : scheduled [(0, 5), (0, 0)] = none := by rfl
example : scheduled [(0, 6)] = none := by rfl
example : EffectTrace.Guarantee cycle safeStates :=
  EffectTrace.sound (env := []) (by decide) (by decide)

private def interrupted (guarded : Bool) (xs : List EffectTrace.Choice) :=
  EffectTrace.replay (EffectTrace.source (fixture guarded))
    (EffectTrace.initial (state 0 false) [[cmd "plan", cmd "empty"], [cmd "reset"]]) xs

-- The reset runs after the first write. An implicit failure leaves its
-- result alone and keeps the pending sibling. Death drops the sibling.
example : (interrupted false [(0,0),(0,0),(1,0),(0,2)]).map
    (fun x => (x.state, x.version, x.copies.map (·.queue))) =
    some (state 0 false, 2, [[cmd "empty"], []]) := by rfl
example : (interrupted false [(0,0),(0,0),(1,0),(0,3)]).map
    (fun x => (x.state, x.version, x.copies.map (·.queue))) =
    some (state 0 true, 3, [[], []]) := by rfl
example : interrupted false [(0,0),(0,3)] = none := by rfl
example : EffectTrace.replay (EffectTrace.source (protectedWrite true))
    (EffectTrace.initial (state 0 false) [[cmd "plan"], [cmd "reset"]])
    [(0,0),(1,0),(0,2)] = none := by rfl
example : ¬EffectTrace.Rows cycle [state 0 false] := by decide

private def changes : Safety.Environment :=
  [(state 0 false, state 1 false), (state 1 false, state 0 false), (state 0 false, state 0 false)]

example : EffectTrace.MixedGuarantee (protectedWrite true) changes safeStates :=
  EffectTrace.mixed_sound (by decide) (by decide) (by decide)

example : EffectTrace.ClockGuarantee (protectedWrite true) changes safeStates :=
  EffectTrace.clock_sound (by decide) (by decide) (by decide)

-- The second outside write must invalidate a read made at version one.
-- A later read still succeeds, even after many equal-value writes.
private def compactRun (xs : List EffectTrace.Event) :=
  xs.foldlM (EffectTrace.compact (EffectTrace.mixedSource (protectedWrite true) changes))
    (EffectTrace.initial (state 0 false) [[cmd "plan"], [cmd "plan"]])

example : (compactRun [.external 2, .localStep (0,0), .external 2, .localStep (0,0),
    .external 2, .localStep (1,0), .localStep (1,0)]).map
    (fun x => (x.version, x.history.map (·.action))) =
    some (2, [.write, .read, .external, .refused, .external, .read, .external]) := by rfl
example : compactRun [.external 2, .localStep (0,0), .external 2, .localStep (0,2)] = none := by rfl

private def interfered (xs : List EffectTrace.Event) :=
  xs.foldlM (EffectTrace.mixedSource (protectedWrite true) changes)
    (EffectTrace.initial (state 0 false) [[cmd "plan"]])

-- A write followed by a restore invalidates the original read. The
-- environment cannot take a disabled edge or change a copy's snapshot.
example : (interfered [.localStep (0,0), .external 0, .external 1, .localStep (0,0)]).map
    (fun x => (x.version, x.history.map (·.action))) =
    some (2, [.refused, .external, .external, .read]) := by rfl
example : interfered [.localStep (0,0), .external 2, .localStep (0,2)] = none := by rfl
example : interfered [.external 1] = none := by rfl
example : interfered [.external 3] = none := by rfl
example : (interfered [.localStep (0,0), .external 0, .localStep (0,1)]).map
    (fun x => (x.state, x.version, x.copies.map (·.queue))) =
    some (state 1 false, 1, [[]]) := by rfl

example : FaultTrace.Rows (fixture false) (fixture false).states := by decide
example : ¬FaultTrace.Rows cycle [state 0 false] := by decide

example : ¬Safety.Answers { cycle with emit := emit ["unknown"] } := by decide
example : ¬Safety.Answers { cycle with states := [state 0 false] } := by decide

example : ¬Safety.Valid (protectedWrite false) [] safeStates := by decide
example : ¬Safety.Valid (protectedWrite true) [(state 0 true, state 1 true)] safeStates := by decide
example : ¬Safety.Valid (protectedWrite true) [] [state 0 false, state 1 false] := by decide

example : (fixture false).checkBegins false = true := by decide
example : (fixture true).checkBegins true = true := by decide
example : (fixture true).checkBegins false = false := by decide

example : ({ fixture false with update := [("n", .term (.pos ⟨.state, ["missing"]⟩))] } :
    Machine).checkBegins true = false := by decide

-- A selector must evaluate to a tag. An in-flight plan keeps the answer
-- selected at Begin even if another copy changes the selection.
example : ({ fixture false with interleaveSelector := some (.term (.lit (.int 0))) } :
    Machine).checkBegins true = false := by decide

private def variablePlan : Machine :=
  { fixture false with
    interleaveSelector := some (.choose (isCmd "plan")
      (.choose (.cmp .eq (.pos ⟨.state, ["n"]⟩) (.lit (.int 1)))
        (.term (.lit (.tag "plan"))) (.term (.lit (.tag "empty"))))
      (.term (.lit (.tag "reset"))))
    emit := emit [] }

example : (checkedReplay variablePlan 1 [cmd "plan", cmd "reset", cmd "plan"] (state 1 true)
    [(0, .start), (1, .now), (2, .empty), (0, .write), (0, .write)]).isSome = true := by decide

-- The first write bumps the version only from one of the two starts.
private def afterRace (s : Rec) (a : IAction) :=
  (replaySchedule (fixture true) [cmd "plan", cmd "plan"] s
    [(0, .start), (1, .start), (0, .write), (1, a)]).isSome

example : afterRace (state 0 false) .refuse = true := by decide
example : afterRace (state 0 false) .write = false := by decide
example : afterRace (state 1 true) .refuse = false := by decide
example : afterRace (state 1 true) .write = true := by decide

-- A plan emits empty and reset, and empty emits one more reset.
private def reserve (c : TRec) : Nat :=
  match lookup c "type" with
  | some (.str "plan") => 3
  | some (.str "empty") => 1
  | _ => 0

set_option maxHeartbeats 800000 in
private theorem closed (g : Bool) : Closure.Closed (fixture g).translate reserve := by
  cases g <;> decide

private theorem regular (g : Bool) : (fixture g).Regular := by
  refine ⟨by simp [fixture], ?_, ?_⟩
  · simp [fixture, state]
  · intro s hs t ht k a b ha hb
    simp [fixture] at hs ht
    rcases hs with rfl | rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | rfl <;>
      by_cases h : "n" = k <;> simp [state, lookup, h] at ha hb <;>
      try (obtain ⟨_, ha⟩ := ha; obtain ⟨_, hb⟩ := hb)
    all_goals subst_vars; constructor
    all_goals first | rfl | simp [Val.deepEq]

-- The conformance generator visits two copies. The same premises hold for
-- any finite number of copies, with the same four-command budget per copy.
private theorem checks (g : Bool) (n : Nat) :
    CompletionChecks (fixture g) (List.replicate n (cmd "plan")) 4 g := by
  apply CompletionChecks.ofClosed (regular g) _ _ _ (closed g)
  · simp [fixture]
  · intro c hc
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc
    exact ⟨by simp [fixture], by decide⟩
  · cases g <;> decide

example : ¬Closure.Closed (fixture false).translate (fun _ => 0) := by decide

-- With no emissions, the only violation is a write that increases the
-- reserve of another copy's waiting reset command.
private def growing (s c : TRec) : Nat :=
  match lookup s "n", lookup c "type" with
  | some (.int 1), some (.str "reset") => 1
  | _, _ => 0

example : ¬Closure.Ranked variablePlan.translate growing := by decide

-- All individual results belong to these states. A concurrent reset can
-- nevertheless put n back to zero before a write of just the flag.
private def missingMerge : Machine :=
  { fixture false with states := [state 0 false, state 1 false, state 1 true] }

example : missingMerge.checkBegins false = true := by decide
example : ¬Closure.Closed missingMerge.translate reserve := by decide
example : (replaySchedule missingMerge [cmd "plan", cmd "plan"] (state 0 false)
    [(0, .start), (0, .write), (1, .start), (1, .write), (1, .write),
     (1, .empty), (1, .now), (0, .write)]).map SCfg.state = some (state 0 true) := by rfl

example (g : Bool) (n : Nat) {s} (hs : s ∈ (fixture g).initial) {ticks}
    (fair : FairSchedule (SourceSchedule ((fixture g).fromStart s) (List.replicate n (cmd "plan"))) ticks) :
    Completed ((fixture g).fromStart s) (List.replicate n (cmd "plan")) g ticks :=
  ifair_completion_from_start (checks g n) hs (.inl fair)

-- A replay that computes a result may still be illegal.
example : (checkedReplay (fixture false) 4 [cmd "reset"] (state 1 false) [(0,.now)]).isSome = false := by decide
example : (checkedReplay (fixture false) 0 [cmd "reset"] (state 1 true) [(0,.now)]).isSome = false := by decide
example : (checkedReplay (fixture false) 1 [cmd "reset"] (state 1 true) [(0,.now)]).isSome = true := by decide
example : (checkedReplay (fixture false) 4 [cmd "unknown"] (state 1 true) []).isSome = false := by decide
example : (checkedReplay missingMerge 4 [cmd "plan", cmd "plan"] (state 0 false)
    [(0, .start), (0, .write), (1, .start), (1, .write), (1, .write),
     (1, .empty), (1, .now), (0, .write)]).isSome = false := by decide

private def effect (e : IEff) : Val :=
  .obj [("state", .obj e.state), ("guard", .bool e.ifUnchanged),
    ("writes", match e.writes with | none => .null | some ws => .arr (ws.map Val.tag))]

private def copy : SCopy → Val
  | .finished => .obj [("status", .tag "finished")]
  | .refused => .obj [("status", .tag "refused")]
  | .idle q n => .obj [("status", .tag "idle"), ("queue", .arr (q.map Val.obj)), ("started", .int n)]
  | .running es pc seen rv em q n =>
    .obj [("status", .tag "running"), ("queue", .arr (q.map Val.obj)), ("started", .int n),
      ("index", .int pc), ("seen", .obj seen), ("readVersion", .int rv),
      ("emits", .arr (em.map Val.obj)), ("plan", .arr (es.map effect))]

private def project (cfg : SCfg) : Val :=
  .obj [("state", .obj cfg.state), ("previous", .obj cfg.previous),
    ("version", .int cfg.version), ("copies", .arr (cfg.copies.map copy))]

def check (j : Json) : Except String Verdict := do
  let guarded ← Json.bool (← Json.field j "guarded")
  let start ← Json.fields (← Json.val (← Json.field j "start"))
  let choices ← (← Json.arr (← Json.field j "choices")).toList.mapM fun step => do
    let action : IAction ← match ← Json.str (← Json.field step "action") with
      | "now" => pure .now
      | "start" => pure .start
      | "empty" => pure .empty
      | "refuse" => pure .refuse
      | "write" => pure .write
      | other => throw s!"unknown interleaving action {other}"
    pure ((← (← Json.field step "copy").getNat?), action)
  let expected ← Json.val (← Json.field j "expected")
  let actual := checkedReplay (fixture guarded) 4 [cmd "plan", cmd "plan"] start choices
  pure { model := actual.any fun cfg => valEq (project cfg) expected, chisel := true, tla := none }

namespace Mixed
open EffectTrace

-- A guarded write with recovery, an unguarded write without recovery,
-- and a reset command emitted only when both effects succeed.
private def machine : Machine :=
  { fixture true with
    initial := [state 0 false]
    commands := [cmd "plan", cmd "reset"]
    shapes := [("plan", some [
      { after := [("n", .term (.lit (.int 1))), ("flag", .term (.pos ⟨.state, ["flag"]⟩))],
        failure := some (fixture true).update, ifUnchanged := true },
      { after := [("n", .term (.lit (.int 1))), ("flag", .term (.lit (.bool true)))],
        failure := none, writes := some ["flag"] }])]
    emit := .choose (isCmd "plan") (emit ["reset"]) (emit [])
    invariants := [.cmp .le (.pos ⟨.state, ["n"]⟩) (.lit (.int 1))] }

private def env := changes ++ [(state 0 false, state 1 false)]

set_option maxHeartbeats 2000000 in
example : ClockGuarantee machine env machine.states :=
  clock_sound (by decide) (by decide) (by decide)

private def action : Action → String
  | .direct => "run"
  | .read => "read"
  | .write => "write"
  | .refused => "refused"
  | .failed => "failed"
  | .crashed => "crashed"
  | .writeCrash => "writeCrash"
  | .external => "external"

-- Each of two copies can choose one of up to four moves. The remaining
-- numbers index the environment. Preserve terminal causes after queue loss.
private structure Run where
  cfg : Config Rec
  statuses : List String
  previous : Rec

private def move (x : Run) (i : Nat) : Option Run := do
  let p := i / 4
  let e := if i < 8 then Event.localStep (p, i % 4) else Event.external (i - 8)
  let y ← compact (mixedSource machine env) x.cfg e
  if i >= 8 then return ⟨y, x.statuses, x.cfg.state⟩
  let a ← y.history.head?
  let cp ← y.copies[p]?
  let status := match a.action with
    | .crashed | .writeCrash => "crashed"
    | .refused => "refused"
    | _ => if cp.queue.isEmpty then "finished" else "running"
  let previous := match a.action with
    | .direct | .write | .writeCrash => x.cfg.state
    | _ => if a.wrote then x.cfg.state else x.previous
  return ⟨y, x.statuses.set p status, previous⟩

private def snapshot (x : Run) : Val :=
  let copies := (x.cfg.copies.zip x.statuses).map fun (cp, status) =>
    Val.obj [("queue", .arr (cp.queue.map Val.obj)), ("pc", .int cp.pc),
      ("version", .int cp.version), ("status", .tag status)]
  .obj [("state", .obj x.cfg.state), ("previous", .obj x.previous),
    ("version", .int x.cfg.version), ("copies", .arr copies)]

def check (j : Json) : Except String Verdict := do
  let path ← (← Json.arr (← Json.field j "path")).toList.mapM (·.getNat?)
  let expected ← Json.val (← Json.field j "expected")
  let start := initial (state 0 false) [[cmd "plan"], [cmd "plan"]]
  let some x := path.foldlM move ⟨start, ["running", "running"], start.state⟩
    | throw "invalid mixed schedule"
  let edges := (List.range (8 + env.length)).filterMap fun i => do
    let y ← move x i
    let a ← y.cfg.history.head?
    return Val.obj [("event", .int i), ("action", .tag (action a.action)), ("next", snapshot y)]
  let actual := Val.obj [("current", snapshot x), ("edges", .arr edges)]
  pure { model := valEq actual expected, chisel := true, tla := none }

end Mixed

end Interleaving

def checkVector (j : Json) : Except String Verdict := do
  if (j.getObjValAs? String "kind").toOption == some "mixed" then return ← Interleaving.Mixed.check j
  if (j.getObjValAs? String "kind").toOption == some "schedule" then return ← Interleaving.check j
  if (j.getObjValAs? String "kind").toOption == some "round" then return ← checkRoundVector j
  if (j.getObjValAs? String "kind").toOption == some "run" then return ← checkRunVector j
  if (j.getObjValAs? String "kind").toOption == some "outcomes" then return ← checkOutcomesVector j
  if (j.getObjVal? "expr").isOk then return ← checkExprVector j
  let r ← Json.rule (← Json.field j "rule")
  let st ← Json.fields (← Json.val (← Json.field j "state"))
  let cmd ← Json.fields (← Json.val (← Json.field j "command"))
  let expected ← Json.bool (← Json.field j "expected")
  let table ← Json.strings (← Json.field j "table")
  -- The table is the strings of the vector in code point order, which is what `Env` holds as a proof: a vector out of order is no vector.
  let env : Env ← if h : table.Pairwise (· < ·) then pure { state := st, command := cmd, table := table, table_sorted := h }
    else throw "the table of a vector is not in code point order"
  let tla ← match j.getObjVal? "tla" with
    | .error _ => pure none
    | .ok .null => pure (some (r.translate.eval env.enc, none))
    | .ok b => pure (some (r.translate.eval env.enc, some (← Json.bool b)))
  pure { model := r.ts env, chisel := expected, tla := tla }

/-- The version of the vector format `conformance/generate.ts` writes (`VECTOR_VERSION` there); change both together. -/
def vectorVersion : Nat := 7

def main (args : List String) : IO UInt32 := do
  let some (path, standalone) := (match args with
    | [path] => some (path, false)
    | [path, "--standalone"] => some (path, true)
    | _ => none) | do IO.eprintln "usage: conformance vectors.json [--standalone]"; pure 2
  let text ← IO.FS.readFile path
  let json ← match Json.parse text with
    | .ok j => pure j
    | .error e => do IO.eprintln s!"cannot read {path}: {e}"; return 2
  match json.getObjValAs? Nat "version" with
  | .ok v =>
    if v != vectorVersion then
      IO.eprintln s!"{path} is version {v} of the vector format; this program reads version {vectorVersion}"
      return 2
  | .error e =>
    IO.eprintln s!"{path} has no version that is a natural number ({e}): write it with conformance/generate.ts, which writes version {vectorVersion}"
    return 2
  let vectors ← match json.getObjVal? "vectors" >>= Json.getArr? with
    | .ok a => pure a
    | .error e => do IO.eprintln s!"{path} holds no array of vectors: {e}"; pure #[]
  -- Generated suites carry both counts. Small hand-written reproductions may omit them.
  if let .ok counts := json.getObjVal? "scheduleCounts" then
    for kind in ["schedule", "mixed"] do
      let .ok expected := counts.getObjValAs? Nat kind
        | do IO.eprintln s!"invalid scheduleCounts entry for {kind}"; return 2
      let actual := vectors.foldl (fun n v => if v.getObjValD "kind" == .str kind then n + 1 else n) 0
      if expected == 0 || actual != expected then
        IO.eprintln s!"found {actual} {kind} vectors, expected {expected} and at least one"
        return 1
  else if !standalone then
    IO.eprintln "missing scheduleCounts (use --standalone for an isolated reproduction)"
    return 2
  let mut bad := 0
  let mut badTla := 0
  let mut compared := 0
  let mut lenient := 0
  let mut undecodable := 0
  for (v, i) in vectors.toList.zipIdx do
    match checkVector v with
    | .ok verdict =>
      if verdict.model != verdict.chisel then
        bad := bad + 1
        if bad ≤ 10 then
          IO.println s!"vector {i}: the model says {verdict.model}, chisel says {verdict.chisel}: {v.compress}"
      match verdict.tla with
      | none => pure ()
      | some (modelTla, manyan) =>
        compared := compared + 1
        -- Where the model defines the formula, Manyan must answer it alike. Where the model leaves it undefined (TLC refuses to
        -- compare values of two kinds), Manyan may refuse or be lenient, but an answer it gives must be what chisel computes.
        let agrees := match modelTla, manyan with
          | some a, some b => a == b
          | some _, none => false
          | none, some b => b == verdict.chisel
          | none, none => true
        if !agrees then
          badTla := badTla + 1
          if badTla ≤ 10 then
            IO.println s!"vector {i}: the model of TLA+ says {modelTla}, Manyan says {manyan}: {v.compress}"
        if agrees && modelTla.isNone && manyan.isSome then lenient := lenient + 1
    | .error e =>
      undecodable := undecodable + 1
      if undecodable ≤ 5 then IO.println s!"vector {i} cannot be read: {e}"
  IO.println s!"{vectors.size} vectors, {bad} differ from chisel; {compared} translated, {badTla} differ from Manyan ({lenient} where the model leaves the formula undefined and Manyan answers what chisel does); {undecodable} cannot be read"
  pure (if bad == 0 && badTla == 0 && undecodable == 0 && vectors.size > 0 then 0 else 1)
