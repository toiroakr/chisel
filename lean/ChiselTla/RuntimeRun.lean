import ChiselTla.RuntimeOutcomes

/-!
# `runMachineOutcomes` over a whole run, with the schemas, the emitted commands and the limits

`RuntimeOutcomes.lean` models one command whose effects leave `a` (or `fl` on failure) in turn: `tsOutcomes` is proved equal to `outcomesOf`. The real
`runMachineOutcomes` of `src/machine.ts` does more, and this file writes down the rest, from `follow` and `runMachineOutcomes`, for a machine whose
transition is a table (what each command declares does not depend on the state, which the vectors of `lake exe conformance` need and no more):

* the schemas: the current state (a bare error, `TsEnd.state`: `follow` parses it before its loop), each command taken from the queue, the state a direct answer leaves, every effect's state and failure state and every emitted
  command are parsed (`stateOk`, `cmdOk`); a refusal is a `MachineFailure`, an outcome with an `error` (`TsEnd.failure`). A transition with effects is read whole
  before the first effect is performed, so a state or a command outside the schema refuses all of it and leaves no choice behind;
* the commands a step emits run as steps of their own, in the order of the queue, each making its own choices (the `choose` closure is one for the whole run, so its
  counter goes on from step to step), and an emitted command that is itself refused, or that declares effects, is read the same way;
* a death clears the queue, a failed effect leaves it as it was without the commands the step emitted;
* `maxCommands` (`TsEnd.limit` where the queue is not empty after that many steps) and `maxOutcomes` (`TsEnd.limit` as the outcome after the last that fits).

`lake exe conformance` reads the vectors of kind `run`, which `conformance/generate.ts` builds by running the real function on such machines, and compares
every outcome (the final state and each step's command, state, `stopped` and `died`, or the kind of error) with `tsRunOutcomes` in order. What is proved
here is that the step with effects is the one of `RuntimeOutcomes.lean` (`tsEffects_eq_tsRun`); that the loop over steps and tapes is the real one is checked by
the vectors, a sample.
-/
namespace ChiselTla

/-- What the transition answers for one command: the effects (state they leave and the one they leave on failure) or, when `effects` is `none`, a direct state; and the
commands it emits (indices; one outside the enum is refused). -/
structure TsDecl where
  effects : Option (List (Int × Option Int))
  direct : Int
  emitted : List Int

/-- The transition as a table by command, and the range `lo..hi` of the state's schema. -/
structure TsMachine where
  decls : List TsDecl
  lo : Int
  hi : Int

def TsMachine.stateOk (m : TsMachine) (n : Int) : Bool := decide (m.lo ≤ n ∧ n ≤ m.hi)

def TsMachine.cmdOk (m : TsMachine) (c : Int) : Bool := decide (0 ≤ c ∧ c < m.decls.length)

def TsMachine.decl? (m : TsMachine) (c : Int) : Option TsDecl := if 0 ≤ c then m.decls[c.toNat]? else none

/-- One step of a run, as `MachineStep` says it: the command, the state it left, whether an effect failed or the process died in it, and whether it died. -/
structure TsStep where
  command : Int
  after : Int
  stopped : Bool
  died : Bool
  deriving DecidableEq, Repr

inductive TsEnd where
  | ok (final : Int) (steps : List TsStep)
  /-- a `MachineFailure` (a schema refused a command, or something a command declares) -/
  | failure
  /-- the bare error of the current state a schema refuses: `follow` parses it before the loop whose refusals are `MachineFailure`s -/
  | state
  /-- a `MachineLimitError` -/
  | limit
  deriving DecidableEq, Repr

/-- The effects of one command with at least one effect, from the choice `k`: the state it ends in, whether it stopped, whether the process died, the next choice and the tapes
it queued. With `crashes` the process may die before each effect and after the last. -/
def tsEffects (crashes : Bool) (decided : List Bool) : Nat → Int → List (Int × Option Int) → Int × Bool × Bool × Nat × List (List Bool)
  | k, cur, [] =>
    if crashes then let c := tsChoose decided k; (cur, c.1, c.1, k + 1, c.2) else (cur, false, false, k, [])
  | k, cur, (a, fl) :: rest =>
    let d : Bool × Nat × List (List Bool) := if crashes then (let d := tsChoose decided k; (d.1, k + 1, d.2)) else (false, k, [])
    if d.1 then (cur, true, true, d.2.1, d.2.2)
    else
      let f := tsChoose decided d.2.1
      if f.1 then (fl.getD cur, true, false, d.2.1 + 1, d.2.2 ++ f.2)
      else
        let r := tsEffects crashes decided (d.2.1 + 1) a rest
        (r.1, r.2.1, r.2.2.1, r.2.2.2.1, d.2.2 ++ f.2 ++ r.2.2.2.2)

/-- `follow`: the commands of the queue one after the other. `fuel` is for the recursion; it is more than `maxCommands`. -/
def tsFollow (m : TsMachine) (crashes : Bool) (decided : List Bool) (maxCommands : Nat) :
    Nat → Nat → List Int → List TsStep → Int → List (List Bool) → TsEnd × List (List Bool)
  | 0, _, _, _, _, q => (.limit, q)
  | fuel + 1, k, pending, steps, cur, q =>
    match pending with
    | [] => (.ok cur steps, q)
    | c :: rest =>
      if steps.length = maxCommands then (.limit, q)
      else
        match m.decl? c with
        | none => (.failure, q)
        | some d =>
          match d.effects with
          | none =>
            if !(m.stateOk d.direct) || !(d.emitted.all m.cmdOk) then (.failure, q)
            else tsFollow m crashes decided maxCommands fuel k (rest ++ d.emitted) (steps ++ [⟨c, d.direct, false, false⟩]) d.direct q
          | some ds =>
            if !(ds.all fun e => m.stateOk e.1 && (e.2.all m.stateOk)) || !(d.emitted.all m.cmdOk) then (.failure, q)
            else
              match ds with
              | [] => tsFollow m crashes decided maxCommands fuel k (rest ++ d.emitted) (steps ++ [⟨c, cur, false, false⟩]) cur q
              | _ :: _ =>
                let r := tsEffects crashes decided k cur ds
                let pending' := if r.2.2.1 then [] else if r.2.1 then rest else rest ++ d.emitted
                tsFollow m crashes decided maxCommands fuel r.2.2.2.1 pending' (steps ++ [⟨c, r.1, r.2.1, r.2.2.1⟩]) r.1 (q ++ r.2.2.2.2)

/-- The run of one tape: the state and the command are parsed first. -/
def tsRunOne (m : TsMachine) (crashes : Bool) (maxCommands : Nat) (s c : Int) (decided : List Bool) : TsEnd × List (List Bool) :=
  if !(m.stateOk s) then (.state, [])
  else tsFollow m crashes decided maxCommands (maxCommands + 2) 0 [c] [] s []

/-- The loop of `runMachineOutcomes`: take the next tape, and where `maxOutcomes` outcomes are listed already, list the limit instead and stop. -/
def tsLoopFull (run : List Bool → TsEnd × List (List Bool)) (maxOutcomes : Nat) : Nat → Nat → List (List Bool) → List TsEnd → List TsEnd
  | 0, _, _, outs => outs
  | fuel + 1, next, tapes, outs =>
    match tapes[next]? with
    | none => outs
    | some t =>
      if outs.length = maxOutcomes then outs ++ [.limit]
      else
        let r := run t
        tsLoopFull run maxOutcomes fuel (next + 1) (tapes ++ r.2) (outs ++ [r.1])

/-- `runMachineOutcomes m s c { crashes, maxCommands, maxOutcomes }`, for positive limits: the real function refuses a limit that is not a positive safe integer (`positiveLimit`) with a `SpecificationError` before it runs anything, which this model does not represent (`lake exe conformance` refuses a vector with a zero limit). -/
def tsRunOutcomes (m : TsMachine) (crashes : Bool) (maxCommands maxOutcomes : Nat) (s c : Int) : List TsEnd :=
  tsLoopFull (tsRunOne m crashes maxCommands s c) maxOutcomes (maxOutcomes + 2) 0 [[]] []

/-- The effects of `tsFollow` are the run of `RuntimeOutcomes.lean`, which it proves equal to `outcomesOf`: the outcome has the state it ends in, the commands only where it did not stop. -/
theorem tsEffects_eq_tsRun (crashes : Bool) (decided : List Bool) (em : List Int) :
    ∀ (ds : List (Int × Option Int)) (k : Nat) (cur : Int),
      tsRun crashes decided em k cur ds =
        (⟨(tsEffects crashes decided k cur ds).1, if (tsEffects crashes decided k cur ds).2.1 then [] else em,
          (tsEffects crashes decided k cur ds).2.1, (tsEffects crashes decided k cur ds).2.2.1⟩,
         (tsEffects crashes decided k cur ds).2.2.2.2) := by
  intro ds
  induction ds with
  | nil =>
    intro k cur
    cases crashes
    · simp [tsRun, tsEffects]
    · simp only [tsRun, tsEffects, ite_true]
      split <;> simp_all
  | cons d rest ih =>
    obtain ⟨a, fl⟩ := d
    intro k cur
    cases crashes
    · simp only [tsRun, tsEffects, Bool.false_eq_true, ite_false]
      split
      · simp_all
      · rw [ih]; simp_all
    · simp only [tsRun, tsEffects, ite_true]
      split
      · simp_all
      · split
        · simp_all
        · rw [ih]; simp_all

end ChiselTla
