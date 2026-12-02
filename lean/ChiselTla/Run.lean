import ChiselTla.Core
import ChiselTla.Equal
import ChiselTla.Agree
import ChiselTla.Machine
import ChiselTla.Sound

/-!
# Runs: emitted commands, effects, the queue and the budget

`follow` in `src/machine.ts` runs a command, and then the commands it emitted in the order they were emitted: it takes
the head of the queue, runs it, and puts what it emitted at the end. It stops before running more than `maxCommands`
commands. The `Next` of the translated TLA+ has the same two disjuncts: with an empty queue any command of the domain is
run at once; otherwise the head is run while `depth < MaxCommands`. A state, a queue and a depth are a configuration.

What TLC checks at every configuration it reaches is `TypeOK` (the state is a state of the domain and every command in the
queue a command of the domain) and the invariants. TypeScript refuses a state or an emitted command the schema does not
take; TLC reports that as `TypeOK` broken, so the theorems below take `TypeOK` as part of what TLC found held.
-/
namespace ChiselTla

/-! ## One step: the next state and the commands it emits -/

/-- The commands an answer emits, each one parsed as a record. -/
def emittedOf : List Val → Option (List Rec)
  | [] => some []
  | .obj r :: rest => (emittedOf rest).map (r :: ·)
  | _ => none

/-- The commands of a sequence: a command is a record, or `{{}}` when it has no field. -/
def temittedOf : List TVal → Option (List TRec)
  | [] => some []
  | .record r :: rest => (temittedOf rest).map (r :: ·)
  | .emptyObject :: rest => (temittedOf rest).map ([] :: ·)
  | _ => none

theorem temittedOf_cons_obj (r : List (String × Val)) (rest : List TVal) :
    temittedOf (TVal.ofRec (encFields r) :: rest) = (temittedOf rest).map (encFields r :: ·) := by
  cases r with
  | nil => simp [TVal.ofRec, encFields, temittedOf]
  | cons f fs => rw [ofRec_encFields_cons]; simp [temittedOf]

/-- What a command does in a state: the next state and the commands emitted. -/
def Machine.step (m : Machine) (s c : Rec) : Option (Rec × List Rec) :=
  match evalUpd { state := s, command := c } m.update m.carry, m.emit.ts { state := s, command := c } with
  | some s', some (.arr xs) => (emittedOf xs).map (fun em => (s', em))
  | _, _ => none

def TMachine.tstep (tm : TMachine) (t c : TRec) : Option (TRec × List TRec) :=
  match tevalUpd { state := t, command := c } tm.update tm.carry, tm.emit.eval { state := t, command := c } with
  | some t', some (.seq xs) => (temittedOf xs).map (fun em => (t', em))
  | _, _ => none

theorem emittedOf_sound : ∀ (xs : List Val) {tem : List TRec},
    temittedOf (encList xs) = some tem → ∃ em, emittedOf xs = some em ∧ em.map encFields = tem := by
  intro xs
  induction xs with
  | nil => intro tem h; simp only [encList, temittedOf, Option.some.injEq] at h; exact ⟨[], rfl, h⟩
  | cons x rest ih =>
    intro tem h
    cases x with
    | obj r =>
      simp only [encList, Val.enc, temittedOf_cons_obj] at h
      cases hr : temittedOf (encList rest) with
      | none => simp [hr] at h
      | some t' =>
        simp only [hr, Option.map, Option.some.injEq] at h
        obtain ⟨em, hem, hem'⟩ := ih hr
        exact ⟨r :: em, by simp [emittedOf, hem], by rw [← h, ← hem']; simp [List.map]⟩
    | bool _ => simp [encList, Val.enc, temittedOf] at h
    | int _ => simp [encList, Val.enc, temittedOf] at h
    | tag _ => simp [encList, Val.enc, temittedOf] at h
    | null => simp [encList, Val.enc, temittedOf] at h
    | arr _ => simp [encList, Val.enc, temittedOf] at h

theorem emittedOf_complete : ∀ (xs : List Val) {em : List Rec},
    emittedOf xs = some em → temittedOf (encList xs) = some (em.map encFields) := by
  intro xs
  induction xs with
  | nil => intro em h; simp only [emittedOf, Option.some.injEq] at h; subst h; rfl
  | cons x rest ih =>
    intro em h
    cases x with
    | obj r =>
      simp only [emittedOf] at h
      cases hr : emittedOf rest with
      | none => simp [hr] at h
      | some em' =>
        simp only [hr, Option.map, Option.some.injEq] at h
        subst h
        simp [encList, Val.enc, temittedOf_cons_obj, ih hr]
    | bool _ => simp [emittedOf] at h
    | int _ => simp [emittedOf] at h
    | tag _ => simp [emittedOf] at h
    | null => simp [emittedOf] at h
    | arr _ => simp [emittedOf] at h

/-- Where TLA+ defines a step, TypeScript computes the same step. -/
theorem tstep_sound {m : Machine} {s c : Rec} {t' : TRec} {tq : List TRec}
    (h : m.translate.tstep (encFields s) (encFields c) = some (t', tq)) :
    ∃ s' em, m.step s c = some (s', em) ∧ encFields s' = t' ∧ em.map encFields = tq := by
  simp only [TMachine.tstep] at h
  cases hu : tevalUpd { state := encFields s, command := encFields c } m.translate.update m.translate.carry with
  | none => simp [hu] at h
  | some tu =>
    cases he : m.translate.emit.eval { state := encFields s, command := encFields c } with
    | none => simp [hu, he] at h
    | some w =>
      cases w with
      | seq tl =>
        simp only [hu, he] at h
        cases hq : temittedOf tl with
        | none => simp [hq] at h
        | some tem =>
          simp only [hq, Option.map, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨r, hr1, hr2⟩ := tevalUpd_sound (e := { state := s, command := c }) m.update m.carry hu
          obtain ⟨v, hv, hvw⟩ := Expr.sound m.emit { state := s, command := c } he
          cases v with
          | arr xs =>
            simp only [Val.enc, TVal.seq.injEq] at hvw
            subst hvw
            obtain ⟨em, hem, hem'⟩ := emittedOf_sound xs hq
            exact ⟨r, em, by simp [Machine.step, hr1, hv, hem], hr2, hem'⟩
          | bool _ => simp [Val.enc] at hvw
          | int _ => simp [Val.enc] at hvw
          | tag _ => simp [Val.enc] at hvw
          | null => simp [Val.enc] at hvw
          | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [h'] at hvw
      | bool _ => simp [hu, he] at h
      | int _ => simp [hu, he] at h
      | str _ => simp [hu, he] at h
      | null => simp [hu, he] at h
      | emptyObject => simp [hu, he] at h
      | record _ => simp [hu, he] at h

/-! ## What a command can do: the outcomes of its effects -/

/-- What one run of a command comes to: the state it leaves, the commands it emits, and whether an effect failed
(`stopped`) or the process died (`died`). -/
structure Outcome (α : Type) where
  state : α
  commands : List α
  stopped : Bool
  died : Bool

def Outcome.map {α β : Type} (f : α → β) (o : Outcome α) : Outcome β :=
  ⟨f o.state, o.commands.map f, o.stopped, o.died⟩

/-- The state after every effect succeeded. -/
def lastState {α : Type} : α → List (α × Option α) → α
  | s, [] => s
  | _, (a, _) :: rest => lastState a rest

/-- The effect at each place fails: the state it declares for a failure, or the one before it. -/
def failOutcomes {α : Type} : α → List (α × Option α) → List (Outcome α)
  | _, [] => []
  | prev, (a, fl) :: rest => ⟨fl.getD prev, [], true, false⟩ :: failOutcomes a rest

/-- The process dies before the first effect and after each one. -/
def dieOutcomes {α : Type} : α → List (α × Option α) → List (Outcome α)
  | prev, [] => [⟨prev, [], true, true⟩]
  | prev, (a, _) :: rest => ⟨prev, [], true, true⟩ :: dieOutcomes a rest

/-- `Outcomes(s, c)` of the translated module: every effect succeeds, the failure of each effect, and with `crashes` the
process dying. One definition for both sides, since it only reads states. -/
def outcomesOf {α : Type} (crashes : Bool) (s : α) (ds : List (α × Option α)) (em : List α) : List (Outcome α) :=
  ⟨lastState s ds, em, false, false⟩ :: failOutcomes s ds ++ (if crashes && !ds.isEmpty then dieOutcomes s ds else [])

/-! The definitions above are shared by both sides, so a proof that the sides agree does not check them against the
`Outcomes(s, c)` of `src/tla.ts`: `test/tla.test.ts` evaluates that operator in tla-ts and compares it with these cases. They are worked out from that definition by hand, with states `0`, `1`, `2` (the
state before, after the first effect, after the second) and `9` (a declared failure state). -/

-- `state |-> IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE (IF i = 1 THEN s ELSE r.effects[i - 1].state)`
example : failOutcomes (0 : Nat) [(1, some 9), (2, none)] =
    [⟨9, [], true, false⟩, ⟨1, [], true, false⟩] := rfl
example : failOutcomes (0 : Nat) [(1, none), (2, some 9)] =
    [⟨0, [], true, false⟩, ⟨9, [], true, false⟩] := rfl
-- `state |-> IF i = 0 THEN s ELSE r.effects[i].state`, for `i \in 0..Len(r.effects)`
example : dieOutcomes (0 : Nat) [(1, none), (2, none)] =
    [⟨0, [], true, true⟩, ⟨1, [], true, true⟩, ⟨2, [], true, true⟩] := rfl
-- `state |-> IF Len(r.effects) = 0 THEN s ELSE r.effects[Len(r.effects)].state`, with the commands the transition emits
example : outcomesOf false (0 : Nat) [(1, none), (2, none)] [7] =
    [⟨2, [7], false, false⟩, ⟨0, [], true, false⟩, ⟨1, [], true, false⟩] := rfl
example : outcomesOf false (0 : Nat) [] [7] = [⟨0, [7], false, false⟩] := rfl
-- `crashes` adds the deaths only where there are effects (`IF Len(r.effects) = 0 THEN {} ELSE 0..Len(r.effects)`)
example : outcomesOf true (0 : Nat) [] [] = [⟨0, [], false, false⟩] := rfl
example : outcomesOf true (0 : Nat) [(1, none)] [] =
    [⟨1, [], false, false⟩, ⟨0, [], true, false⟩, ⟨0, [], true, true⟩, ⟨1, [], true, true⟩] := rfl

/-- Writing a state does not change what the outcomes are. -/
def encPair (p : Rec × Option Rec) : TRec × Option TRec := (encFields p.1, p.2.map encFields)

theorem lastState_map : ∀ (s : Rec) (ds : List (Rec × Option Rec)),
    lastState (encFields s) (ds.map encPair) = encFields (lastState s ds) := by
  intro s ds
  induction ds generalizing s with
  | nil => rfl
  | cons d rest ih => obtain ⟨a, fl⟩ := d; simp [lastState, encPair, ih]

theorem failOutcomes_map : ∀ (s : Rec) (ds : List (Rec × Option Rec)),
    failOutcomes (encFields s) (ds.map encPair) = (failOutcomes s ds).map (Outcome.map encFields) := by
  intro s ds
  induction ds generalizing s with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨a, fl⟩ := d
    simp only [failOutcomes, List.map, encPair, ih, Outcome.map]
    cases fl <;> simp [Option.getD]

theorem dieOutcomes_map : ∀ (s : Rec) (ds : List (Rec × Option Rec)),
    dieOutcomes (encFields s) (ds.map encPair) = (dieOutcomes s ds).map (Outcome.map encFields) := by
  intro s ds
  induction ds generalizing s with
  | nil => simp [dieOutcomes, Outcome.map]
  | cons d rest ih => obtain ⟨a, fl⟩ := d; simp [dieOutcomes, encPair, ih, Outcome.map]

theorem outcomesOf_map (crashes : Bool) (s : Rec) (ds : List (Rec × Option Rec)) (em : List Rec) :
    outcomesOf crashes (encFields s) (ds.map encPair) (em.map encFields) =
      (outcomesOf crashes s ds em).map (Outcome.map encFields) := by
  simp only [outcomesOf, List.map_cons, List.map_append, lastState_map, failOutcomes_map, Outcome.map,
    List.isEmpty_map]
  cases hc : (crashes && !ds.isEmpty) <;> simp [dieOutcomes_map]

/-- The state an effect leaves when it fails, where it declares one. -/
def evalFail (e : Env) : Option (List (String × Expr)) → Option (Option Rec)
  | none => some none
  | some fl => (evalFields e fl).map some

def tevalFail (e : TEnv) : Option (List (String × TExpr)) → Option (Option TRec)
  | none => some none
  | some fl => (tevalFields e fl).map some

theorem tevalFail_sound {e : Env} : ∀ (fl : Option (List (String × Expr))) {tf : Option TRec},
    tevalFail e.enc (fl.map (fun l => l.map (fun p => (p.1, p.2.translate)))) = some tf →
      ∃ f, evalFail e fl = some f ∧ f.map encFields = tf := by
  intro fl
  cases fl with
  | none => intro tf h; simp only [Option.map, tevalFail, Option.some.injEq] at h; exact ⟨none, rfl, h⟩
  | some l =>
    intro tf h
    simp only [Option.map, tevalFail] at h
    cases hl : tevalFields e.enc (l.map (fun p => (p.1, p.2.translate))) with
    | none => simp [hl] at h
    | some tl =>
      simp only [hl, Option.map, Option.some.injEq] at h
      obtain ⟨r, hr1, hr2⟩ := tevalFields_sound (e := e) l hl
      exact ⟨some r, by simp [evalFail, hr1], by rw [← h, ← hr2]; rfl⟩

/-- The effects of a transition, each with the state it leaves and the one it leaves on failure. -/
def evalEffs (e : Env) : List EffDecl → Option (List (Rec × Option Rec))
  | [] => some []
  | d :: rest =>
    match evalFields e d.after, evalFail e d.failure, evalEffs e rest with
    | some a, some f, some r => some ((a, f) :: r)
    | _, _, _ => none

def tevalEffs (e : TEnv) : List TEffDecl → Option (List (TRec × Option TRec))
  | [] => some []
  | d :: rest =>
    match tevalFields e d.after, tevalFail e d.failure, tevalEffs e rest with
    | some a, some f, some r => some ((a, f) :: r)
    | _, _, _ => none

theorem tevalEffs_sound {e : Env} : ∀ (ds : List EffDecl) {tl : List (TRec × Option TRec)},
    tevalEffs e.enc (ds.map EffDecl.translate) = some tl →
      ∃ rs, evalEffs e ds = some rs ∧ rs.map encPair = tl := by
  intro ds
  induction ds with
  | nil => intro tl h; simp only [List.map, tevalEffs, Option.some.injEq] at h; exact ⟨[], rfl, h⟩
  | cons d rest ih =>
    intro tl h
    simp only [List.map, tevalEffs, EffDecl.translate] at h
    cases ha : tevalFields e.enc (d.after.map (fun p => (p.1, p.2.translate))) with
    | none => simp [ha] at h
    | some ta =>
      cases hf : tevalFail e.enc (d.failure.map (fun l => l.map (fun p => (p.1, p.2.translate)))) with
      | none => simp [ha, hf] at h
      | some tf =>
        cases hr : tevalEffs e.enc (rest.map EffDecl.translate) with
        | none => simp [ha, hf, hr] at h
        | some tr =>
          simp only [ha, hf, hr, Option.some.injEq] at h
          obtain ⟨a, ha1, ha2⟩ := tevalFields_sound (e := e) d.after ha
          obtain ⟨f, hf1, hf2⟩ := tevalFail_sound d.failure hf
          obtain ⟨rs, hrs1, hrs2⟩ := ih hr
          exact ⟨(a, f) :: rs, by simp [evalEffs, ha1, hf1, hrs1],
            by rw [← h, ← ha2, ← hf2, ← hrs2]; simp [encPair]⟩

/-- Every outcome of a command in a state: with no effects the one outcome of its step. -/
def Machine.outcomes (m : Machine) (s c : Rec) : Option (List (Outcome Rec)) :=
  match m.effects with
  | none => (m.step s c).map (fun p => [⟨p.1, p.2, false, false⟩])
  | some ds =>
    match evalEffs { state := s, command := c } ds, m.emit.ts { state := s, command := c } with
    | some rs, some (.arr xs) => (emittedOf xs).map (fun em => outcomesOf m.crashes s rs em)
    | _, _ => none

def TMachine.touts (tm : TMachine) (t c : TRec) : Option (List (Outcome TRec)) :=
  match tm.effects with
  | none => (tm.tstep t c).map (fun p => [⟨p.1, p.2, false, false⟩])
  | some ds =>
    match tevalEffs { state := t, command := c } ds, tm.emit.eval { state := t, command := c } with
    | some rs, some (.seq xs) => (temittedOf xs).map (fun em => outcomesOf tm.crashes t rs em)
    | _, _ => none

/-- Where TLA+ defines the outcomes of a command, TypeScript computes the same outcomes. -/
theorem touts_sound {m : Machine} {s c : Rec} {tos : List (Outcome TRec)}
    (h : m.translate.touts (encFields s) (encFields c) = some tos) :
    ∃ os, m.outcomes s c = some os ∧ os.map (Outcome.map encFields) = tos := by
  have hef' : m.translate.effects = m.effects.map (fun ds => ds.map EffDecl.translate) := rfl
  have hemit : m.translate.emit = m.emit.translate := rfl
  have hcr : m.translate.crashes = m.crashes := rfl
  simp only [TMachine.touts, hef', hemit, hcr] at h
  cases hef : m.effects with
  | none =>
    simp only [hef, Option.map] at h
    cases ht : m.translate.tstep (encFields s) (encFields c) with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨t', tq⟩ := p
      simp only [ht, Option.map, Option.some.injEq] at h
      obtain ⟨s', em, hstep, hs', hem⟩ := tstep_sound (m := m) ht
      exact ⟨[⟨s', em, false, false⟩], by simp [Machine.outcomes, hef, hstep],
        by rw [← h, ← hs', ← hem]; simp [Outcome.map]⟩
  | some ds =>
    simp only [hef, Option.map] at h
    cases hf : tevalEffs { state := encFields s, command := encFields c } (ds.map EffDecl.translate) with
    | none => simp [hf] at h
    | some tr =>
      cases he : m.emit.translate.eval { state := encFields s, command := encFields c } with
      | none => simp [hf, he] at h
      | some w =>
        cases w with
        | seq tl =>
          cases hq : temittedOf tl with
          | none => simp [hf, he, hq] at h
          | some tem =>
            simp only [hf, he, hq, Option.map, Option.some.injEq] at h
            obtain ⟨rs, hrs1, hrs2⟩ := tevalEffs_sound (e := { state := s, command := c }) ds hf
            obtain ⟨v, hv, hvw⟩ := Expr.sound m.emit { state := s, command := c } he
            cases v with
            | arr xs =>
              simp only [Val.enc, TVal.seq.injEq] at hvw
              subst hvw
              obtain ⟨em, hem, hem'⟩ := emittedOf_sound xs hq
              refine ⟨outcomesOf m.crashes s rs em, by simp [Machine.outcomes, hef, hrs1, hv, hem], ?_⟩
              rw [← h, ← hrs2, ← hem', ← outcomesOf_map]
            | bool _ => simp [Val.enc] at hvw
            | int _ => simp [Val.enc] at hvw
            | tag _ => simp [Val.enc] at hvw
            | null => simp [Val.enc] at hvw
            | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [h'] at hvw
        | bool _ => simp [hf, he] at h
        | int _ => simp [hf, he] at h
        | str _ => simp [hf, he] at h
        | null => simp [hf, he] at h
        | emptyObject => simp [hf, he] at h
        | record _ => simp [hf, he] at h

/-- TypeScript reads a transition that declares effects against the schemas whole before it performs the first one: every state an
effect leaves, every state it leaves on failure and every command emitted must be taken, or the answer is refused and no effect is
run (`follow` in `src/machine.ts`). `Machine.outcomes` lists what the plan says; this says that TypeScript accepts the plan. -/
def Machine.PlanOk (m : Machine) (s c : Rec) : Prop :=
  ∀ ds, m.effects = some ds → ∃ rs xs em, evalEffs { state := s, command := c } ds = some rs ∧
    (∀ p ∈ rs, p.1 ∈ m.states ∧ ∀ f, p.2 = some f → f ∈ m.states) ∧
    m.emit.ts { state := s, command := c } = some (.arr xs) ∧ emittedOf xs = some em ∧ ∀ e ∈ em, e ∈ m.commands

/-! ## Configurations -/

/-- The configurations TypeScript reaches: the state, the state before the last step, the queue of commands still to run, the
number run so far, whether the last command stopped (an effect failed or the process died) and the last command. These are
`state`, `previous`, `pending`, `depth`, `stopped` and `last` of the translated module. A died process drops the queue; a
failed effect leaves it and emits nothing. -/
inductive CReach (m : Machine) (maxc : Nat) : Rec → Rec → List Rec → Nat → Bool → Rec → Prop
  | init {s : Rec} : s ∈ m.initial → CReach m maxc s s [] 0 false []
  | start {s p c : Rec} {os : List (Outcome Rec)} {o : Outcome Rec} {d : Nat} {st : Bool} {l : Rec} :
      CReach m maxc s p [] d st l → c ∈ m.commands → m.outcomes s c = some os → m.PlanOk s c → o ∈ os → o.state ∈ m.states →
      (∀ e ∈ o.commands, e ∈ m.commands) → CReach m maxc o.state s o.commands 1 o.stopped c
  | next {s p c : Rec} {rest : List Rec} {os : List (Outcome Rec)} {o : Outcome Rec} {d : Nat} {st : Bool} {l : Rec} :
      CReach m maxc s p (c :: rest) d st l → d < maxc → m.outcomes s c = some os → m.PlanOk s c → o ∈ os → o.state ∈ m.states →
      (∀ e ∈ o.commands, e ∈ m.commands) →
      CReach m maxc o.state s ((if o.died then [] else rest) ++ o.commands) (d + 1) o.stopped c

/-- The configurations TLC reaches: `Next` of the translated module. -/
inductive TCReach (tm : TMachine) (maxc : Nat) : TRec → TRec → List TRec → Nat → Bool → TRec → Prop
  | init {t : TRec} : t ∈ tm.initial → TCReach tm maxc t t [] 0 false []
  | start {t tp c : TRec} {os : List (Outcome TRec)} {o : Outcome TRec} {d : Nat} {st : Bool} {tl : TRec} :
      TCReach tm maxc t tp [] d st tl → c ∈ tm.commands → tm.touts t c = some os → o ∈ os →
      TCReach tm maxc o.state t o.commands 1 o.stopped c
  | next {t tp c : TRec} {rest : List TRec} {os : List (Outcome TRec)} {o : Outcome TRec} {d : Nat} {st : Bool} {tl : TRec} :
      TCReach tm maxc t tp (c :: rest) d st tl → d < maxc → tm.touts t c = some os → o ∈ os →
      TCReach tm maxc o.state t ((if o.died then [] else rest) ++ o.commands) (d + 1) o.stopped c

/-- `TypeOK`: the state is a state of the domain and every command in the queue is a command of the domain. -/
def TypeOK (tm : TMachine) (t : TRec) (q : List TRec) : Prop :=
  t ∈ tm.states ∧ ∀ e ∈ q, e ∈ tm.commands

/-- Where TypeScript computes the outcomes of a command in a configuration it reaches, so does TLA+: what the translation
validation checks of every pair of a reachable state and a command. -/
def Machine.CComplete (m : Machine) (maxc : Nat) : Prop :=
  ∀ s p qs d st l, CReach m maxc s p qs d st l → ∀ c os, m.outcomes s c = some os →
    m.translate.touts (encFields s) (encFields c) = some (os.map (Outcome.map encFields))

/-- The other direction of the translation validation: a pair TypeScript refuses is not accepted by the translation. Where TLC defines
the outcomes of a command, TypeScript accepts the plan whole, which `TypeOK` of the outcome TLC chose cannot say (a plan with one state
outside the domain is refused by TypeScript though the success outcome of its other effects may be in it). -/
def Machine.CAccepts (m : Machine) (maxc : Nat) : Prop :=
  ∀ s p qs d st l, CReach m maxc s p qs d st l → ∀ c os, m.outcomes s c = some os →
    (∃ tos, m.translate.touts (encFields s) (encFields c) = some tos) →
    (qs = [] ∧ c ∈ m.commands ∨ ∃ rest, qs = c :: rest) → m.PlanOk s c

/-- What the module of `src/tla.ts` checks of a plan as the invariant `Plans` (an effectful machine only): where the plan of a command
evaluates, every state an effect leaves, every state it leaves on failure and every command it emits is in the domain. -/
def TMachine.PlanTOk (tm : TMachine) (t c : TRec) : Prop :=
  ∀ tds rs xs em, tm.effects = some tds → tevalEffs { state := t, command := c } tds = some rs →
    tm.emit.eval { state := t, command := c } = some (.seq xs) → temittedOf xs = some em →
    (∀ p ∈ rs, p.1 ∈ tm.states ∧ ∀ f, p.2 = some f → f ∈ tm.states) ∧ ∀ e ∈ em, e ∈ tm.commands

/-- `Plans` of the module: the plan of each command `Next` takes in the configuration, which is every command of the domain when
nothing is queued and the head of the queue otherwise. -/
def TMachine.PlansOk (tm : TMachine) (t : TRec) : List TRec → Prop
  | [] => ∀ c ∈ tm.commands, tm.PlanTOk t c
  | c :: _ => tm.PlanTOk t c

/-- Where TLA+ defines the outcomes of a command and the plan is in the domain, TypeScript accepts the plan whole. -/
theorem plan_of_tplan {m : Machine} {s c : Rec} {tos : List (Outcome TRec)}
    (ht : m.translate.touts (encFields s) (encFields c) = some tos)
    (hp : m.translate.PlanTOk (encFields s) (encFields c)) : m.PlanOk s c := by
  intro ds hef
  have hef' : m.translate.effects = m.effects.map (fun ds => ds.map EffDecl.translate) := rfl
  have hemit : m.translate.emit = m.emit.translate := rfl
  have hcr : m.translate.crashes = m.crashes := rfl
  simp only [TMachine.touts, hef', hemit, hcr, hef, Option.map] at ht
  cases hf : tevalEffs { state := encFields s, command := encFields c } (ds.map EffDecl.translate) with
  | none => simp [hf] at ht
  | some tr =>
    cases he : m.emit.translate.eval { state := encFields s, command := encFields c } with
    | none => simp [hf, he] at ht
    | some w =>
      cases w with
      | seq tl =>
        cases hq : temittedOf tl with
        | none => simp [hf, he, hq] at ht
        | some tem =>
          obtain ⟨rs, hrs1, hrs2⟩ := tevalEffs_sound (e := { state := s, command := c }) ds hf
          obtain ⟨v, hv, hvw⟩ := Expr.sound m.emit { state := s, command := c } he
          cases v with
          | arr xs =>
            simp only [Val.enc, TVal.seq.injEq] at hvw
            subst hvw
            obtain ⟨em, hem, hem'⟩ := emittedOf_sound xs hq
            have key := hp (ds.map EffDecl.translate) tr (encList xs) tem (by simp [hef', hef]) hf he hq
            refine ⟨rs, xs, em, hrs1, ?_, hv, hem, ?_⟩
            · intro p hpm
              have hmem : encPair p ∈ tr := by rw [← hrs2]; exact List.mem_map_of_mem hpm
              obtain ⟨hs, hfl⟩ := key.1 (encPair p) hmem
              obtain ⟨s3, hs3, hs3e⟩ := List.mem_map.mp hs
              have : s3 = p.1 := encFields_inj s3 p.1 hs3e
              subst this
              refine ⟨hs3, fun f hfs => ?_⟩
              obtain ⟨f3, hf3, hf3e⟩ := List.mem_map.mp (hfl (encFields f) (by simp [encPair, hfs]))
              have : f3 = f := encFields_inj f3 f hf3e
              subst this
              exact hf3
            · intro e he'
              obtain ⟨e3, he3, he3e⟩ := List.mem_map.mp (key.2 (encFields e) (by rw [← hem']; exact List.mem_map_of_mem he'))
              have : e3 = e := encFields_inj e3 e he3e
              subst this
              exact he3
          | bool _ => simp [Val.enc] at hvw
          | int _ => simp [Val.enc] at hvw
          | tag _ => simp [Val.enc] at hvw
          | null => simp [Val.enc] at hvw
          | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [h'] at hvw
      | bool _ => simp [hf, he] at ht
      | int _ => simp [hf, he] at ht
      | str _ => simp [hf, he] at ht
      | null => simp [hf, he] at ht
      | emptyObject => simp [hf, he] at ht
      | record _ => simp [hf, he] at ht

/-- The outcome TLC chooses is the writing of an outcome TypeScript has. -/
theorem outcome_of_touts {m : Machine} {s c : Rec} {tos : List (Outcome TRec)} {to : Outcome TRec}
    (h : m.translate.touts (encFields s) (encFields c) = some tos) (hto : to ∈ tos) :
    ∃ os o, m.outcomes s c = some os ∧ o ∈ os ∧ o.map encFields = to := by
  obtain ⟨os, hos, hmap⟩ := touts_sound h
  subst hmap
  obtain ⟨o, ho, hoe⟩ := List.mem_map.mp hto
  exact ⟨os, o, hos, ho, hoe⟩

/-- Every configuration TLC reaches, once `TypeOK` holds of all of them, is the writing of one TypeScript reaches. -/
theorem creach_backward {m : Machine} {maxc : Nat} (hacc : m.CAccepts maxc)
    (hok : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → TypeOK m.translate t q)
    {t tp : TRec} {q : List TRec} {d : Nat} {st : Bool} {tl : TRec} (h : TCReach m.translate maxc t tp q d st tl) :
    ∃ s p qs l, CReach m maxc s p qs d st l ∧ encFields s = t ∧ encFields p = tp ∧ qs.map encFields = q ∧ encFields l = tl := by
  induction h with
  | init ht =>
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp ht
    exact ⟨s, s, [], [], CReach.init hs, hse, hse, rfl, rfl⟩
  | @start t tp c os to d st tl hr hc he hto ih =>
    obtain ⟨s, p, qs, l, hrs, hse, hpe, hqe, hle⟩ := ih
    obtain ⟨c0, hc0, hce⟩ := List.mem_map.mp hc
    have hq0 : qs = [] := by simpa using hqe
    subst hq0
    subst hse
    subst hce
    obtain ⟨os', o, hos, ho, hoe⟩ := outcome_of_touts he hto
    subst hoe
    have hty := hok _ _ _ _ _ _ (TCReach.start hr hc he hto)
    obtain ⟨s3, hs3, hs3e⟩ := List.mem_map.mp hty.1
    have : s3 = o.state := encFields_inj s3 o.state hs3e
    subst this
    have hcs : ∀ e ∈ o.commands, e ∈ m.commands := by
      intro e he'
      obtain ⟨e0, he0, he0e⟩ := List.mem_map.mp (hty.2 _ (List.mem_map_of_mem he'))
      have : e0 = e := encFields_inj e0 e he0e
      subst this
      exact he0
    exact ⟨o.state, s, o.commands, c0, CReach.start hrs hc0 hos (hacc s p [] d st l hrs c0 os' hos ⟨_, he⟩ (Or.inl ⟨rfl, hc0⟩)) ho hs3 hcs, rfl, rfl, rfl, rfl⟩
  | @next t tp c rest os to d st tl hr hlt he hto ih =>
    obtain ⟨s, p, qs, l, hrs, hse, hpe, hqe, hle⟩ := ih
    subst hse
    cases qs with
    | nil => simp at hqe
    | cons c0 qs' =>
      simp only [List.map, List.cons.injEq] at hqe
      obtain ⟨hce, hqe'⟩ := hqe
      subst hce
      subst hqe'
      obtain ⟨os', o, hos, ho, hoe⟩ := outcome_of_touts he hto
      subst hoe
      have hty := hok _ _ _ _ _ _ (TCReach.next hr hlt he hto)
      obtain ⟨s3, hs3, hs3e⟩ := List.mem_map.mp hty.1
      have : s3 = o.state := encFields_inj s3 o.state hs3e
      subst this
      have hcs : ∀ e ∈ o.commands, e ∈ m.commands := by
        intro e he'
        have hmem : encFields e ∈ (if (Outcome.map encFields o).died = true then [] else List.map encFields qs') ++
            (Outcome.map encFields o).commands :=
          List.mem_append.mpr (Or.inr (List.mem_map_of_mem he'))
        obtain ⟨e0, he0, he0e⟩ := List.mem_map.mp (hty.2 _ hmem)
        have : e0 = e := encFields_inj e0 e he0e
        subst this
        exact he0
      refine ⟨o.state, s, (if o.died then [] else qs') ++ o.commands, c0,
        CReach.next hrs hlt hos (hacc s p (c0 :: qs') d st l hrs c0 os' hos ⟨_, he⟩ (Or.inr ⟨qs', rfl⟩)) ho hs3 hcs, rfl, rfl, ?_, rfl⟩
      cases hd : o.died <;> simp [Outcome.map, hd, List.map_append]

/-- Every configuration TypeScript reaches is the writing of one TLC reaches, once the validation passes. -/
theorem creach_forward {m : Machine} {maxc : Nat} (hc : m.CComplete maxc)
    {s p : Rec} {qs : List Rec} {d : Nat} {st : Bool} {l : Rec} (h : CReach m maxc s p qs d st l) :
    TCReach m.translate maxc (encFields s) (encFields p) (qs.map encFields) d st (encFields l) := by
  induction h with
  | init hs => exact TCReach.init (List.mem_map_of_mem hs)
  | @start s p c os o d st l hr hcm he hpl ho hs' hcs ih =>
    have := TCReach.start ih (List.mem_map_of_mem hcm) (hc _ _ _ _ _ _ hr c os he) (List.mem_map_of_mem ho)
    simpa [Outcome.map] using this
  | @next s p c rest os o d st l hr hlt he hpl ho hs' hcs ih =>
    have := TCReach.next ih hlt (hc _ _ _ _ _ _ hr c os he) (List.mem_map_of_mem ho)
    cases hd : o.died <;> simpa [Outcome.map, hd, List.map_append] using this

/-- The premise of the backward results is what the `Plans` invariant of the module establishes: where TLC reaches no configuration whose
plan leaves the domain, every plan TypeScript is given in a configuration it reaches is accepted whole. -/
theorem caccepts_of_plans {m : Machine} {maxc : Nat} (hc : m.CComplete maxc)
    (hpl : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → m.translate.PlansOk t q) : m.CAccepts maxc := by
  intro s p qs d st l hr c os hos htouts hq
  obtain ⟨tos, ht⟩ := htouts
  have hplan := hpl _ _ _ _ _ _ (creach_forward hc hr)
  rcases hq with ⟨hq0, hcm⟩ | ⟨rest, hqr⟩
  · subst hq0
    exact plan_of_tplan ht (hplan _ (List.mem_map_of_mem hcm))
  · subst hqr
    exact plan_of_tplan ht hplan

/-! ## What TLC and TypeScript hold a step to -/

/-- The scope a transition reads: the state before as `before` and the state after as `after`. -/
def transEnv (p s : Rec) : Env := { state := [], command := [], locals := [("before", .obj p), ("after", .obj s)] }

/-- What TypeScript holds a step to besides the invariants (`violation` in `src/machine-check.ts`): a transition, unless the
step left the state as it was, and the precondition of the command, which must agree with whether it changed the state (a
command that stopped may have written nothing yet, so only the other direction holds of it). -/
def Machine.StepOk (m : Machine) (p s l : Rec) (stopped : Bool) : Prop :=
  (Val.deepEq (.obj p) (.obj s) = true ∨ ∀ r ∈ m.transitions, r.ts (transEnv p s) = true) ∧
  (∀ q ∈ m.requires, lookup l m.discriminant = some (.tag q.1) →
    (q.2.ts { state := p, command := l } = false → Val.deepEq (.obj p) (.obj s) = true) ∧
    (q.2.ts { state := p, command := l } = true → Val.deepEq (.obj p) (.obj s) = true → stopped = true))

/-- What TLC holds a configuration to: `TypeOK`, the invariants, `Transition` (`previous = state \/ …`) and `Req` of each
command. The budget is not part of it; TLC reports exceeding it as undetermined. -/
def TLAOk (tm : TMachine) (t tp : TRec) (q : List TRec) (d : Nat) (stopped : Bool) (tl : TRec) : Prop :=
  TypeOK tm t q ∧
  (∀ f ∈ tm.invariants, f.eval { state := t, command := [] } = some true) ∧
  (∀ f ∈ tm.transitions, ∃ b, TVal.same (TVal.ofRec tp) (TVal.ofRec t) = some b ∧
    (b = true ∨ f.eval { state := [], command := [], locals := [("before", TVal.ofRec tp), ("after", TVal.ofRec t)] } = some true)) ∧
  (∀ r ∈ tm.requires, d = 0 ∨ lookup tl tm.discriminant ≠ some (TVal.str r.1) ∨
    ∃ pre b, r.2.eval { state := tp, command := tl } = some pre ∧ TVal.same (TVal.ofRec tp) (TVal.ofRec t) = some b ∧
      (if tm.effects.isSome && stopped then (pre = false → b = true) else pre = !b))

/-- What TLC holds a step to, the transitions and the preconditions of the commands the step runs, is what TypeScript holds it to
(`Machine.StepOk`). This is the one place the two are related: `cheld_sound` reads the premises off a configuration TLC reaches, and
`prove_step_sound` off the obligations `proveMachine` has tla-ts discharge. -/
theorem Machine.stepOk_of_tla (m : Machine) (p s l : Rec) (st : Bool)
    (htr : ∀ f ∈ m.translate.transitions, ∃ b, TVal.same (TVal.ofRec (encFields p)) (TVal.ofRec (encFields s)) = some b ∧
      (b = true ∨ f.eval { state := [], command := [], locals := [("before", TVal.ofRec (encFields p)), ("after", TVal.ofRec (encFields s))] } = some true))
    (hreq : ∀ r ∈ m.translate.requires, lookup (encFields l) m.translate.discriminant = some (TVal.str r.1) →
      ∃ pre b, r.2.eval { state := encFields p, command := encFields l } = some pre ∧
        TVal.same (TVal.ofRec (encFields p)) (TVal.ofRec (encFields s)) = some b ∧
        (if m.translate.effects.isSome && st then (pre = false → b = true) else pre = !b)) :
    m.StepOk p s l st := by
  have hsame : TVal.same (TVal.ofRec (encFields p)) (TVal.ofRec (encFields s)) = TVal.same (Val.obj p).enc (Val.obj s).enc := rfl
  refine ⟨?_, ?_⟩
  · by_cases hdeep : Val.deepEq (.obj p) (.obj s) = true
    · exact Or.inl hdeep
    · right
      intro r hr
      obtain ⟨b, hb, hf⟩ := htr r.translate (List.mem_map_of_mem hr)
      rw [hsame] at hb
      have hb' := same_sound _ _ hb
      rw [alike_eq] at hb'
      rcases hf with hf | hf
      · exact absurd (hb'.trans hf) hdeep
      · exact Rule.sound r (transEnv p s) hf
  · intro q hq hl
    have hqt : (q.1, q.2.translate) ∈ m.translate.requires := List.mem_map_of_mem (f := fun p => (p.1, p.2.translate)) hq
    have hl' : lookup (encFields l) m.translate.discriminant = some (TVal.str q.1) := by
      have h1 : lookup (encFields l) m.discriminant = (lookup l m.discriminant).map Val.enc := by
        rw [encFields_eq]; exact lookup_map Val.enc l m.discriminant
      show lookup (encFields l) m.discriminant = _
      rw [h1, hl]; rfl
    obtain ⟨pre, b, hpre, hb, hcase⟩ := hreq _ hqt hl'
    have hpre' := Rule.sound q.2 { state := p, command := l } hpre
    rw [hsame] at hb
    have hb' := same_sound _ _ hb
    rw [alike_eq] at hb'
    have hst : (m.translate.effects.isSome && st) = (m.effects.isSome && st) := by
      simp [Machine.translate, Option.isSome_map]
    by_cases hcase' : (m.effects.isSome && st) = true
    · rw [hst, if_pos hcase'] at hcase
      simp only [Bool.and_eq_true] at hcase'
      refine ⟨fun hf => ?_, fun _ _ => hcase'.2⟩
      have hpre0 : pre = false := hpre'.symm.trans hf
      exact hb'.trans (hcase hpre0)
    · rw [hst, if_neg hcase'] at hcase
      refine ⟨fun hf => ?_, fun hp hs' => ?_⟩
      · have hpre0 : pre = false := hpre'.symm.trans hf
        rw [hpre0] at hcase
        have : b = true := by
          cases b with
          | true => rfl
          | false => simp at hcase
        exact hb'.trans this
      · have hpre1 : pre = true := hpre'.symm.trans hp
        rw [hpre1] at hcase
        rw [hb'] at hs'
        rw [hs'] at hcase
        simp at hcase

/-- What `checkMachineTla` reports as held (`TypeOK`, the invariants, the transitions and the preconditions at every configuration
it reaches) is true of the machine TypeScript runs: every state of every run keeps the invariants, and every step keeps the
transitions and the preconditions. -/
theorem cheld_sound {m : Machine} {maxc : Nat} (hc : m.CComplete maxc)
    (h : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → TLAOk m.translate t tp q d st tl) :
    ∀ s p qs d st l, CReach m maxc s p qs d st l →
      (∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true) ∧ (0 < d → m.StepOk p s l st) := by
  intro s p qs d st l hs
  obtain ⟨_, hinv, htr, hreq⟩ := h _ _ _ _ _ _ (creach_forward hc hs)
  refine ⟨fun r hr => Rule.sound r { state := s, command := [] } (hinv r.translate (List.mem_map_of_mem hr)), fun hd => ?_⟩
  refine m.stepOk_of_tla p s l st htr (fun r hr hl => ?_)
  rcases hreq r hr with h0 | h1 | h2
  · omega
  · exact absurd hl h1
  · exact h2

/-- A machine without effects never stops. -/
theorem creach_not_stopped {m : Machine} {maxc : Nat} (hne : m.effects = none)
    {s p : Rec} {qs : List Rec} {d : Nat} {st : Bool} {l : Rec} (h : CReach m maxc s p qs d st l) : st = false := by
  have key : ∀ s c os o, m.outcomes s c = some os → o ∈ os → o.stopped = false := by
    intro s c os o hos ho
    simp only [Machine.outcomes, hne] at hos
    cases hst : m.step s c with
    | none => simp [hst] at hos
    | some ps =>
      simp only [hst, Option.map, Option.some.injEq] at hos
      subst hos
      simp at ho
      subst ho
      rfl
  induction h with
  | init => rfl
  | start _ _ he _ ho _ _ _ => exact key _ _ _ _ he ho
  | next _ _ he _ ho _ _ _ => exact key _ _ _ _ he ho

/-- What `checkMachineTla` reports as broken by an invariant is true of the machine TypeScript runs, when `TypeOK` holds of
every configuration TLC reaches. -/
theorem cbroken_invariant_sound {m : Machine} {maxc : Nat} (hacc : m.CAccepts maxc)
    (hok : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → TypeOK m.translate t q)
    {t tp : TRec} {q : List TRec} {d : Nat} {st : Bool} {tl : TRec} (ht : TCReach m.translate maxc t tp q d st tl)
    {f : TForm} (hf : f ∈ m.translate.invariants) (hb : f.eval { state := t, command := [] } = some false) :
    ∃ s p qs d' st' l, CReach m maxc s p qs d' st' l ∧ ∃ r ∈ m.invariants, r.ts { state := s, command := [] } = false := by
  obtain ⟨s, p, qs, l, hs, hse, _⟩ := creach_backward hacc hok ht
  subst hse
  obtain ⟨r, hr, hfr⟩ := List.mem_map.mp hf
  subst hfr
  exact ⟨s, p, qs, d, st, l, hs, r, hr, Rule.sound r { state := s, command := [] } hb⟩

/-- What `checkMachineTla` reports as broken by a transition is true of the machine TypeScript runs: a step that changed the
state and does not keep the transition. -/
theorem cbroken_transition_sound {m : Machine} {maxc : Nat} (hacc : m.CAccepts maxc)
    (hok : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → TypeOK m.translate t q)
    {t tp : TRec} {q : List TRec} {d : Nat} {st : Bool} {tl : TRec} (ht : TCReach m.translate maxc t tp q d st tl)
    {f : TForm} (hf : f ∈ m.translate.transitions)
    (hchanged : TVal.same (TVal.ofRec tp) (TVal.ofRec t) = some false)
    (hb : f.eval { state := [], command := [], locals := [("before", TVal.ofRec tp), ("after", TVal.ofRec t)] } = some false) :
    ∃ s p qs d' st' l, CReach m maxc s p qs d' st' l ∧ Val.deepEq (.obj p) (.obj s) = false ∧
      ∃ r ∈ m.transitions, r.ts (transEnv p s) = false := by
  obtain ⟨s, p, qs, l, hs, hse, hpe, _⟩ := creach_backward hacc hok ht
  subst hse
  subst hpe
  obtain ⟨r, hr, hfr⟩ := List.mem_map.mp hf
  subst hfr
  have hsame : TVal.same (TVal.ofRec (encFields p)) (TVal.ofRec (encFields s)) = TVal.same (Val.obj p).enc (Val.obj s).enc := rfl
  rw [hsame] at hchanged
  have h1 := same_sound _ _ hchanged
  rw [alike_eq] at h1
  exact ⟨s, p, qs, d, st, l, hs, h1, r, hr, Rule.sound r (transEnv p s) hb⟩

/-- What `checkMachineTla` reports as broken by the precondition of a command is true of the machine TypeScript runs: a step of
a command whose precondition disagrees with whether it changed the state. -/
theorem cbroken_requires_sound {m : Machine} {maxc : Nat} (hacc : m.CAccepts maxc)
    (hok : ∀ t tp q d st tl, TCReach m.translate maxc t tp q d st tl → TypeOK m.translate t q)
    {t tp : TRec} {q : List TRec} {d : Nat} {st : Bool} {tl : TRec} (ht : TCReach m.translate maxc t tp q d st tl)
    {r : String × TForm} (hr : r ∈ m.translate.requires) (hd : d ≠ 0)
    (hl : lookup tl m.translate.discriminant = some (TVal.str r.1))
    {pre b : Bool} (hpre : r.2.eval { state := tp, command := tl } = some pre)
    (hb : TVal.same (TVal.ofRec tp) (TVal.ofRec t) = some b)
    (hbad : ¬ (if m.translate.effects.isSome && st then (pre = false → b = true) else pre = !b)) :
    ∃ s p qs d' st' l, CReach m maxc s p qs d' st' l ∧ 0 < d' ∧ ¬ m.StepOk p s l st' := by
  obtain ⟨s, p, qs, l, hs, hse, hpe, _, hle⟩ := creach_backward hacc hok ht
  subst hse
  subst hpe
  subst hle
  obtain ⟨⟨k, rule⟩, hq, hqe⟩ := List.mem_map.mp hr
  simp only [Prod.mk.injEq] at hqe
  obtain ⟨rfl, rfl⟩ := hqe
  have hl' : lookup l m.discriminant = some (.tag k) := by
    have h1 : lookup (encFields l) m.discriminant = (lookup l m.discriminant).map Val.enc := by
      rw [encFields_eq]; exact lookup_map Val.enc l m.discriminant
    have h2 : lookup (encFields l) m.discriminant = some (TVal.str k) := hl
    rw [h1] at h2
    cases hv : lookup l m.discriminant with
    | none => simp [hv] at h2
    | some v =>
      rw [hv] at h2
      simp only [Option.map, Option.some.injEq] at h2
      rw [enc_eq_str v k h2]
  have hpre' := Rule.sound rule { state := p, command := l } hpre
  have hsame : TVal.same (TVal.ofRec (encFields p)) (TVal.ofRec (encFields s)) = TVal.same (Val.obj p).enc (Val.obj s).enc := rfl
  rw [hsame] at hb
  have hb' := same_sound _ _ hb
  rw [alike_eq] at hb'
  refine ⟨s, p, qs, d, st, l, hs, Nat.pos_of_ne_zero hd, fun hok' => ?_⟩
  have hst : (m.translate.effects.isSome && st) = (m.effects.isSome && st) := by
    simp [Machine.translate, Option.isSome_map]
  obtain ⟨_, hreq⟩ := hok'
  obtain ⟨hr1, hr2⟩ := hreq (k, rule) hq hl'
  have hts : rule.ts { state := p, command := l } = pre := hpre'
  by_cases hcase : (m.effects.isSome && st) = true
  · rw [hst, if_pos hcase] at hbad
    cases pre with
    | true => exact hbad (fun h => absurd h (by simp))
    | false =>
      cases b with
      | true => exact hbad (fun _ => rfl)
      | false => exact absurd (hr1 hts) (by rw [hb']; simp)
  · rw [hst, if_neg hcase] at hbad
    cases pre <;> cases b
    · exact absurd (hr1 hts) (by rw [hb']; simp)
    · exact hbad (by simp)
    · exact hbad (by simp)
    · have hst1 : st = true := hr2 hts (hb'.trans rfl)
      subst hst1
      by_cases hef : m.effects = none
      · have := creach_not_stopped hef hs
        simp at this
      · have hsome : m.effects.isSome = true := by
          cases hm : m.effects with
          | none => exact absurd hm hef
          | some _ => rfl
        exact hcase (by simp [hsome])

end ChiselTla
