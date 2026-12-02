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
  match evalFields { state := s, command := c } m.update, m.emit.ts { state := s, command := c } with
  | some s', some (.arr xs) => (emittedOf xs).map (fun em => (s', em))
  | _, _ => none

def TMachine.tstep (tm : TMachine) (t c : TRec) : Option (TRec × List TRec) :=
  match tevalFields { state := t, command := c } tm.update, tm.emit.eval { state := t, command := c } with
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
  cases hu : tevalFields { state := encFields s, command := encFields c } m.translate.update with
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
          obtain ⟨r, hr1, hr2⟩ := tevalFields_sound (e := { state := s, command := c }) m.update hu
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
      | emptySet => simp [hu, he] at h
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
`Outcomes(s, c)` of `src/tla.ts`. These cases are worked out from that definition by hand, with states `0`, `1`, `2` (the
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
        | emptySet => simp [hf, he] at h
        | emptyObject => simp [hf, he] at h
        | record _ => simp [hf, he] at h

/-! ## Configurations -/

/-- The configurations TypeScript reaches: a state, the queue of commands still to run and the number run so far. A died
process drops the queue; a failed effect leaves it and emits nothing. -/
inductive CReach (m : Machine) (maxc : Nat) : Rec → List Rec → Nat → Prop
  | init {s : Rec} : s ∈ m.initial → CReach m maxc s [] 0
  | start {s c : Rec} {os : List (Outcome Rec)} {o : Outcome Rec} {d : Nat} :
      CReach m maxc s [] d → c ∈ m.commands → m.outcomes s c = some os → o ∈ os → o.state ∈ m.states →
      (∀ e ∈ o.commands, e ∈ m.commands) → CReach m maxc o.state o.commands 1
  | next {s c : Rec} {rest : List Rec} {os : List (Outcome Rec)} {o : Outcome Rec} {d : Nat} :
      CReach m maxc s (c :: rest) d → d < maxc → m.outcomes s c = some os → o ∈ os → o.state ∈ m.states →
      (∀ e ∈ o.commands, e ∈ m.commands) →
      CReach m maxc o.state ((if o.died then [] else rest) ++ o.commands) (d + 1)

/-- The configurations TLC reaches: `Next` of the translated module. -/
inductive TCReach (tm : TMachine) (maxc : Nat) : TRec → List TRec → Nat → Prop
  | init {t : TRec} : t ∈ tm.initial → TCReach tm maxc t [] 0
  | start {t c : TRec} {os : List (Outcome TRec)} {o : Outcome TRec} {d : Nat} :
      TCReach tm maxc t [] d → c ∈ tm.commands → tm.touts t c = some os → o ∈ os →
      TCReach tm maxc o.state o.commands 1
  | next {t c : TRec} {rest : List TRec} {os : List (Outcome TRec)} {o : Outcome TRec} {d : Nat} :
      TCReach tm maxc t (c :: rest) d → d < maxc → tm.touts t c = some os → o ∈ os →
      TCReach tm maxc o.state ((if o.died then [] else rest) ++ o.commands) (d + 1)

/-- `TypeOK`: the state is a state of the domain and every command in the queue is a command of the domain. -/
def TypeOK (tm : TMachine) (t : TRec) (q : List TRec) : Prop :=
  t ∈ tm.states ∧ ∀ e ∈ q, e ∈ tm.commands

/-- Where TypeScript computes the outcomes of a command in a configuration it reaches, so does TLA+: what the translation
validation checks of every pair of a reachable state and a command. -/
def Machine.CComplete (m : Machine) (maxc : Nat) : Prop :=
  ∀ s qs d, CReach m maxc s qs d → ∀ c os, m.outcomes s c = some os →
    m.translate.touts (encFields s) (encFields c) = some (os.map (Outcome.map encFields))

/-- The outcome TLC chooses is the writing of an outcome TypeScript has. -/
theorem outcome_of_touts {m : Machine} {s c : Rec} {tos : List (Outcome TRec)} {to : Outcome TRec}
    (h : m.translate.touts (encFields s) (encFields c) = some tos) (hto : to ∈ tos) :
    ∃ os o, m.outcomes s c = some os ∧ o ∈ os ∧ o.map encFields = to := by
  obtain ⟨os, hos, hmap⟩ := touts_sound h
  subst hmap
  obtain ⟨o, ho, hoe⟩ := List.mem_map.mp hto
  exact ⟨os, o, hos, ho, hoe⟩

/-- Every configuration TLC reaches, once `TypeOK` holds of all of them, is the writing of one TypeScript reaches. -/
theorem creach_backward {m : Machine} {maxc : Nat}
    (hok : ∀ t q d, TCReach m.translate maxc t q d → TypeOK m.translate t q)
    {t : TRec} {q : List TRec} {d : Nat} (h : TCReach m.translate maxc t q d) :
    ∃ s qs, CReach m maxc s qs d ∧ encFields s = t ∧ qs.map encFields = q := by
  induction h with
  | init ht =>
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp ht
    exact ⟨s, [], CReach.init hs, hse, rfl⟩
  | @start t c os to d hr hc he hto ih =>
    obtain ⟨s, qs, hrs, hse, hqe⟩ := ih
    obtain ⟨c0, hc0, hce⟩ := List.mem_map.mp hc
    have hq0 : qs = [] := by simpa using hqe
    subst hq0
    subst hse
    subst hce
    obtain ⟨os', o, hos, ho, hoe⟩ := outcome_of_touts he hto
    subst hoe
    have hty := hok _ _ _ (TCReach.start hr hc he hto)
    obtain ⟨s3, hs3, hs3e⟩ := List.mem_map.mp hty.1
    have : s3 = o.state := encFields_inj s3 o.state hs3e
    subst this
    have hcs : ∀ e ∈ o.commands, e ∈ m.commands := by
      intro e he'
      obtain ⟨e0, he0, he0e⟩ := List.mem_map.mp (hty.2 _ (List.mem_map_of_mem he'))
      have : e0 = e := encFields_inj e0 e he0e
      subst this
      exact he0
    exact ⟨o.state, o.commands, CReach.start hrs hc0 hos ho hs3 hcs, rfl, rfl⟩
  | @next t c rest os to d hr hlt he hto ih =>
    obtain ⟨s, qs, hrs, hse, hqe⟩ := ih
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
      have hty := hok _ _ _ (TCReach.next hr hlt he hto)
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
      refine ⟨o.state, (if o.died then [] else qs') ++ o.commands, CReach.next hrs hlt hos ho hs3 hcs, rfl, ?_⟩
      cases hd : o.died <;> simp [Outcome.map, hd, List.map_append]

/-- Every configuration TypeScript reaches is the writing of one TLC reaches, once the validation passes. -/
theorem creach_forward {m : Machine} {maxc : Nat} (hc : m.CComplete maxc)
    {s : Rec} {qs : List Rec} {d : Nat} (h : CReach m maxc s qs d) :
    TCReach m.translate maxc (encFields s) (qs.map encFields) d := by
  induction h with
  | init hs => exact TCReach.init (List.mem_map_of_mem hs)
  | @start s c os o d hr hcm he ho hs' hcs ih =>
    have := TCReach.start ih (List.mem_map_of_mem hcm) (hc _ _ _ hr c os he) (List.mem_map_of_mem ho)
    simpa [Outcome.map] using this
  | @next s c rest os o d hr hlt he ho hs' hcs ih =>
    have := TCReach.next ih hlt (hc _ _ _ hr c os he) (List.mem_map_of_mem ho)
    cases hd : o.died <;> simpa [Outcome.map, hd, List.map_append] using this

/-- What `checkMachineTla` reports as held (`TypeOK` and every invariant at every configuration it reaches) is true of
the machine TypeScript runs: every state of every run keeps the invariants. -/
theorem cheld_sound {m : Machine} {maxc : Nat} (hc : m.CComplete maxc)
    (h : ∀ t q d, TCReach m.translate maxc t q d →
      TypeOK m.translate t q ∧ ∀ f ∈ m.translate.invariants, f.eval { state := t, command := [] } = some true) :
    ∀ s qs d, CReach m maxc s qs d → ∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true := by
  intro s qs d hs r hr
  have h1 := (h _ _ _ (creach_forward hc hs)).2 r.translate (List.mem_map_of_mem hr)
  exact Rule.sound r { state := s, command := [] } h1

/-- What `checkMachineTla` reports as broken is true of the machine TypeScript runs, when `TypeOK` holds of every
configuration TLC reaches. -/
theorem cbroken_sound {m : Machine} {maxc : Nat}
    (hok : ∀ t q d, TCReach m.translate maxc t q d → TypeOK m.translate t q)
    {t : TRec} {q : List TRec} {d : Nat} (ht : TCReach m.translate maxc t q d) {f : TForm}
    (hf : f ∈ m.translate.invariants) (hb : f.eval { state := t, command := [] } = some false) :
    ∃ s qs d', CReach m maxc s qs d' ∧ ∃ r ∈ m.invariants, r.ts { state := s, command := [] } = false := by
  obtain ⟨s, qs, hs, hse, _⟩ := creach_backward hok ht
  subst hse
  obtain ⟨r, hr, hfr⟩ := List.mem_map.mp hf
  subst hfr
  exact ⟨s, qs, d, hs, r, hr, Rule.sound r { state := s, command := [] } hb⟩

end ChiselTla
