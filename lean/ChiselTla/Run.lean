import ChiselTla.Core
import ChiselTla.Equal
import ChiselTla.Agree
import ChiselTla.Machine
import ChiselTla.Sound

/-!
# Runs: emitted commands, the queue and the budget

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

def temittedOf : List TVal → Option (List TRec)
  | [] => some []
  | .record r :: rest => (temittedOf rest).map (r :: ·)
  | _ => none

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
      simp only [encList, Val.enc, temittedOf] at h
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
        simp [encList, Val.enc, temittedOf, ih hr]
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
          obtain ⟨v, hv, hvw⟩ := Expr.sound m.emit (e := { state := s, command := c }) he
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
          | obj _ => simp [Val.enc] at hvw
      | bool _ => simp [hu, he] at h
      | int _ => simp [hu, he] at h
      | str _ => simp [hu, he] at h
      | emptySet => simp [hu, he] at h
      | record _ => simp [hu, he] at h

/-! ## Configurations -/

/-- The configurations TypeScript reaches: a state, the queue of commands still to run and the number run so far. -/
inductive CReach (m : Machine) (maxc : Nat) : Rec → List Rec → Nat → Prop
  | init {s : Rec} : s ∈ m.initial → CReach m maxc s [] 0
  | start {s c s' : Rec} {em : List Rec} {d : Nat} :
      CReach m maxc s [] d → c ∈ m.commands → m.step s c = some (s', em) → s' ∈ m.states →
      (∀ e ∈ em, e ∈ m.commands) → CReach m maxc s' em 1
  | next {s c s' : Rec} {rest em : List Rec} {d : Nat} :
      CReach m maxc s (c :: rest) d → d < maxc → m.step s c = some (s', em) → s' ∈ m.states →
      (∀ e ∈ em, e ∈ m.commands) → CReach m maxc s' (rest ++ em) (d + 1)

/-- The configurations TLC reaches: `Next` of the translated module. -/
inductive TCReach (tm : TMachine) (maxc : Nat) : TRec → List TRec → Nat → Prop
  | init {t : TRec} : t ∈ tm.initial → TCReach tm maxc t [] 0
  | start {t c t' : TRec} {em : List TRec} {d : Nat} :
      TCReach tm maxc t [] d → c ∈ tm.commands → tm.tstep t c = some (t', em) → TCReach tm maxc t' em 1
  | next {t c t' : TRec} {rest em : List TRec} {d : Nat} :
      TCReach tm maxc t (c :: rest) d → d < maxc → tm.tstep t c = some (t', em) →
      TCReach tm maxc t' (rest ++ em) (d + 1)

/-- `TypeOK`: the state is a state of the domain and every command in the queue is a command of the domain. -/
def TypeOK (tm : TMachine) (t : TRec) (q : List TRec) : Prop :=
  t ∈ tm.states ∧ ∀ e ∈ q, e ∈ tm.commands

/-- Where TypeScript computes a step of a configuration it reaches, so does TLA+: what the translation validation checks
of every pair of a reachable state and a command. -/
def Machine.CComplete (m : Machine) (maxc : Nat) : Prop :=
  ∀ s qs d, CReach m maxc s qs d → ∀ c s' em, m.step s c = some (s', em) →
    m.translate.tstep (encFields s) (encFields c) = some (encFields s', em.map encFields)

/-- Every configuration TLC reaches, once `TypeOK` holds of all of them, is the writing of one TypeScript reaches. -/
theorem creach_backward {m : Machine} {maxc : Nat}
    (hok : ∀ t q d, TCReach m.translate maxc t q d → TypeOK m.translate t q)
    {t : TRec} {q : List TRec} {d : Nat} (h : TCReach m.translate maxc t q d) :
    ∃ s qs, CReach m maxc s qs d ∧ encFields s = t ∧ qs.map encFields = q := by
  induction h with
  | init ht =>
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp ht
    exact ⟨s, [], CReach.init hs, hse, rfl⟩
  | @start t c t' em d hr hc he ih =>
    obtain ⟨s, qs, hrs, hse, hqe⟩ := ih
    obtain ⟨c0, hc0, hce⟩ := List.mem_map.mp hc
    have hq0 : qs = [] := by simpa using hqe
    subst hq0
    subst hse
    subst hce
    obtain ⟨s', em', hstep, hs'e, hem⟩ := tstep_sound he
    subst hs'e
    subst hem
    have hty := hok _ _ _ (TCReach.start hr hc he)
    obtain ⟨s3, hs3, hs3e⟩ := List.mem_map.mp hty.1
    have : s3 = s' := encFields_inj s3 s' hs3e
    subst this
    have hcs : ∀ e ∈ em', e ∈ m.commands := by
      intro e he'
      obtain ⟨e0, he0, he0e⟩ := List.mem_map.mp (hty.2 _ (List.mem_map_of_mem he'))
      have : e0 = e := encFields_inj e0 e he0e
      subst this
      exact he0
    exact ⟨s3, em', CReach.start hrs hc0 hstep hs3 hcs, rfl, rfl⟩
  | @next t c t' rest em d hr hlt he ih =>
    obtain ⟨s, qs, hrs, hse, hqe⟩ := ih
    subst hse
    cases qs with
    | nil => simp at hqe
    | cons c0 qs' =>
      simp only [List.map, List.cons.injEq] at hqe
      obtain ⟨hce, hqe'⟩ := hqe
      subst hce
      subst hqe'
      obtain ⟨s', em', hstep, hs'e, hem⟩ := tstep_sound he
      subst hs'e
      subst hem
      have hty := hok _ _ _ (TCReach.next hr hlt he)
      obtain ⟨s3, hs3, hs3e⟩ := List.mem_map.mp hty.1
      have : s3 = s' := encFields_inj s3 s' hs3e
      subst this
      have hcs : ∀ e ∈ em', e ∈ m.commands := by
        intro e he'
        have hmem : encFields e ∈ qs'.map encFields ++ em'.map encFields :=
          List.mem_append.mpr (Or.inr (List.mem_map_of_mem he'))
        obtain ⟨e0, he0, he0e⟩ := List.mem_map.mp (hty.2 _ hmem)
        have : e0 = e := encFields_inj e0 e he0e
        subst this
        exact he0
      exact ⟨s3, qs' ++ em', CReach.next hrs hlt hstep hs3 hcs, rfl, by simp⟩

/-- Every configuration TypeScript reaches is the writing of one TLC reaches, once the validation passes. -/
theorem creach_forward {m : Machine} {maxc : Nat} (hc : m.CComplete maxc)
    {s : Rec} {qs : List Rec} {d : Nat} (h : CReach m maxc s qs d) :
    TCReach m.translate maxc (encFields s) (qs.map encFields) d := by
  induction h with
  | init hs => exact TCReach.init (List.mem_map_of_mem hs)
  | @start s c s' em d hr hcm he hs' hcs ih =>
    exact TCReach.start ih (List.mem_map_of_mem hcm) (hc _ _ _ hr c s' em he)
  | @next s c s' rest em d hr hlt he hs' hcs ih =>
    have := TCReach.next ih hlt (hc _ _ _ hr c s' em he)
    simpa [List.map_append] using this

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
