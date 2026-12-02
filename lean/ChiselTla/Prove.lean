import ChiselTla.Machine
import ChiselTla.Sound
import ChiselTla.Run

/-!
# `proveMachine`: the schema of a state and an inductive proof

`proveMachine` of `src/tla.ts` has a prover show, for every value the schemas of the state and the command allow (`StateOK`,
`CommandOK`, which `Compiler.schema` writes), that the initial states keep the invariants and that a step from a state that keeps
them writes a state that keeps them, and that every command it emits is one the command schema allows. The schemas here are an object of
integers, booleans and enums without refinements (the other kinds, and the invariants a field of a schema carries, are not modelled yet). `Machine.update` and the invariants are the ones the rest of the proof reads.

Design: `FlatSchema.sok` is what `Schema.parse` accepts of a record, `FlatSchema.tok` is what `Compiler.schema` writes, and
they agree on a written value (`sok_iff_tok`), so that what the prover shows of every value of `tok` is true of every value
TypeScript can hold (`prove_sound`).
-/

namespace ChiselTla

/-- One kind of field: `Number.isSafeInteger`, a boolean, or one of the strings of an enum. -/
inductive FieldKind where
  | int
  | bool
  | enum (values : List String)

def FieldKind.ty : FieldKind → Ty
  | .int => .int
  | .bool => .bool
  | .enum _ => .tag

/-- What `Schema.parse` accepts. -/
def FieldKind.ok : FieldKind → Val → Prop
  | .int, .int n => safeInt n = true
  | .bool, .bool _ => True
  | .enum vs, .tag s => s ∈ vs
  | _, _ => False

/-- What `Compiler.schema` writes: `value \in Int /\ value >= MIN /\ value <= MAX`, `value \in BOOLEAN`, `value \in {"a", "b"}`. -/
def FieldKind.tok : FieldKind → TVal → Prop
  | .int, .int n => safeInt n = true
  | .bool, .bool _ => True
  | .enum vs, .str s => s ∈ vs
  | _, _ => False

theorem FieldKind.ok_iff (sc : FieldKind) (v : Val) : sc.ok v ↔ sc.tok v.enc := by
  cases v with
  | obj fs => rcases enc_obj_cases fs with h | ⟨l, h⟩ <;> cases sc <;> simp [FieldKind.ok, FieldKind.tok, h]
  | _ => cases sc <;> simp [FieldKind.ok, FieldKind.tok, Val.enc]

abbrev FlatSchema := List (String × FieldKind)

/-- A record of the schema: each key once, each field of its kind. -/
def FlatSchema.sok (S : FlatSchema) (r : Rec) : Prop :=
  (r.map Prod.fst).Nodup ∧ (∀ p ∈ r, p.1 ∈ S.map Prod.fst) ∧ ∀ p ∈ S, ∃ v, lookup r p.1 = some v ∧ p.2.ok v

/-- `DOMAIN value = {keys} /\ each field`. -/
def FlatSchema.tok (S : FlatSchema) (t : TRec) : Prop :=
  (t.map Prod.fst).Nodup ∧ (∀ p ∈ t, p.1 ∈ S.map Prod.fst) ∧ ∀ p ∈ S, ∃ w, lookup t p.1 = some w ∧ p.2.tok w

theorem FlatSchema.sok_iff (S : FlatSchema) (r : Rec) : S.sok r ↔ S.tok (encFields r) := by
  have hk : (encFields r).map Prod.fst = r.map Prod.fst := by
    rw [encFields_eq]; simp [List.map_map, Function.comp_def]
  have hl : ∀ k, lookup (encFields r) k = (lookup r k).map Val.enc := fun k => by
    rw [encFields_eq]; exact lookup_map Val.enc r k
  have hm : ∀ p, p ∈ encFields r ↔ ∃ q ∈ r, p = (q.1, q.2.enc) := fun p => by
    rw [encFields_eq, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  unfold FlatSchema.sok FlatSchema.tok
  rw [hk]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := (hm p).mp hp
      exact h2 q hq
    · intro p hp
      obtain ⟨v, hv, hok⟩ := h3 p hp
      exact ⟨v.enc, by rw [hl, hv]; rfl, (p.2.ok_iff v).mp hok⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro q hq
      exact h2 (q.1, q.2.enc) ((hm _).mpr ⟨q, hq, rfl⟩)
    · intro p hp
      obtain ⟨w, hw, hok⟩ := h3 p hp
      rw [hl] at hw
      cases hv : lookup r p.1 with
      | none => simp [hv] at hw
      | some v =>
        rw [hv] at hw
        simp only [Option.map_some, Option.some.injEq] at hw
        subst hw
        exact ⟨v, rfl, (p.2.ok_iff v).mpr hok⟩

/-- The kind each field of the state (`S`) and of the command (`C`) has, as `Rule.ok` reads them. -/
def gammaOf (S C : FlatSchema) : Schema
  | ⟨.state, [k]⟩ => (lookup S k).map FieldKind.ty
  | ⟨.command, [k]⟩ => (lookup C k).map FieldKind.ty
  | _ => none

theorem FieldKind.ty_of_ok {sc : FieldKind} {v : Val} (h : sc.ok v) : v.ty = sc.ty := by
  cases sc <;> cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]

theorem FlatSchema.mem_of_lookup (S : FlatSchema) {k : String} {sc : FieldKind} (h : lookup S k = some sc) :
    (k, sc) ∈ S := by
  induction S with
  | nil => simp [lookup] at h
  | cons q rest ih =>
    simp only [lookup] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      rename_i hk
      subst hk
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem FlatSchema.typed_field {S : FlatSchema} {r : Rec} (hr : S.sok r) {k : String} {sc : FieldKind}
    (h : lookup S k = some sc) : ∃ v, (Val.obj r).get [k] = some v ∧ v.ty = sc.ty := by
  obtain ⟨v, hv, hok⟩ := hr.2.2 (k, sc) (S.mem_of_lookup h)
  exact ⟨v, by simp [Val.get, hv], FieldKind.ty_of_ok hok⟩

theorem gammaOf_typed {S C : FlatSchema} {s c : Rec} (hs : S.sok s) (hc : C.sok c) :
    Env.Typed (gammaOf S C) { state := s, command := c } := by
  intro p t hp
  obtain ⟨root, path⟩ := p
  match root, path, hp with
  | .state, [k], hp =>
    simp only [gammaOf, Option.map_eq_some_iff] at hp
    obtain ⟨sc, hsc, rfl⟩ := hp
    exact FlatSchema.typed_field hs hsc
  | .command, [k], hp =>
    simp only [gammaOf, Option.map_eq_some_iff] at hp
    obtain ⟨sc, hsc, rfl⟩ := hp
    exact FlatSchema.typed_field hc hsc
  | .state, [], hp => simp [gammaOf] at hp
  | .state, _ :: _ :: _, hp => simp [gammaOf] at hp
  | .command, [], hp => simp [gammaOf] at hp
  | .command, _ :: _ :: _, hp => simp [gammaOf] at hp
  | .local _, _, hp => simp [gammaOf] at hp

/-- The obligations `proveMachine` has tla-ts discharge for a machine without effects and with schemas without refinements (`FlatSchema` has no
invariants of a field, which `Compiler.schema` adds to its predicate), written as the translated module
states them: over every record the schemas of the state (`S`) and the command (`C`) allow, not over the states a run reaches.
`InitState(s) => StateOK(s) /\ Inv(s)` and `StateOK(s) /\ CommandOK(c) /\ Inv(s) => StateOK(Step(s, c)) /\ Inv(Step(s, c))`. -/
structure Obligations (m : Machine) (S C : FlatSchema) : Prop where
  init : ∀ t ∈ m.translate.initial, S.tok t ∧
    ∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true
  step : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ t', tevalFields { state := t, command := c, locals := [] } m.translate.update = some t' →
      S.tok t' ∧ ∀ f ∈ m.translate.invariants, f.eval { state := t', command := [], locals := [] } = some true
  /-- `\A i \in 1..Len(Step(s, c).commands): CommandOK(Step(s, c).commands[i])`: every command the step emits is one the command
  schema allows. -/
  emit : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ xs, m.translate.emit.eval { state := t, command := c, locals := [] } = some (.seq xs) →
      ∀ tem, temittedOf xs = some tem → ∀ e ∈ tem, C.tok e

/-- What `proveMachine` has tla-ts discharge of the transitions and the preconditions of a machine without effects, over every record
the schemas allow: `\A s, c: StateOK(s) /\ CommandOK(c) /\ Inv(s) => (s = Step(s, c).state \/ Transition_i(s, Step(s, c).state))` for each
transition, and, for each command a precondition names, `Req(s, c) = ~(s = Step(s, c).state)` (the two theorems `proveMachine` states, that the
precondition allows the change and that it forces it, together). -/
structure StepObligations (m : Machine) (S C : FlatSchema) : Prop where
  trans : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ t', tevalFields { state := t, command := c, locals := [] } m.translate.update = some t' →
      ∀ f ∈ m.translate.transitions, ∃ b, TVal.same (TVal.ofRec t) (TVal.ofRec t') = some b ∧
        (b = true ∨ f.eval { state := [], command := [], locals := [("before", TVal.ofRec t), ("after", TVal.ofRec t')] } = some true)
  requires : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ t', tevalFields { state := t, command := c, locals := [] } m.translate.update = some t' →
      ∀ r ∈ m.translate.requires, lookup c m.translate.discriminant = some (TVal.str r.1) →
        ∃ pre b, r.2.eval { state := t, command := c, locals := [] } = some pre ∧ TVal.same (TVal.ofRec t) (TVal.ofRec t') = some b ∧ pre = !b

/-- The states a run reaches when any command the command schema allows may be given. -/
inductive PReach (m : Machine) (C : FlatSchema) : Rec → Prop
  | init {s : Rec} : s ∈ m.initial → PReach m C s
  | step {s c s' : Rec} : PReach m C s → C.sok c → evalFields { state := s, command := c } m.update = some s' →
      PReach m C s'

/-- An invariant that is defined on both sides says the same on both. -/
theorem invariant_iff {S : FlatSchema} {s : Rec} (hs : S.sok s) {r : Rule} (hr : r.ok (gammaOf S []) = true)
    (hfit : r.fits { state := s, command := [] }) :
    r.translate.eval { state := encFields s, command := [], locals := [] } = some true ↔
    r.ts { state := s, command := [] } = true := by
  have hc : FlatSchema.sok [] ([] : Rec) := ⟨by simp, by simp, by simp⟩
  have h := Rule.agree (gammaOf_typed hs hc) r hr
  have henc : (Env.enc { state := s, command := [] } : TEnv) = { state := encFields s, command := [], locals := [] } := rfl
  rw [henc] at h
  rw [h hfit]
  simp

/-- The prover's obligations are enough: what it shows of every record the schemas allow is true of every state a run
of the machine reaches. -/
theorem prove_sound {m : Machine} {S C : FlatSchema} (ob : Obligations m S C)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S []) = true)
    (hupdate : ∀ p ∈ m.update, ∃ ty, p.2.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitUpd : ∀ s c, S.sok s → C.sok c → ∀ p ∈ m.update, p.2.fits { state := s, command := c }) :
    ∀ s, PReach m C s → S.sok s ∧ ∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true := by
  intro s hs
  induction hs with
  | init hmem =>
    obtain ⟨hok, hinvs⟩ := ob.init (encFields _) (List.mem_map_of_mem hmem)
    have hsok := (FlatSchema.sok_iff S _).mpr hok
    refine ⟨hsok, fun r hr => ?_⟩
    exact (invariant_iff hsok (hinv r hr) (hfitInv _ hsok r hr)).mp (hinvs r.translate (List.mem_map_of_mem hr))
  | step hprev hc hev ih =>
    rename_i s c s'
    obtain ⟨hsok, hholds⟩ := ih
    have htyped := gammaOf_typed hsok hc
    obtain ⟨r, her, htr⟩ := evalFields_agree htyped m.update hupdate (hfitUpd s c hsok hc)
    rw [her] at hev
    simp only [Option.some.injEq] at hev
    subst hev
    have hstep := ob.step (encFields s) (encFields c) ((FlatSchema.sok_iff S s).mp hsok)
      ((FlatSchema.sok_iff C c).mp hc)
      (fun f hf => by
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hf
        exact (invariant_iff hsok (hinv r0 hr0) (hfitInv _ hsok r0 hr0)).mpr (hholds r0 hr0))
      (encFields r) htr
    obtain ⟨hok', hinv'⟩ := hstep
    have hsok' := (FlatSchema.sok_iff S r).mpr hok'
    refine ⟨hsok', fun r0 hr0 => ?_⟩
    exact (invariant_iff hsok' (hinv r0 hr0) (hfitInv _ hsok' r0 hr0)).mp (hinv' r0.translate (List.mem_map_of_mem hr0))

/-- What TypeScript holds a step of a machine without effects to besides the invariants (`Machine.StepOk`: a transition unless the step left
the state as it was, and the precondition of the command, which must agree with whether it changed the state) holds of every step
from a state a run reaches, whatever command of the schema is given. -/
theorem prove_step_sound {m : Machine} {S C : FlatSchema} (ob : Obligations m S C) (sob : StepObligations m S C)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S []) = true)
    (hupdate : ∀ p ∈ m.update, ∃ ty, p.2.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitUpd : ∀ s c, S.sok s → C.sok c → ∀ p ∈ m.update, p.2.fits { state := s, command := c })
    {s : Rec} (hs : PReach m C s) {c s' : Rec} (hc : C.sok c) (hev : evalFields { state := s, command := c } m.update = some s') :
    m.StepOk s s' c false := by
  obtain ⟨hsok, hholds⟩ := prove_sound ob hinv hupdate hfitInv hfitUpd s hs
  have htyped := gammaOf_typed hsok hc
  obtain ⟨r, her, htr⟩ := evalFields_agree htyped m.update hupdate (hfitUpd s c hsok hc)
  rw [her] at hev
  simp only [Option.some.injEq] at hev
  subst hev
  have hinvt : ∀ f ∈ m.translate.invariants, f.eval { state := encFields s, command := [], locals := [] } = some true :=
    fun f hf => by
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hf
      exact (invariant_iff hsok (hinv r0 hr0) (hfitInv _ hsok r0 hr0)).mpr (hholds r0 hr0)
  have hsame : TVal.same (TVal.ofRec (encFields s)) (TVal.ofRec (encFields r)) = TVal.same (Val.obj s).enc (Val.obj r).enc := rfl
  refine ⟨?_, ?_⟩
  · by_cases hdeep : Val.deepEq (.obj s) (.obj r) = true
    · exact Or.inl hdeep
    · right
      intro q hq
      obtain ⟨b, hb, hf⟩ := sob.trans (encFields s) (encFields c) ((FlatSchema.sok_iff S s).mp hsok)
        ((FlatSchema.sok_iff C c).mp hc) hinvt (encFields r) htr q.translate (List.mem_map_of_mem hq)
      rw [hsame] at hb
      have hb' := same_sound _ _ hb
      rw [alike_eq] at hb'
      rcases hf with hf | hf
      · exact absurd (hb'.trans hf) hdeep
      · exact Rule.sound q (transEnv s r) hf
  · intro q hq hl
    have hqt : (q.1, q.2.translate) ∈ m.translate.requires := List.mem_map_of_mem (f := fun p => (p.1, p.2.translate)) hq
    have hl' : lookup (encFields c) m.translate.discriminant = some (TVal.str q.1) := by
      have h1 : lookup (encFields c) m.discriminant = (lookup c m.discriminant).map Val.enc := by
        rw [encFields_eq]; exact lookup_map Val.enc c m.discriminant
      show lookup (encFields c) m.discriminant = _
      rw [h1, hl]; rfl
    obtain ⟨pre, b, hpre, hb, hcase⟩ := sob.requires (encFields s) (encFields c) ((FlatSchema.sok_iff S s).mp hsok)
      ((FlatSchema.sok_iff C c).mp hc) hinvt (encFields r) htr _ hqt hl'
    have hpre' := Rule.sound q.2 { state := s, command := c } hpre
    rw [hsame] at hb
    have hb' := same_sound _ _ hb
    rw [alike_eq] at hb'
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

/-- The commands a step emits at a state a run reaches are commands the command schema allows, so a run that queues them stays
inside what `PReach` covers (it lets any command of the schema be given). The emission is read as the typed fragment reads an
expression (`Expr.ty`, `Expr.fits`), as the update is. -/
theorem prove_emit_sound {m : Machine} {S C : FlatSchema} (ob : Obligations m S C)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S []) = true)
    (hupdate : ∀ p ∈ m.update, ∃ ty, p.2.ty (gammaOf S C) = some ty)
    (hemit : ∃ ty, m.emit.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitUpd : ∀ s c, S.sok s → C.sok c → ∀ p ∈ m.update, p.2.fits { state := s, command := c })
    (hfitEmit : ∀ s c, S.sok s → C.sok c → m.emit.fits { state := s, command := c })
    {s : Rec} (hs : PReach m C s) {c : Rec} (hc : C.sok c) {xs : List Val} {em : List Rec}
    (hts : m.emit.ts { state := s, command := c } = some (.arr xs)) (hem : emittedOf xs = some em) :
    ∀ e ∈ em, C.sok e := by
  obtain ⟨hsok, hholds⟩ := prove_sound ob hinv hupdate hfitInv hfitUpd s hs
  obtain ⟨ty, hty⟩ := hemit
  obtain ⟨v, hv, -, hev⟩ := Expr.agree (gammaOf_typed hsok hc) m.emit hty (hfitEmit s c hsok hc)
  rw [hts] at hv
  have hv' : v = .arr xs := (Option.some.inj hv).symm
  subst hv'
  have henc : (Env.enc { state := s, command := c } : TEnv) = { state := encFields s, command := encFields c, locals := [] } := rfl
  rw [henc] at hev
  have hxs : Val.enc (.arr xs) = .seq (encList xs) := rfl
  rw [hxs] at hev
  have htem := emittedOf_complete xs hem
  have hinvt : ∀ f ∈ m.translate.invariants, f.eval { state := encFields s, command := [], locals := [] } = some true :=
    fun f hf => by
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hf
      exact (invariant_iff hsok (hinv r0 hr0) (hfitInv _ hsok r0 hr0)).mpr (hholds r0 hr0)
  intro e he
  have := ob.emit (encFields s) (encFields c) ((FlatSchema.sok_iff S s).mp hsok) ((FlatSchema.sok_iff C c).mp hc) hinvt
    _ hev _ htem (encFields e) (List.mem_map_of_mem he)
  exact (FlatSchema.sok_iff C e).mpr this

end ChiselTla
