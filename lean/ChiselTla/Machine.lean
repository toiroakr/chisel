import ChiselTla.Core
import ChiselTla.Agree

/-!
# A machine and the states it reaches

`checkMachineTla` asks TLC whether every state the translated machine reaches keeps its invariants. This file proves
that the states TLC reaches are the encodings of the states TypeScript reaches, so that "held" in TLA+ is "held" for the
machine TypeScript runs.

A step writes the next state as one expression per field of the state record; the next state must be a state of the
finite domain (what `TypeOK` checks in TLA+ and the schema parse checks in TypeScript). Commands a step emits, effects
and the budget on the length of a run are the next steps.
-/
namespace ChiselTla

/-! ## What a value is written as tells which value it is -/

mutual
  theorem Val.enc_inj : ∀ (a b : Val), a.enc = b.enc → a = b
    | .obj xs, .obj ys, h => by
      cases xs with
      | nil =>
        cases ys with
        | nil => rfl
        | cons y ys' => simp [Val.enc, TVal.ofRec, encFields] at h
      | cons x xs' =>
        cases ys with
        | nil => simp [Val.enc, TVal.ofRec, encFields] at h
        | cons y ys' =>
          simp only [Val.enc, TVal.ofRec, encFields, TVal.record.injEq] at h
          exact congrArg Val.obj (encFields_inj (x :: xs') (y :: ys') h)
    | .arr xs, .arr ys, h => by
      simp only [Val.enc, TVal.seq.injEq] at h
      exact congrArg Val.arr (encList_inj xs ys h)
    | .bool x, .bool y, h => by simp only [Val.enc, TVal.bool.injEq] at h; rw [h]
    | .int x, .int y, h => by simp only [Val.enc, TVal.int.injEq] at h; rw [h]
    | .tag x, .tag y, h => by simp only [Val.enc, TVal.str.injEq] at h; rw [h]
    | .null, .null, _ => rfl
    | .bool _, .int _, h => by simp [Val.enc] at h
    | .bool _, .tag _, h => by simp [Val.enc] at h
    | .bool _, .null, h => by simp [Val.enc] at h
    | .bool _, .obj os2, h => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .bool _, .arr _, h => by simp [Val.enc] at h
    | .int _, .bool _, h => by simp [Val.enc] at h
    | .int _, .tag _, h => by simp [Val.enc] at h
    | .int _, .null, h => by simp [Val.enc] at h
    | .int _, .obj os2, h => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .int _, .arr _, h => by simp [Val.enc] at h
    | .tag _, .bool _, h => by simp [Val.enc] at h
    | .tag _, .int _, h => by simp [Val.enc] at h
    | .tag _, .null, h => by simp [Val.enc] at h
    | .tag _, .obj os2, h => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .tag _, .arr _, h => by simp [Val.enc] at h
    | .null, .bool _, h => by simp [Val.enc] at h
    | .null, .int _, h => by simp [Val.enc] at h
    | .null, .tag _, h => by simp [Val.enc] at h
    | .null, .obj os2, h => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .null, .arr _, h => by simp [Val.enc] at h
    | .obj os1, .bool _, h => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .obj os1, .int _, h => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .obj os1, .tag _, h => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .obj os1, .null, h => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .obj os1, .arr _, h => by cases os1 <;> simp [Val.enc, TVal.ofRec, encFields] at h
    | .arr _, .bool _, h => by simp [Val.enc] at h
    | .arr _, .int _, h => by simp [Val.enc] at h
    | .arr _, .tag _, h => by simp [Val.enc] at h
    | .arr _, .null, h => by simp [Val.enc] at h
    | .arr _, .obj os2, h => by cases os2 <;> simp [Val.enc, TVal.ofRec, encFields] at h

  theorem encFields_inj : ∀ (xs ys : List (String × Val)), encFields xs = encFields ys → xs = ys
    | [], [], _ => rfl
    | (k, v) :: xs, (k', v') :: ys, h => by
      simp only [encFields, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hk, hv⟩, hr⟩ := h
      rw [hk, Val.enc_inj v v' hv, encFields_inj xs ys hr]
    | [], _ :: _, h => by simp [encFields] at h
    | _ :: _, [], h => by simp [encFields] at h

  theorem encList_inj : ∀ (xs ys : List Val), encList xs = encList ys → xs = ys
    | [], [], _ => rfl
    | v :: xs, v' :: ys, h => by
      simp only [encList, List.cons.injEq] at h
      obtain ⟨hv, hr⟩ := h
      rw [Val.enc_inj v v' hv, encList_inj xs ys hr]
    | [], _ :: _, h => by simp [encList] at h
    | _ :: _, [], h => by simp [encList] at h
end

/-! ## Machines -/

abbrev Rec := List (String × Val)
abbrev TRec := List (String × TVal)

/-- An effect a transition declares: the state it leaves when it succeeds and, when it can fail, the state it leaves then. -/
structure EffDecl where
  after : List (String × Expr)
  failure : Option (List (String × Expr))
  /-- The fields the effect declares it writes (`writes`), where it does. -/
  writes : Option (List String) := none
  /-- Whether the effect is refused when the state changed since the command read it (`ifUnchanged`). -/
  ifUnchanged : Bool := false

structure TEffDecl where
  after : List (String × TExpr)
  failure : Option (List (String × TExpr))
  writes : Option (List String) := none
  ifUnchanged : Bool := false

def EffDecl.translate (d : EffDecl) : TEffDecl where
  after := d.after.map (fun p => (p.1, p.2.translate))
  failure := d.failure.map (fun fl => fl.map (fun p => (p.1, p.2.translate)))
  writes := d.writes
  ifUnchanged := d.ifUnchanged

/-- A machine: its states and commands are finite and listed, and a step writes each field of the next state. -/
structure Machine where
  states : List Rec
  /-- The fields the state schema declares (`Keys` of the interleavings module): every state lists some of them, in this order. -/
  keys : List String
  commands : List Rec
  initial : List Rec
  update : List (String × Expr)
  /-- The fields that may be left out and that a transition carries as the state before holds them: present after exactly where they were
  present before (`state` as the answer, or a field copied from it). Written after the fields of `update`. -/
  carry : List String := []
  /-- The commands a step emits: an array of commands (`commands` in the answer of a transition). -/
  emit : Expr := .term (.lit (.arr []))
  /-- The effects of a transition that declares them instead of a next state (`effects` in its answer). -/
  effects : Option (List EffDecl) := none
  /-- What a transition declares for the commands it names, where it chooses its answer by the tag of the command (`choose` on the
  command's discriminant: a direct state for one command, a list of effects for another, lists of different length): `effects` is
  what it declares for every command not named here. `none` for a command is a transition that answers the next state, as with
  no effects at all. -/
  shapes : List (String × Option (List EffDecl)) := []
  /-- Interleaving certificates can select a plan by the state at Begin as
  well as the command. Sequential execution uses the command alone. -/
  interleaveSelector : Option Expr := none
  /-- Whether the process may die before an effect and after it (`crashes` of the specification). -/
  crashes : Bool := false
  invariants : List Rule
  /-- A property of a step, read of the state before (`before`) and after (`after`); a step that leaves the state as it was
  is not held to it. -/
  transitions : List Rule := []
  /-- The field of a command that names it, and the precondition of each command by that name. -/
  discriminant : String := "type"
  requires : List (String × Rule) := []

structure TMachine where
  states : List TRec
  keys : List String
  commands : List TRec
  initial : List TRec
  update : List (String × TExpr)
  carry : List String
  emit : TExpr
  effects : Option (List TEffDecl)
  shapes : List (String × Option (List TEffDecl))
  interleaveSelector : Option TExpr := none
  crashes : Bool
  invariants : List TForm
  transitions : List TForm
  discriminant : String
  requires : List (String × TForm)

/-- `toTla`: the sets of states and commands are listed, and each field of `Step` is the translated expression. -/
def Machine.translate (m : Machine) : TMachine where
  states := m.states.map encFields
  keys := m.keys
  commands := m.commands.map encFields
  initial := m.initial.map encFields
  update := m.update.map (fun p => (p.1, p.2.translate))
  carry := m.carry
  emit := m.emit.translate
  effects := m.effects.map (fun ds => ds.map EffDecl.translate)
  shapes := m.shapes.map (fun p => (p.1, p.2.map (fun ds => ds.map EffDecl.translate)))
  interleaveSelector := m.interleaveSelector.map Expr.translate
  crashes := m.crashes
  invariants := m.invariants.map Rule.translate
  transitions := m.transitions.map Rule.translate
  discriminant := m.discriminant
  requires := m.requires.map (fun p => (p.1, p.2.translate))

/-- What the transition declares for a command: what `shapes` gives its name, else `effects`. -/
def Machine.effectsFor (m : Machine) (c : Rec) : Option (List EffDecl) :=
  match lookup c m.discriminant with
  | some (.tag k) => (lookup m.shapes k).getD m.effects
  | _ => m.effects

def TMachine.effectsFor (tm : TMachine) (c : TRec) : Option (List TEffDecl) :=
  match lookup c tm.discriminant with
  | some (.str k) => (lookup tm.shapes k).getD tm.effects
  | _ => tm.effects

/-- Whether any command's transition declares effects: `hasEffect` of `src/tla.ts`, which decides whether the module has `Outcomes`,
`stopped` and the `Plans` invariant at all. -/
def Machine.effectful (m : Machine) : Bool := m.effects.isSome || m.shapes.any (fun p => p.2.isSome)

def TMachine.effectful (tm : TMachine) : Bool := tm.effects.isSome || tm.shapes.any (fun p => p.2.isSome)

theorem translate_effectful (m : Machine) : m.translate.effectful = m.effectful := by
  simp [TMachine.effectful, Machine.effectful, Machine.translate, List.any_map, Function.comp_def]

theorem translate_effectsFor (m : Machine) (c : Rec) :
    m.translate.effectsFor (encFields c) = (m.effectsFor c).map (fun ds => ds.map EffDecl.translate) := by
  have hl : lookup (encFields c) m.discriminant = (lookup c m.discriminant).map Val.enc := by
    rw [encFields_eq]; exact lookup_map Val.enc c m.discriminant
  have hs : ∀ k, lookup m.translate.shapes k = (lookup m.shapes k).map (fun sh => sh.map (fun ds => ds.map EffDecl.translate)) :=
    fun k => by
      show lookup (m.shapes.map (fun p => (p.1, p.2.map (fun ds => ds.map EffDecl.translate)))) k = _
      exact lookup_map (fun sh : Option (List EffDecl) => sh.map (fun ds => ds.map EffDecl.translate)) m.shapes k
  show (match lookup (encFields c) m.discriminant with
    | some (.str k) => (lookup m.translate.shapes k).getD m.translate.effects | _ => m.translate.effects) = _
  rw [hl]
  unfold Machine.effectsFor
  rcases hv : lookup c m.discriminant with _ | v
  · rfl
  · cases v with
    | tag k =>
      have e : (Val.tag k).enc = TVal.str k := rfl
      simp only [Option.map_some, e, hs]
      cases hk : lookup m.shapes k <;> first | rfl | simp
    | bool _ => rfl
    | int _ => rfl
    | null => rfl
    | arr _ => rfl
    | obj fs => cases fs <;> rfl

theorem lookup_mem_pair {α : Type} : ∀ (r : List (String × α)) (f : String) (v : α), lookup r f = some v → (f, v) ∈ r
  | [], f, v, h => by simp [lookup] at h
  | (k, w) :: rest, f, v, h => by
    by_cases hk : k = f
    · subst hk; simp [lookup] at h; subst h; simp
    · simp [lookup, hk] at h; exact List.mem_cons_of_mem _ (lookup_mem_pair rest f v h)

/-- With no shapes every command has the effects of the machine. -/
theorem Machine.effectsFor_nil {m : Machine} (h : m.shapes = []) (c : Rec) : m.effectsFor c = m.effects := by
  unfold Machine.effectsFor; split <;> simp [h, lookup]

/-- A machine none of whose commands declares effects has none for any command. -/
theorem Machine.effectsFor_none {m : Machine} (h : m.effectful = false) (c : Rec) : m.effectsFor c = none := by
  simp only [Machine.effectful, Bool.or_eq_false_iff, List.any_eq_false] at h
  have h1 : m.effects = none := by
    cases hh : m.effects with
    | none => rfl
    | some _ => simp [hh] at h
  unfold Machine.effectsFor
  split
  · rename_i k _
    cases hl : lookup m.shapes k with
    | none => simp [h1]
    | some sh =>
      have hm := h.2 _ (lookup_mem_pair _ _ _ hl)
      cases sh with
      | none => rfl
      | some _ => simp at hm
  · exact h1

/-- A command that declares effects makes the machine effectful. -/
theorem Machine.effectful_of_effectsFor {m : Machine} {c : Rec} {ds : List EffDecl} (h : m.effectsFor c = some ds) :
    m.effectful = true := by
  cases hb : m.effectful with
  | true => rfl
  | false => rw [Machine.effectsFor_none hb] at h; simp at h

def evalFields (e : Env) : List (String × Expr) → Option Rec
  | [] => some []
  | (k, x) :: rest =>
    match x.ts e, evalFields e rest with
    | some v, some r => some ((k, v) :: r)
    | _, _ => none

def tevalFields (e : TEnv) : List (String × TExpr) → Option TRec
  | [] => some []
  | (k, x) :: rest =>
    match x.eval e, tevalFields e rest with
    | some v, some r => some ((k, v) :: r)
    | _, _ => none

/-- The fields of `ks` the state holds, with the values it holds them at; a field the state leaves out stays left out. -/
def carried (s : Rec) (ks : List String) : Rec := ks.filterMap (fun k => (s.lookup k).map (fun v => (k, v)))

def tcarried (s : TRec) (ks : List String) : TRec := ks.filterMap (fun k => (s.lookup k).map (fun v => (k, v)))

example : carried [("note", .tag "a")] ["note"] = [("note", .tag "a")] := rfl

example : carried [("phase", .tag "open")] ["note"] = [] := rfl

theorem encFields_append : ∀ (a b : Rec), encFields (a ++ b) = encFields a ++ encFields b
  | [], _ => rfl
  | (k, v) :: rest, b => by simp only [List.cons_append, encFields, encFields_append rest b]

theorem encFields_lookup (k : String) : ∀ (s : Rec), (encFields s).lookup k = (s.lookup k).map Val.enc
  | [] => rfl
  | (k', v') :: rest => by
    by_cases h : k' = k
    · subst h
      simp only [encFields, List.lookup, beq_self_eq_true, Option.map_some]
    · have hne : (k == k') = false := by
        rw [beq_eq_false_iff_ne]; exact fun h' => h h'.symm
      simp only [encFields, List.lookup, hne]
      exact encFields_lookup k rest

theorem encFields_carried (s : Rec) : ∀ (ks : List String), encFields (carried s ks) = tcarried (encFields s) ks
  | [] => rfl
  | k :: ks => by
    have ih := encFields_carried s ks
    simp only [carried, tcarried, List.filterMap_cons] at ih ⊢
    rw [encFields_lookup]
    cases hs : s.lookup k <;> simp [encFields, ih]

/-- The next state of a step: the fields it writes, then the fields it carries. -/
def evalUpd (e : Env) (u : List (String × Expr)) (ks : List String) : Option Rec :=
  (evalFields e u).map (fun r => r ++ carried e.state ks)

def tevalUpd (e : TEnv) (u : List (String × TExpr)) (ks : List String) : Option TRec :=
  (tevalFields e u).map (fun r => r ++ tcarried e.state ks)

/-- The model reads a record by its fields in the order they are written, and a state is taken when it is one of the listed states as a
list. TypeScript parses an answer in the order of the schema and TLA+ compares records by field name, so the two agree with the model
only where the update (and each effect of `Run.lean`) writes the fields in the order some listed state lists them (a state that holds a field that may be left out and one that does not are two layouts, and the update may write either): an update that writes
`{b, a}` for states listed `{a, b}` is a state both reach, which the model does not take. `Machine.Ordered` is the restriction, held
by `Machine.Wf`, so the results below are about machines that write their fields in the order of their schema. A command a transition
emits is read the same way (`Machine.PlanOk` takes it as one of the listed commands by its field list), so an emitted command written in
another order than `m.commands` lists is outside this restriction too: translated and validated, but not covered by the theorems. -/
def Machine.Ordered (m : Machine) : Prop :=
  (∀ s ∈ m.states, ∃ s' ∈ m.states, m.update.map Prod.fst ++ m.carry.filter (fun k => k ∈ s.map Prod.fst) = s'.map Prod.fst) ∧
  (∀ c ds, m.effectsFor c = some ds → ∀ d ∈ ds,
    (∃ s' ∈ m.states, d.after.map Prod.fst = s'.map Prod.fst) ∧
    ∀ fl, d.failure = some fl → ∃ s' ∈ m.states, fl.map Prod.fst = s'.map Prod.fst)

/-- The states TypeScript reaches. -/
inductive Reach (m : Machine) : Rec → Prop
  | init {s : Rec} : s ∈ m.initial → Reach m s
  | step {s c s' : Rec} : Reach m s → c ∈ m.commands → evalUpd { state := s, command := c } m.update m.carry = some s' →
      s' ∈ m.states → Reach m s'

/-- The states TLC reaches. -/
inductive TReach (m : TMachine) : TRec → Prop
  | init {t : TRec} : t ∈ m.initial → TReach m t
  | step {t c t' : TRec} : TReach m t → c ∈ m.commands → tevalUpd { state := t, command := c } m.update m.carry = some t' →
      t' ∈ m.states → TReach m t'

/-- What the schemas promise of a machine: every state and command keeps the kinds the schema names, every field of
the update has a kind, and the initial states are states. -/
structure Machine.Wf (m : Machine) (Γ : Schema) : Prop where
  initial_in : ∀ s ∈ m.initial, s ∈ m.states
  typed : ∀ s ∈ m.states, ∀ c ∈ m.commands, Env.Typed Γ { state := s, command := c }
  update_typed : ∀ p ∈ m.update, ∃ t, p.2.ty Γ = some t
  ordered : m.Ordered
  /-- No linear term of the update leaves the range TLC and a number both hold at a state and a command (`Term.fits`); where one does,
  TLC refuses and the check is `undetermined`, which the correspondence does not speak of. -/
  update_fits : ∀ s ∈ m.states, ∀ c ∈ m.commands, ∀ p ∈ m.update, p.2.fits { state := s, command := c }

theorem Reach.mem {m : Machine} (wf : m.Wf Γ) {s : Rec} (h : Reach m s) : s ∈ m.states := by
  cases h with
  | init hs => exact wf.initial_in s hs
  | step _ _ _ hs' => exact hs'

/-- The fields of a step have the same values on both sides. -/
theorem evalFields_agree {Γ : Schema} {e : Env} (h : e.Typed Γ) :
    ∀ u : List (String × Expr), (∀ p ∈ u, ∃ t, p.2.ty Γ = some t) → (∀ p ∈ u, p.2.fits e) →
      ∃ r, evalFields e u = some r ∧
        tevalFields e.enc (u.map (fun p => (p.1, p.2.translate))) = some (encFields r) := by
  intro u
  induction u with
  | nil => intro _ _; exact ⟨[], rfl, rfl⟩
  | cons p rest ih =>
    intro hall hfit
    obtain ⟨k, x⟩ := p
    obtain ⟨t, ht⟩ := hall (k, x) (List.mem_cons_self ..)
    obtain ⟨v, hv, _, hv'⟩ := Expr.agree h x ht (hfit (k, x) (List.mem_cons_self ..))
    obtain ⟨r, hr, hr'⟩ := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) (fun q hq => hfit q (List.mem_cons_of_mem _ hq))
    exact ⟨(k, v) :: r, by simp [evalFields, hv, hr], by simp [tevalFields, hv', hr', encFields]⟩

/-- The next state of a step, with the fields it carries, has the same values on both sides. -/
theorem evalUpd_agree {Γ : Schema} {e : Env} (h : e.Typed Γ) (u : List (String × Expr)) (ks : List String)
    (hall : ∀ p ∈ u, ∃ t, p.2.ty Γ = some t) (hfit : ∀ p ∈ u, p.2.fits e) :
    ∃ r, evalUpd e u ks = some r ∧ tevalUpd e.enc (u.map (fun p => (p.1, p.2.translate))) ks = some (encFields r) := by
  obtain ⟨r, hr1, hr2⟩ := evalFields_agree h u hall hfit
  refine ⟨r ++ carried e.state ks, by simp [evalUpd, hr1], ?_⟩
  have h1 : tevalUpd e.enc (u.map (fun p => (p.1, p.2.translate))) ks =
      (tevalFields e.enc (u.map (fun p => (p.1, p.2.translate)))).map (fun r => r ++ tcarried e.enc.state ks) := rfl
  rw [h1, hr2]
  show some (encFields r ++ tcarried (encFields e.state) ks) = some (encFields (r ++ carried e.state ks))
  rw [encFields_append, encFields_carried]

/-- Every state TypeScript reaches is written as a state TLC reaches. -/
theorem reach_forward {m : Machine} {Γ : Schema} (wf : m.Wf Γ) {s : Rec} (h : Reach m s) :
    TReach m.translate (encFields s) := by
  induction h with
  | init hs => exact TReach.init (List.mem_map_of_mem hs)
  | @step s c s' hrs hc he hs' ih =>
    obtain ⟨r, hr1, hr2⟩ := evalUpd_agree (wf.typed s (hrs.mem wf) c hc) m.update m.carry wf.update_typed (wf.update_fits s (hrs.mem wf) c hc)
    have hrs' : r = s' := by rw [he] at hr1; exact (Option.some.inj hr1).symm
    subst hrs'
    exact TReach.step ih (List.mem_map_of_mem hc) hr2 (List.mem_map_of_mem hs')

/-- Every state TLC reaches is the writing of a state TypeScript reaches. -/
theorem reach_backward {m : Machine} {Γ : Schema} (wf : m.Wf Γ) {t : TRec}
    (h : TReach m.translate t) : ∃ s, Reach m s ∧ encFields s = t := by
  induction h with
  | init ht =>
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp ht
    exact ⟨s, Reach.init hs, hse⟩
  | @step t c t' hrt hc he ht' ih =>
    obtain ⟨s, hrs, hse⟩ := ih
    obtain ⟨c0, hc0, hce⟩ := List.mem_map.mp hc
    subst hse
    subst hce
    obtain ⟨r, hr1, hr2⟩ := evalUpd_agree (wf.typed s (hrs.mem wf) c0 hc0) m.update m.carry wf.update_typed (wf.update_fits s (hrs.mem wf) c0 hc0)
    have hmt : tevalUpd { state := encFields s, command := encFields c0 } (m.translate).update (m.translate).carry = some (encFields r) := hr2
    rw [hmt] at he
    have htr : encFields r = t' := Option.some.inj he
    subst htr
    obtain ⟨s3, hs3, hs3e⟩ := List.mem_map.mp ht'
    have : s3 = r := encFields_inj s3 r hs3e
    subst this
    exact ⟨s3, Reach.step hrs hc0 hr1 hs3, rfl⟩

/-- The states TLC reaches are exactly the writings of the states TypeScript reaches. -/
theorem reach_iff {m : Machine} {Γ : Schema} (wf : m.Wf Γ) (s : Rec) :
    Reach m s ↔ TReach m.translate (encFields s) := by
  constructor
  · exact reach_forward wf
  · intro h
    obtain ⟨s', hs', hse⟩ := reach_backward wf h
    have : s' = s := encFields_inj s' s hse
    subst this
    exact hs'

/-- The headline: TLC finds every invariant kept at every state it reaches exactly when the machine TypeScript runs keeps
them at every state it reaches. -/
theorem held_iff {m : Machine} {Γ Γs : Schema} (wf : m.Wf Γ)
    (hs : ∀ s ∈ m.states, Env.Typed Γs { state := s, command := [] }) (hinv : ∀ r ∈ m.invariants, r.ok Γs = true)
    (hfit : ∀ s ∈ m.states, ∀ r ∈ m.invariants, r.fits { state := s, command := [] }) :
    (∀ t, TReach m.translate t → ∀ f ∈ m.translate.invariants, f.eval { state := t, command := [] } = some true) ↔
    (∀ s, Reach m s → ∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true) := by
  constructor
  · intro h s hrs r hr
    have h1 := h _ (reach_forward wf hrs) r.translate (List.mem_map_of_mem hr)
    have h2 := Rule.agree (hs s (hrs.mem wf)) r (hinv r hr) (hfit s (hrs.mem wf) r hr)
    have h3 : (r.translate.eval (Env.enc { state := s, command := [] })) = some true := h1
    rw [h2] at h3
    exact Option.some.inj h3
  · intro h t ht f hf
    obtain ⟨s, hrs, hse⟩ := reach_backward wf ht
    subst hse
    obtain ⟨r, hr, hfr⟩ := List.mem_map.mp hf
    subst hfr
    have h2 := Rule.agree (hs s (hrs.mem wf)) r (hinv r hr) (hfit s (hrs.mem wf) r hr)
    have : r.translate.eval { state := encFields s, command := [] } = some (r.ts { state := s, command := [] }) := h2
    rw [this, h s hrs r hr]

end ChiselTla
