import ChiselTla.Run

/-!
# Copies of a machine sharing one state

`checkInterleavingsTla` runs copies of a machine as processes that share one state. Each copy runs one command: it reads the
state, and then performs the effects that command declared one step at a time, so that the steps of the copies interleave. This
file states what TypeScript does (`checkInterleavings` in `src/interleave.ts`) and what the translated module does (`Begin`, `Run`
and `Next` in `interleavingsToTla`) and proves that their finite executions correspond, with the same choices and related configurations at every step.

What is modelled: a copy that has not started (`idle`), one running its effects (`running`, with the effect it is at, the state
its last step saw and the version of the state when it read it), and one that has `finished` or been `refused` (an effect that
declares `ifUnchanged` found the state changed since the copy read it). An effect writes the fields it declares (`writes`) or, if
it declares none, the fields whose value differs from what the copy saw last, and a write that changes a field makes a new version. A declared `writes` counts as a write of each field it names even when the
value is the one the field holds, so it makes a new version too (`wrote`).

A copy keeps a queue of the commands it still has to run (`queue`): it starts with its own command, a command it runs puts the
commands it emits at the end of the queue (when it has finished its effects, if it declared any), and a copy that is refused drops
its queue. It runs at most `maxCommands` commands (`started`): a copy that has a command to run and has already started that many
is what `checkInterleavings` reports as incomplete and the module reports as `Budget` broken. `QueueOK` is the check that every
command in a queue is one of the machine's commands, as `checkInterleavings` parses what a command emits. The statements below take
`Budget`, `QueueOK` and the others as what TLC found held of every configuration it reached, as `Run.lean` does for one run. The
states the schemas allow list some of the fields of the schema (`Machine.keys`), in its order: a field that may be left out is not listed where a state leaves it out. An emitted value that is not a record leaves the answer of
the command undefined in the model (`temittedOf`), where the module leaves it in the queue for `QueueOK` to refuse.
-/
namespace ChiselTla

open scoped List

/-! ## What a command answers -/

/-- An effect once its state is worked out: the state it leaves, the fields it declares it writes and whether it is refused when
the state changed since the copy read it. -/
structure IEff where
  state : Rec
  writes : Option (List String)
  ifUnchanged : Bool

structure TIEff where
  state : TRec
  writes : Option (List String)
  ifUnchanged : Bool

def IEff.enc (e : IEff) : TIEff := ⟨encFields e.state, e.writes, e.ifUnchanged⟩

/-- The answer of a command: the next state, or the effects to perform one by one; and the commands it emits. -/
inductive IAns
  | now (state : Rec) (emits : List Rec)
  | plan (effects : List IEff) (emits : List Rec)

inductive TIAns
  | now (state : TRec) (emits : List TRec)
  | plan (effects : List TIEff) (emits : List TRec)

def IAns.enc : IAns → TIAns
  | .now s e => .now (encFields s) (e.map encFields)
  | .plan es e => .plan (es.map IEff.enc) (e.map encFields)

def ieffsOf : List EffDecl → List (Rec × Option Rec) → List IEff
  | d :: ds, r :: rs => ⟨r.1, d.writes, d.ifUnchanged⟩ :: ieffsOf ds rs
  | _, _ => []

def tieffsOf : List TEffDecl → List (TRec × Option TRec) → List TIEff
  | d :: ds, r :: rs => ⟨r.1, d.writes, d.ifUnchanged⟩ :: tieffsOf ds rs
  | _, _ => []

theorem ieffsOf_enc : ∀ (ds : List EffDecl) (rs : List (Rec × Option Rec)),
    (ieffsOf ds rs).map IEff.enc = tieffsOf (ds.map EffDecl.translate) (rs.map encPair) := by
  intro ds
  induction ds with
  | nil => intro rs; cases rs <;> rfl
  | cons d ds ih =>
    intro rs
    cases rs with
    | nil => rfl
    | cons r rs =>
      simp only [ieffsOf, tieffsOf, List.map, IEff.enc, EffDecl.translate, encPair, List.cons.injEq, true_and]
      exact ih rs

/-- What a command answers in a state, as `Step(s, c)` of the module is read by `Begin`. -/
def Machine.iansFor (m : Machine) (s c key : Rec) : Option IAns :=
  match m.effectsFor key with
  | none =>
    match evalUpd { state := s, command := c } m.update m.carry, m.emit.ts { state := s, command := c } with
    | some s', some (.arr xs) => (emittedOf xs).map (fun em => .now s' em)
    | _, _ => none
  | some ds =>
    match evalEffs { state := s, command := c } ds, m.emit.ts { state := s, command := c } with
    | some rs, some (.arr xs) => (emittedOf xs).map (fun em => .plan (ieffsOf ds rs) em)
    | _, _ => none

def TMachine.tiansFor (tm : TMachine) (t c key : TRec) : Option TIAns :=
  match tm.effectsFor key with
  | none =>
    match tevalUpd { state := t, command := c } tm.update tm.carry, tm.emit.eval { state := t, command := c } with
    | some t', some (.seq xs) => (temittedOf xs).map (fun em => .now t' em)
    | _, _ => none
  | some ds =>
    match tevalEffs { state := t, command := c } ds, tm.emit.eval { state := t, command := c } with
    | some rs, some (.seq xs) => (temittedOf xs).map (fun em => .plan (tieffsOf ds rs) em)
    | _, _ => none

/-- Only the plan lookup uses the selected tag. The update, effects and
emissions still evaluate against the original command. -/
def Machine.planKey (m : Machine) (s c : Rec) : Option Rec :=
  match m.interleaveSelector with
  | none => some c
  | some x =>
    match x.ts { state := s, command := c } with
    | some (.tag k) => some [(m.discriminant, .tag k)]
    | _ => none

def TMachine.planKey (tm : TMachine) (t c : TRec) : Option TRec :=
  match tm.interleaveSelector with
  | none => some c
  | some x =>
    match x.eval { state := t, command := c } with
    | some (.str k) => some [(tm.discriminant, .str k)]
    | _ => none

def Machine.ians (m : Machine) (s c : Rec) : Option IAns :=
  (m.planKey s c).bind (m.iansFor s c)

def TMachine.tians (tm : TMachine) (t c : TRec) : Option TIAns :=
  (tm.planKey t c).bind (tm.tiansFor t c)

private theorem planKey_sound {m : Machine} {s c : Rec} {tk : TRec}
    (h : m.translate.planKey (encFields s) (encFields c) = some tk) :
    ∃ key, m.planKey s c = some key ∧ encFields key = tk := by
  have tr : m.translate.interleaveSelector = m.interleaveSelector.map Expr.translate := rfl
  cases hx : m.interleaveSelector with
  | none =>
    simp [TMachine.planKey, tr, hx] at h
    exact ⟨c, by simp [Machine.planKey, hx], h⟩
  | some x =>
    simp only [TMachine.planKey, tr, hx, Option.map] at h
    split at h
    next k he =>
      obtain ⟨v, hv, eq⟩ := x.sound { state := s, command := c } he
      have hvk := Val.enc_inj v (.tag k) eq
      subst v
      cases h
      exact ⟨[(m.discriminant, .tag k)], by simp [Machine.planKey, hx, hv], rfl⟩
    next => contradiction

/-- The commands an answer emits are as many on both sides. -/
theorem emit_sound {m : Machine} {s c : Rec} {xs : List TVal}
    (h : m.emit.translate.eval { state := encFields s, command := encFields c } = some (.seq xs)) :
    ∃ ys, m.emit.ts { state := s, command := c } = some (.arr ys) ∧ xs = encList ys := by
  obtain ⟨v, hv, hvw⟩ := Expr.sound m.emit { state := s, command := c } h
  cases v with
  | arr ys =>
    simp only [Val.enc, TVal.seq.injEq] at hvw
    exact ⟨ys, hv, hvw.symm⟩
  | bool _ => simp [Val.enc] at hvw
  | int _ => simp [Val.enc] at hvw
  | tag _ => simp [Val.enc] at hvw
  | null => simp [Val.enc] at hvw
  | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> simp [h'] at hvw

/-- Where TLA+ defines the answer of a command, TypeScript computes the same answer. -/
theorem tians_sound {m : Machine} {s c : Rec} {ta : TIAns}
    (h : m.translate.tians (encFields s) (encFields c) = some ta) :
    ∃ a, m.ians s c = some a ∧ a.enc = ta := by
  obtain ⟨tk, selected, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨key, source, rfl⟩ := planKey_sound selected
  simp only [Machine.ians, source, Option.bind_some]
  have hef' := translate_effectsFor m key
  have hemit : m.translate.emit = m.emit.translate := rfl
  have hupd : m.translate.update = m.update.map (fun p => (p.1, p.2.translate)) := rfl
  have hcar : m.translate.carry = m.carry := rfl
  simp only [TMachine.tiansFor, hef', hemit, hupd, hcar] at h
  cases hef : m.effectsFor key with
  | none =>
    simp only [hef, Option.map] at h
    cases hu : tevalUpd { state := encFields s, command := encFields c } (m.update.map (fun p => (p.1, p.2.translate))) m.carry with
    | none => simp [hu] at h
    | some tu =>
      cases he : m.emit.translate.eval { state := encFields s, command := encFields c } with
      | none => simp [hu, he] at h
      | some w =>
        cases w with
        | seq xs =>
          simp only [hu, he, Option.some.injEq] at h
          obtain ⟨r, hr1, hr2⟩ := tevalUpd_sound (e := { state := s, command := c }) m.update m.carry hu
          obtain ⟨ys, hys, hxs⟩ := emit_sound (m := m) he
          subst hxs
          obtain ⟨tem, htem, hte⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨em, hem, hem'⟩ := emittedOf_sound ys htem
          refine ⟨.now r em, by simp [Machine.iansFor, hef, hr1, hys, hem], ?_⟩
          rw [← hte]
          simp [IAns.enc, hr2, hem']
        | bool _ => simp [hu, he] at h
        | int _ => simp [hu, he] at h
        | str _ => simp [hu, he] at h
        | null => simp [hu, he] at h
        | emptyObject => simp [hu, he] at h
        | record _ => simp [hu, he] at h
  | some ds =>
    simp only [hef, Option.map] at h
    cases hf : tevalEffs { state := encFields s, command := encFields c } (ds.map EffDecl.translate) with
    | none => simp [hf] at h
    | some tr =>
      cases he : m.emit.translate.eval { state := encFields s, command := encFields c } with
      | none => simp [hf, he] at h
      | some w =>
        cases w with
        | seq xs =>
          simp only [hf, he, Option.some.injEq] at h
          obtain ⟨rs, hrs1, hrs2⟩ := tevalEffs_sound (e := { state := s, command := c }) ds hf
          obtain ⟨ys, hys, hxs⟩ := emit_sound (m := m) he
          subst hxs
          obtain ⟨tem, htem, hte⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨em, hem, hem'⟩ := emittedOf_sound ys htem
          refine ⟨.plan (ieffsOf ds rs) em, by simp [Machine.iansFor, hef, hrs1, hys, hem], ?_⟩
          rw [← hte, ← hrs2]
          simp [IAns.enc, ieffsOf_enc, hem']
        | bool _ => simp [hf, he] at h
        | int _ => simp [hf, he] at h
        | str _ => simp [hf, he] at h
        | null => simp [hf, he] at h
        | emptyObject => simp [hf, he] at h
        | record _ => simp [hf, he] at h

/-! ## Writing an effect onto the shared state

An effect writes onto the state as it is now, not onto the state its command read, so a write by another copy in between is kept
unless the effect writes the same field. It writes the fields it declares (`writes`) or, if it declares none, the fields whose
value differs between what the command saw last and the state the effect leaves. A field may be left out of a state (an optional
field): it differs from a field that is there, and a write that leaves it out removes it, and one that leaves it in adds it to a state
that does not have it. The fields of the schema, `ks` (`Keys` of the module), are what a write ranges over, and the state it leaves lists
those it holds in that order. -/

/-- Whether an effect writes the field `k`. -/
def fieldChanged (seen after : Rec) (writes : Option (List String)) (k : String) : Bool :=
  match writes with
  | some ws => ws.contains k
  | none =>
    match lookup seen k, lookup after k with
    | some a, some b => !b.deepEq a
    | none, none => false
    | _, _ => true

/-- The state after the effect wrote the fields it changes onto the state `now`: of each field of the schema `ks`, in their order, the
value the effect leaves where it writes the field (nothing where it leaves the field out) and the value `now` holds otherwise. -/
def patched (ks : List String) (now seen after : Rec) (writes : Option (List String)) : Rec :=
  ks.filterMap (fun k => ((if fieldChanged seen after writes k then lookup after k else lookup now k).map (fun v => (k, v))))

/-- Whether the write changes any field: the version of the state is then a new one. -/
def wrote (ks : List String) (seen after : Rec) (writes : Option (List String)) : Bool :=
  ks.any (fieldChanged seen after writes)

/-- `Changed(p, e, k)` of the module: a field that is there in one of the two states only is changed. -/
def tchanged (seen after : TRec) (writes : Option (List String)) (k : String) : Option Bool :=
  match writes with
  | some ws => some (ws.contains k)
  | none =>
    match lookup after k, lookup seen k with
    | some a, some b => (TVal.same a b).map (!·)
    | none, none => some false
    | _, _ => some true

/-- `Patched(p, e)` of the module: `[k \in {j \in Keys: …} |-> …]`, the fields of `Keys` in their order. -/
def tpatched (seen after : TRec) (writes : Option (List String)) (now : TRec) : List String → Option TRec
  | [] => some []
  | k :: rest =>
    match tchanged seen after writes k, tpatched seen after writes now rest with
    | some c, some r => some (((if c then lookup after k else lookup now k).map (fun v => (k, v))).toList ++ r)
    | _, _ => none

/-- `Wrote(p, e)` of the module: `\E k \in Keys: Changed(p, e, k)`. -/
def twrote (seen after : TRec) (writes : Option (List String)) : List String → Option Bool
  | [] => some false
  | k :: rest =>
    match tchanged seen after writes k, twrote seen after writes rest with
    | some a, some b => some (a || b)
    | _, _ => none

/-! ### What the module computes of a write is what TypeScript computes -/

/-- Where both states hold a field, TLA+ can compare what they hold there (what TLC refuses otherwise). -/
def Comparable (seen after : Rec) : Prop :=
  ∀ k a b, lookup seen k = some a → lookup after k = some b → (TVal.same b.enc a.enc).isSome = true

theorem tchanged_enc (seen after : Rec) (ws : Option (List String)) (k : String) (hc : Comparable seen after) :
    tchanged (encFields seen) (encFields after) ws k = some (fieldChanged seen after ws k) := by
  cases ws with
  | some l => simp [tchanged, fieldChanged]
  | none =>
    cases hb : lookup after k with
    | none => cases ha : lookup seen k <;> simp [tchanged, fieldChanged, lookup_encFields, ha, hb]
    | some b =>
      cases ha : lookup seen k with
      | none => simp [tchanged, fieldChanged, lookup_encFields, ha, hb]
      | some a =>
        have hcb := hc k a b ha hb
        cases hs : TVal.same b.enc a.enc with
        | none => simp [hs] at hcb
        | some r =>
          have hr := same_sound b a hs
          rw [alike_eq] at hr
          simp [tchanged, fieldChanged, lookup_encFields, ha, hb, hs, hr]

theorem tpatched_enc (seen after : Rec) (ws : Option (List String)) (hc : Comparable seen after) (now : Rec) :
    ∀ ks : List String, tpatched (encFields seen) (encFields after) ws (encFields now) ks = some (encFields (patched ks now seen after ws)) ∧
      twrote (encFields seen) (encFields after) ws ks = some (wrote ks seen after ws) := by
  intro ks
  induction ks with
  | nil => exact ⟨rfl, rfl⟩
  | cons k rest ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hc1 := tchanged_enc seen after ws k hc
    have hpe : patched (k :: rest) now seen after ws =
        ((if fieldChanged seen after ws k then lookup after k else lookup now k).map (fun v => (k, v))).toList ++ patched rest now seen after ws := by
      unfold patched
      rw [List.filterMap_cons]
      cases (if fieldChanged seen after ws k then lookup after k else lookup now k) <;> rfl
    have hwe : wrote (k :: rest) seen after ws = (fieldChanged seen after ws k || wrote rest seen after ws) := by
      simp [wrote]
    constructor
    · rw [hpe]
      simp only [tpatched, hc1, ih1]
      cases hf : fieldChanged seen after ws k
      · cases hn : lookup now k <;> simp [hf, hn, lookup_encFields, encFields]
      · cases ha : lookup after k <;> simp [hf, ha, lookup_encFields, encFields]
    · simp only [twrote, hc1, ih2, hwe]

/-! ### States of one machine: what the schemas promise, as far as a write needs it -/

/-- The states of the machine list some of the fields of the schema `keys`, each named once, in the order of `keys` (a field that may be
left out is not listed where a state leaves it out); where two of them hold a field, a value that is `deepEqual` to the other is the other
(a field is not written two ways), and TLA+ can compare them. A state holds a field at least (TLC cannot compare the empty record, which
it reads as the empty set, with one that has a field; a state schema whose fields are all optional is outside this hypothesis). -/
def Machine.Regular (m : Machine) : Prop :=
  m.keys.Nodup ∧ (∀ s ∈ m.states, s ≠ [] ∧ s.map Prod.fst <+ m.keys) ∧ ∀ s ∈ m.states, ∀ s' ∈ m.states, ∀ k a b, lookup s k = some a → lookup s' k = some b →
      (Val.deepEq b a = true → b = a) ∧ (TVal.same b.enc a.enc).isSome = true

theorem Machine.Regular.sub {m : Machine} (h : m.Regular) {s : Rec} (hs : s ∈ m.states) : s.map Prod.fst <+ m.keys := (h.2.1 s hs).2

theorem Machine.Regular.ne_nil {m : Machine} (h : m.Regular) {s : Rec} (hs : s ∈ m.states) : s ≠ [] := (h.2.1 s hs).1

theorem Machine.Regular.nodup {m : Machine} (h : m.Regular) {s : Rec} (hs : s ∈ m.states) : (s.map Prod.fst).Nodup :=
  h.1.sublist (h.sub hs)

theorem Machine.Regular.agree {m : Machine} (h : m.Regular) {s s' : Rec} (hs : s ∈ m.states) (hs' : s' ∈ m.states) :
    ∀ k a b, lookup s k = some a → lookup s' k = some b →
      (Val.deepEq b a = true → b = a) ∧ (TVal.same b.enc a.enc).isSome = true := h.2.2 s hs s' hs'

theorem lookup_cons_self {α : Type} (k : String) (v : α) (rest : List (String × α)) : lookup ((k, v) :: rest) k = some v := by
  simp [lookup]

theorem lookup_cons_ne {α : Type} (k k' : String) (v : α) (rest : List (String × α)) (h : k' ≠ k) :
    lookup ((k, v) :: rest) k' = lookup rest k' := by
  simp [lookup, Ne.symm h]

theorem lookup_isSome_of_mem {α : Type} : ∀ (r : List (String × α)) (k : String), k ∈ r.map Prod.fst → (lookup r k).isSome = true := by
  intro r k
  induction r with
  | nil => simp
  | cons kv rest ih =>
    obtain ⟨k', v⟩ := kv
    intro h
    by_cases hk : k' = k
    · subst hk; simp [lookup]
    · have h' : k ∈ rest.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hk
        · exact h
      simp [lookup, hk, ih h']

theorem lookup_some_mem {α : Type} : ∀ (r : List (String × α)) (k : String) (a : α), lookup r k = some a → k ∈ r.map Prod.fst := by
  intro r k a
  induction r with
  | nil => simp [lookup]
  | cons kv rest ih =>
    obtain ⟨k', v⟩ := kv
    intro h
    by_cases hk : k' = k
    · subst hk; simp
    · simp only [lookup, hk, if_false] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_none_of_not_mem {α : Type} : ∀ (r : List (String × α)) (k : String), k ∉ r.map Prod.fst → lookup r k = none := by
  intro r k
  induction r with
  | nil => intro _; rfl
  | cons kv rest ih =>
    obtain ⟨k', v⟩ := kv
    intro h
    have hk : k' ≠ k := fun e => h (by simp [e])
    have h' : k ∉ rest.map Prod.fst := fun e => h (List.mem_cons_of_mem _ e)
    simp [lookup, hk, ih h']

theorem mem_iff_isSome {α : Type} (r : List (String × α)) (k : String) : k ∈ r.map Prod.fst ↔ (lookup r k).isSome = true := by
  constructor
  · exact lookup_isSome_of_mem r k
  · intro h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
    exact lookup_some_mem r k a ha

theorem filterMap_congr' {α β : Type} (f g : α → Option β) : ∀ l : List α, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    simp only [List.filterMap_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem lookup_cons_of_ne {α : Type} (k : String) (v : α) (rest : List (String × α)) (ks : List String) (h : ∀ k' ∈ ks, k' ≠ k) :
    ∀ k' ∈ ks, lookup ((k, v) :: rest) k' = lookup rest k' := fun k' hk' => lookup_cons_ne k k' v rest (h k' hk')

/-- A list of fields in the order of the schema is what the fields of the schema it holds are, in that order. -/
theorem filterMap_lookup : ∀ (ks : List String), ks.Nodup → ∀ l : Rec, l.map Prod.fst <+ ks →
    ks.filterMap (fun k => (lookup l k).map (fun v => (k, v))) = l := by
  intro ks
  induction ks with
  | nil =>
    intro _ l hl
    cases l with
    | nil => rfl
    | cons x xs => simp at hl
  | cons a ks ih =>
    intro hnd l hl
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    cases l with
    | nil =>
      simp only [List.filterMap_cons, lookup, Option.map]
      rw [filterMap_congr' _ (fun _ => none) ks (fun k _ => rfl)]
      simp
    | cons x xs =>
      obtain ⟨k, v⟩ := x
      simp only [List.map_cons] at hl
      rcases List.sublist_cons_iff.mp hl with h | ⟨r, hr, hsub⟩
      · have hka : k ∈ ks := h.subset (List.mem_cons_self ..)
        have hne : k ≠ a := fun e => hna (e ▸ hka)
        have hxs : xs.map Prod.fst <+ ks := (List.sublist_cons_self k _).trans h
        have hnone : lookup ((k, v) :: xs) a = none := by
          rw [lookup_cons_ne _ _ _ _ (Ne.symm hne)]
          apply lookup_none_of_not_mem
          intro hm
          exact hna (hxs.subset hm)
        simp only [List.filterMap_cons, hnone, Option.map]
        exact ih hnd' ((k, v) :: xs) h
      · obtain ⟨rfl, hrx⟩ := List.cons.inj hr
        have hxs : xs.map Prod.fst <+ ks := hrx ▸ hsub
        simp only [List.filterMap_cons, lookup_cons_self, Option.map]
        congr 1
        exact (filterMap_congr' (fun k' => (lookup ((k, v) :: xs) k').map (fun v => (k', v))) (fun k' => (lookup xs k').map (fun v => (k', v))) ks
          (fun k' hk' => by
            have : k' ≠ k := fun e => hna (e ▸ hk')
            rw [lookup_cons_ne _ _ _ _ this])).trans (ih hnd' xs hxs)

/-- An effect that leaves a state, written over the state it came from, leaves that state (where what is `deepEqual` is equal). -/
theorem patched_now (ks : List String) (hks : ks.Nodup) (r r' : Rec) (hr : r.map Prod.fst <+ ks) (hr' : r'.map Prod.fst <+ ks)
    (hreg : ∀ k a b, lookup r k = some a → lookup r' k = some b → Val.deepEq b a = true → b = a) :
    patched ks r r r' none = r' := by
  unfold patched
  rw [filterMap_congr' _ (fun k => (lookup r' k).map (fun v => (k, v))) ks ?_]
  · exact filterMap_lookup ks hks r' hr'
  · intro k _
    unfold fieldChanged
    cases ha : lookup r k with
    | none => cases hb : lookup r' k <;> simp [ha, hb]
    | some a =>
      cases hb : lookup r' k with
      | none => simp [ha, hb]
      | some b =>
        by_cases hd : Val.deepEq b a = true
        · simp [ha, hb, hd, hreg k a b ha hb hd]
        · simp [ha, hb, hd]

theorem fieldsIn_iff (ys : Rec) : ∀ xs : Rec, (xs.map Prod.fst).Nodup →
    (fieldsIn xs ys = true ↔ ∀ k v, lookup xs k = some v → ∃ w, lookup ys k = some w ∧ Val.deepEq v w = true) := by
  intro xs
  induction xs with
  | nil => intro _; simp [fieldsIn, lookup]
  | cons kv rest ih =>
    intro hn
    obtain ⟨k, v⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at hn
    have hne : ∀ kv ∈ rest, kv.1 ≠ k := fun kv hkv h => hn.1 (List.mem_map.mpr ⟨kv, hkv, h⟩)
    constructor
    · intro h k' v' hl
      simp only [fieldsIn, Bool.and_eq_true] at h
      by_cases hk : k = k'
      · subst hk
        rw [lookup_cons_self] at hl
        obtain rfl := Option.some.inj hl
        cases hy : lookup ys k with
        | none => simp [hy] at h
        | some w => simp only [hy] at h; exact ⟨w, rfl, h.1⟩
      · rw [lookup_cons_ne _ _ _ _ (Ne.symm hk)] at hl
        exact (ih hn.2).mp h.2 k' v' hl
    · intro h
      simp only [fieldsIn, Bool.and_eq_true]
      have hhead := h k v (lookup_cons_self _ _ _)
      obtain ⟨w, hw, hd⟩ := hhead
      refine ⟨by simp [hw, hd], (ih hn.2).mpr ?_⟩
      intro k' v' hl
      have hk' : k' ≠ k := fun e => hn.1 (e ▸ lookup_some_mem rest k' v' hl)
      exact h k' v' (by rw [lookup_cons_ne _ _ _ _ hk']; exact hl)

/-- Two records are `deepEqual` exactly when they hold the same fields and what the two hold of each is `deepEqual`. -/
theorem deepEq_obj_iff (r r' : Rec) (hn : (r.map Prod.fst).Nodup) (hn' : (r'.map Prod.fst).Nodup) :
    Val.deepEq (.obj r') (.obj r) = true ↔
      ∀ k, (lookup r' k).isSome = (lookup r k).isSome ∧ ∀ a b, lookup r k = some a → lookup r' k = some b → Val.deepEq b a = true := by
  have hlen : ∀ {x y : Rec}, (x.map Prod.fst).Nodup → (∀ k, (lookup x k).isSome = true → (lookup y k).isSome = true) →
      x.length ≤ y.length := by
    intro x y hx h
    have hs : x.map Prod.fst ⊆ y.map Prod.fst := fun k hk =>
      (mem_iff_isSome y k).mpr (h k ((mem_iff_isSome x k).mp hk))
    simpa using hx.length_le_of_subset hs
  simp only [Val.deepEq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hl, hf⟩ k
    have hf' := (fieldsIn_iff r r' hn').mp hf
    have hdom : ∀ k, (lookup r' k).isSome = true → (lookup r k).isSome = true := by
      intro k hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
      obtain ⟨w, hw, _⟩ := hf' k v hv
      simp [hw]
    refine ⟨?_, ?_⟩
    · cases hb : lookup r' k with
      | some v => simp [hdom k (by simp [hb])]
      | none =>
        cases ha : lookup r k with
        | none => rfl
        | some a =>
          exfalso
          have hkm : k ∈ r.map Prod.fst := lookup_some_mem r k a ha
          have hknm : k ∉ r'.map Prod.fst := fun e => by
            have := lookup_isSome_of_mem r' k e
            rw [hb] at this; simp at this
          have hnd : (k :: r'.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hknm, hn'⟩
          have hs : (k :: r'.map Prod.fst) ⊆ r.map Prod.fst := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hkm
            · exact (mem_iff_isSome r x).mpr (hdom x ((mem_iff_isSome r' x).mp hx))
          have := hnd.length_le_of_subset hs
          simp at this
          omega
    · intro a b ha hb
      obtain ⟨w, hw, hd⟩ := hf' k b hb
      rw [ha] at hw
      obtain rfl := Option.some.inj hw
      exact hd
  · intro h
    refine ⟨?_, (fieldsIn_iff r r' hn').mpr ?_⟩
    · apply Nat.le_antisymm
      · exact hlen hn' (fun k hk => by rw [← (h k).1]; exact hk)
      · exact hlen hn (fun k hk => by rw [(h k).1]; exact hk)
    · intro k v hv
      have hiso := (h k).1
      rw [hv] at hiso
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (by simpa using hiso.symm : (lookup r k).isSome = true)
      exact ⟨w, hw, (h k).2 w v hw hv⟩

/-- Of two states whose fields are listed in the order of the schema, `deepEqual` holds exactly when no field changed. -/
theorem deepEq_wrote (ks : List String) (r r' : Rec) (hn : (r.map Prod.fst).Nodup) (hn' : (r'.map Prod.fst).Nodup)
    (hr : r.map Prod.fst <+ ks) (hr' : r'.map Prod.fst <+ ks) :
    Val.deepEq (.obj r') (.obj r) = !(wrote ks r r' none) := by
  have key : ∀ k, fieldChanged r r' none k = false ↔
      ((lookup r' k).isSome = (lookup r k).isSome ∧ ∀ a b, lookup r k = some a → lookup r' k = some b → Val.deepEq b a = true) := by
    intro k
    unfold fieldChanged
    cases ha : lookup r k with
    | none => cases hb : lookup r' k <;> simp [ha, hb]
    | some a =>
      cases hb : lookup r' k with
      | none => simp [ha, hb]
      | some b => simp [ha, hb]
  have hfalse : wrote ks r r' none = false ↔ ∀ k, ((lookup r' k).isSome = (lookup r k).isSome ∧
      ∀ a b, lookup r k = some a → lookup r' k = some b → Val.deepEq b a = true) := by
    unfold wrote
    rw [List.any_eq_false]
    constructor
    · intro h k
      by_cases hk : k ∈ ks
      · exact (key k).mp (by simpa using h k hk)
      · have h1 : lookup r k = none := lookup_none_of_not_mem r k (fun e => hk (hr.subset e))
        have h2 : lookup r' k = none := lookup_none_of_not_mem r' k (fun e => hk (hr'.subset e))
        simp [h1, h2]
    · intro h k _
      simpa using (key k).mpr (h k)
  cases hw : wrote ks r r' none
  · have := (deepEq_obj_iff r r' hn hn').mpr (hfalse.mp hw)
    simp [this]
  · have : ¬ Val.deepEq (.obj r') (.obj r) = true := fun hd => by
      have := hfalse.mpr ((deepEq_obj_iff r r' hn hn').mp hd)
      rw [hw] at this; simp at this
    simpa using this

/-! ## TypeScript: copies running to the end of their effects -/

/-- A copy: it has a queue of commands to run and has started `started` commands (`idle`), runs the effect `pc` of its plan (having
last seen the state `seen`, read the state when it was at version `readVersion`, and the commands the command it runs emitted, to be
put after the queue when the plan is done), has finished, or was refused. -/
inductive SCopy
  | idle (queue : List Rec) (started : Nat)
  | running (plan : List IEff) (pc : Nat) (seen : Rec) (readVersion : Nat) (emits : List Rec) (queue : List Rec) (started : Nat)
  | finished
  | refused

/-- What a copy becomes once its queue is `q` and it has started `n` commands: finished when there is nothing to run. -/
def SCopy.after : List Rec → Nat → SCopy
  | [], _ => .finished
  | c :: q, n => .idle (c :: q) n

/-- Every field an effect declares it writes is a field of the state schema, whether the state holds it or not (`fieldNames` of
`checkInterleavings`): it fails at the command's entry otherwise (reported as `broken`) (`Effect … writes …, which the state does not have`), so no
configuration follows. -/
def WritesKnown (ks : List String) (x : IEff) : Prop :=
  ∀ ws, x.writes = some ws → ∀ k ∈ ws, k ∈ ks

/-- The five branches of Begin and Run. The copy index distinguishes identical commands. -/
inductive IAction where
  | now | empty | start | refuse | write
  deriving DecidableEq

structure SCfg where
  state : Rec
  version : Nat
  copies : List SCopy
  previous : Rec

/-- One scheduler choice and the configuration immediately before it. The head is the most recent choice.
The final configuration is the separate result of the run, including for the empty history. -/
structure IFrame (α : Type) where
  copy : Nat
  action : IAction
  before : α

/-- The configurations `checkInterleavings` reaches: the shared state, its version, the copies, and the state before the last write
(what a transition is read of). The commands the copies start with are `cmds`; a copy runs at most `maxc` commands, and what a
command emits are commands of the machine (`checkInterleavings` parses them, and throws otherwise). -/
inductive IRun (m : Machine) (maxc : Nat) (cmds : List Rec) : List (IFrame SCfg) → Rec → Nat → List SCopy → Rec → Prop
  | init {s : Rec} : s ∈ m.initial → IRun m maxc cmds [] s 0 (cmds.map (fun c => SCopy.idle [c] 0)) s
  /-- A command that declares the next state: it is written at once. -/
  | now {hist : List (IFrame SCfg)} {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {c : Rec} {rest : List Rec} {n : Nat} {s' : Rec}
      {em : List Rec} :
      IRun m maxc cmds hist s v cs prev → cs[p]? = some (.idle (c :: rest) n) → n < maxc → m.ians s c = some (.now s' em) →
      (∀ e ∈ em, e ∈ m.commands) → s' ∈ m.states → patched m.keys s s s' none ∈ m.states →
      IRun m maxc cmds (⟨p, .now, ⟨s, v, cs, prev⟩⟩ :: hist) (patched m.keys s s s' none) (v + if wrote m.keys s s' none then 1 else 0)
        (cs.set p (SCopy.after (rest ++ em) (n + 1))) s
  /-- A command that declares effects, none of them: it finishes having read the state. -/
  | empty {hist : List (IFrame SCfg)} {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {c : Rec} {rest : List Rec} {n : Nat} {em : List Rec} :
      IRun m maxc cmds hist s v cs prev → cs[p]? = some (.idle (c :: rest) n) → n < maxc → m.ians s c = some (.plan [] em) →
      (∀ e ∈ em, e ∈ m.commands) →
      IRun m maxc cmds (⟨p, .empty, ⟨s, v, cs, prev⟩⟩ :: hist) s v (cs.set p (SCopy.after (rest ++ em) (n + 1))) prev
  /-- A command that declares effects: it reads the state and the version. -/
  | start {hist : List (IFrame SCfg)} {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {c : Rec} {rest : List Rec} {n : Nat} {e : IEff}
      {es : List IEff} {em : List Rec} :
      IRun m maxc cmds hist s v cs prev → cs[p]? = some (.idle (c :: rest) n) → n < maxc →
      m.ians s c = some (.plan (e :: es) em) → (∀ e ∈ em, e ∈ m.commands) →
      (∀ x ∈ e :: es, x.state ∈ m.states) → (∀ x ∈ e :: es, WritesKnown m.keys x) →
      IRun m maxc cmds (⟨p, .start, ⟨s, v, cs, prev⟩⟩ :: hist) s v (cs.set p (.running (e :: es) 0 s v em rest (n + 1))) prev
  /-- The effect declares `ifUnchanged` and the state has changed since the command read it: the copy is refused. -/
  | refuse {hist : List (IFrame SCfg)} {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {plan : List IEff} {pc : Nat} {seen : Rec}
      {rv : Nat} {em : List Rec} {q : List Rec} {n : Nat} {e : IEff} :
      IRun m maxc cmds hist s v cs prev → cs[p]? = some (.running plan pc seen rv em q n) → plan[pc]? = some e →
      e.ifUnchanged = true → v ≠ rv →
      IRun m maxc cmds (⟨p, .refuse, ⟨s, v, cs, prev⟩⟩ :: hist) s v (cs.set p .refused) prev
  /-- The effect is written onto the state as it is now. -/
  | write {hist : List (IFrame SCfg)} {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {plan : List IEff} {pc : Nat} {seen : Rec}
      {rv : Nat} {em : List Rec} {q : List Rec} {n : Nat} {e : IEff} :
      IRun m maxc cmds hist s v cs prev → cs[p]? = some (.running plan pc seen rv em q n) → plan[pc]? = some e →
      ¬ (e.ifUnchanged = true ∧ v ≠ rv) → patched m.keys s seen e.state e.writes ∈ m.states →
      IRun m maxc cmds (⟨p, .write, ⟨s, v, cs, prev⟩⟩ :: hist) (patched m.keys s seen e.state e.writes) (v + if wrote m.keys seen e.state e.writes then 1 else 0)
        (cs.set p (if pc + 1 = plan.length then SCopy.after (q ++ em) n else .running plan (pc + 1) e.state rv em q n)) s

/-- Forgetting the history gives ordinary source reachability. -/
def IReach (m : Machine) (maxc : Nat) (cmds : List Rec) (s : Rec) (v : Nat) (cs : List SCopy) (prev : Rec) : Prop :=
  ∃ hist, IRun m maxc cmds hist s v cs prev

/-! ## TLA+: the module `interleavingsToTla` writes -/

/-- The variables of one copy `p`: `status`, `pc`, `snap`, `plan`, `readVersion`, `queue`, `emits` and `started` at `p`. -/
structure TCopy where
  status : String
  pc : Nat
  snap : TRec
  plan : List TIEff
  readVersion : Nat
  queue : List TRec
  emits : List TRec
  started : Nat

structure TCfg where
  state : TRec
  previous : TRec
  version : Nat
  copies : List TCopy

/-- `Seen(p)`: the state the copy last saw. -/
def TCopy.seen (c : TCopy) : Option TRec :=
  if c.pc = 0 then some c.snap else (c.plan[c.pc - 1]?).map TIEff.state

/-- `status' = IF q = <<>> THEN "finished" ELSE "idle"`, `queue' = q`, and one command more started. -/
def TCopy.settle (c : TCopy) (q : List TRec) (n : Nat) : TCopy :=
  { c with status := if q.isEmpty then "finished" else "idle", queue := q, started := n }

/-- `pc' = pc + 1`, and, when that was the last effect, `status' = Done(p, emits[p])`, `queue' = Rest(p, emits[p])`, `emits' = <<>>`. -/
def TCopy.advance (c : TCopy) : TCopy :=
  if c.pc + 1 = c.plan.length then
    { (c.settle (c.queue ++ c.emits) c.started) with pc := c.pc + 1, emits := [] }
  else { c with pc := c.pc + 1 }

/-- The configurations TLC reaches: `Init` and `Next` (`Begin(p) \/ Run(p)`) of the module. -/
inductive TIRun (tm : TMachine) (cmds : List TRec) : List (IFrame TCfg) → TCfg → Prop
  | init {t : TRec} : t ∈ tm.initial →
      TIRun tm cmds [] ⟨t, t, 0, cmds.map (fun c => ⟨"idle", 0, t, [], 0, [c], [], 0⟩)⟩
  | now {hist : List (IFrame TCfg)} {cfg : TCfg} {p : Nat} {tc : TCopy} {c : TRec} {rest : List TRec} {t' : TRec} {em : List TRec} {b : Bool} :
      TIRun tm cmds hist cfg → cfg.copies[p]? = some tc → tc.status = "idle" → tc.queue = c :: rest →
      tm.tians cfg.state c = some (.now t' em) → TVal.same (TVal.ofRec t') (TVal.ofRec cfg.state) = some b →
      TIRun tm cmds (⟨p, .now, cfg⟩ :: hist) ⟨t', cfg.state, cfg.version + (if b then 0 else 1),
        cfg.copies.set p (tc.settle (rest ++ em) (tc.started + 1))⟩
  | empty {hist : List (IFrame TCfg)} {cfg : TCfg} {p : Nat} {tc : TCopy} {c : TRec} {rest : List TRec} {em : List TRec} :
      TIRun tm cmds hist cfg → cfg.copies[p]? = some tc → tc.status = "idle" → tc.queue = c :: rest →
      tm.tians cfg.state c = some (.plan [] em) →
      TIRun tm cmds (⟨p, .empty, cfg⟩ :: hist) { cfg with copies := cfg.copies.set p (tc.settle (rest ++ em) (tc.started + 1)) }
  | start {hist : List (IFrame TCfg)} {cfg : TCfg} {p : Nat} {tc : TCopy} {c : TRec} {rest : List TRec} {es : List TIEff} {em : List TRec} :
      TIRun tm cmds hist cfg → cfg.copies[p]? = some tc → tc.status = "idle" → tc.queue = c :: rest →
      tm.tians cfg.state c = some (.plan es em) → es ≠ [] →
      TIRun tm cmds (⟨p, .start, cfg⟩ :: hist) { cfg with
        copies := cfg.copies.set p ⟨"running", 0, cfg.state, es, cfg.version, rest, em, tc.started + 1⟩ }
  | refuse {hist : List (IFrame TCfg)} {cfg : TCfg} {p : Nat} {tc : TCopy} {e : TIEff} :
      TIRun tm cmds hist cfg → cfg.copies[p]? = some tc → tc.status = "running" → tc.plan[tc.pc]? = some e →
      e.ifUnchanged = true → cfg.version ≠ tc.readVersion →
      TIRun tm cmds (⟨p, .refuse, cfg⟩ :: hist) { cfg with copies := cfg.copies.set p { tc with status := "refused", queue := [], emits := [] } }
  | write {hist : List (IFrame TCfg)} {cfg : TCfg} {p : Nat} {tc : TCopy} {e : TIEff} {seen t' : TRec} {w : Bool} :
      TIRun tm cmds hist cfg → cfg.copies[p]? = some tc → tc.status = "running" → tc.plan[tc.pc]? = some e →
      ¬ (e.ifUnchanged = true ∧ cfg.version ≠ tc.readVersion) → tc.seen = some seen →
      tpatched seen e.state e.writes cfg.state tm.keys = some t' → twrote seen e.state e.writes tm.keys = some w →
      TIRun tm cmds (⟨p, .write, cfg⟩ :: hist) ⟨t', cfg.state, cfg.version + (if w then 1 else 0),
        cfg.copies.set p tc.advance⟩

/-- Forgetting the history gives ordinary target reachability. -/
def TIReach (tm : TMachine) (cmds : List TRec) (cfg : TCfg) : Prop :=
  ∃ hist, TIRun tm cmds hist cfg

/-! ## The two sides agree -/

/-- A copy of TypeScript and the variables of the module at its index say the same. -/
def SCopy.rel : SCopy → TCopy → Prop
  | .idle q n, tc => tc.status = "idle" ∧ tc.queue = q.map encFields ∧ tc.started = n
  | .finished, tc => tc.status = "finished"
  | .refused, tc => tc.status = "refused"
  | .running plan pc seen rv em q n, tc =>
    tc.status = "running" ∧ tc.plan = plan.map IEff.enc ∧ tc.pc = pc ∧ tc.readVersion = rv ∧ tc.seen = some (encFields seen) ∧
      tc.emits = em.map encFields ∧ tc.queue = q.map encFields ∧ tc.started = n

inductive CopiesRel : List SCopy → List TCopy → Prop
  | nil : CopiesRel [] []
  | cons {s : SCopy} {t : TCopy} {ss : List SCopy} {ts : List TCopy} : s.rel t → CopiesRel ss ts → CopiesRel (s :: ss) (t :: ts)

theorem CopiesRel.get : ∀ {ss : List SCopy} {ts : List TCopy}, CopiesRel ss ts → ∀ {p : Nat} {s : SCopy},
    ss[p]? = some s → ∃ t, ts[p]? = some t ∧ s.rel t := by
  intro ss ts h
  induction h with
  | nil => intro p s hs; simp at hs
  | cons hr _ ih =>
    intro p s hs
    cases p with
    | zero => simp at hs; subst hs; exact ⟨_, rfl, hr⟩
    | succ n => simp at hs; obtain ⟨t, ht, hrt⟩ := ih hs; exact ⟨t, by simpa using ht, hrt⟩

theorem CopiesRel.get' : ∀ {ss : List SCopy} {ts : List TCopy}, CopiesRel ss ts → ∀ {p : Nat} {t : TCopy},
    ts[p]? = some t → ∃ s, ss[p]? = some s ∧ s.rel t := by
  intro ss ts h
  induction h with
  | nil => intro p t ht; simp at ht
  | cons hr _ ih =>
    intro p t ht
    cases p with
    | zero => simp at ht; subst ht; exact ⟨_, rfl, hr⟩
    | succ n => simp at ht; obtain ⟨s, hs, hrt⟩ := ih ht; exact ⟨s, by simpa using hs, hrt⟩

theorem CopiesRel.set : ∀ {ss : List SCopy} {ts : List TCopy}, CopiesRel ss ts → ∀ {p : Nat} {s : SCopy} {t : TCopy},
    s.rel t → CopiesRel (ss.set p s) (ts.set p t) := by
  intro ss ts h
  induction h with
  | nil => intro p s t _; exact CopiesRel.nil
  | cons hr _ ih =>
    intro p s t hst
    cases p with
    | zero => exact CopiesRel.cons hst ‹_›
    | succ n => exact CopiesRel.cons hr (ih hst)

theorem CopiesRel.init (cs : List Rec) (t : TRec) :
    CopiesRel (cs.map (fun c => SCopy.idle [c] 0)) ((cs.map encFields).map (fun c => (⟨"idle", 0, t, [], 0, [c], [], 0⟩ : TCopy))) := by
  induction cs with
  | nil => exact CopiesRel.nil
  | cons c rest ih => exact CopiesRel.cons ⟨rfl, rfl, rfl⟩ ih

/-- Where the effects of a command are applied to the state, the configurations agree: the state, the state before the last
write, the version and the copies. -/
def CfgRel (s : Rec) (v : Nat) (cs : List SCopy) (prev : Rec) (tc : TCfg) : Prop :=
  tc.state = encFields s ∧ tc.previous = encFields prev ∧ tc.version = v ∧ CopiesRel cs tc.copies

/-- Both sides choose the same copy and action, and agree on every preceding configuration. -/
inductive TraceRel : List (IFrame SCfg) → List (IFrame TCfg) → Prop
  | nil : TraceRel [] []
  | cons {p : Nat} {a : IAction} {s v cs prev tc xs ys} :
      CfgRel s v cs prev tc → TraceRel xs ys →
      TraceRel (⟨p, a, ⟨s, v, cs, prev⟩⟩ :: xs) (⟨p, a, tc⟩ :: ys)

/-- What a copy holds is a state of the schema: the state it last saw and the state every effect of its plan leaves. -/
def CopyGood (m : Machine) : SCopy → Prop
  | .running plan _ seen _ _ _ _ => seen ∈ m.states ∧ ∀ x ∈ plan, x.state ∈ m.states
  | _ => True

theorem SCopy.after_good (m : Machine) (q : List Rec) (n : Nat) : CopyGood m (SCopy.after q n) := by
  cases q <;> trivial

/-- Every state the machine reaches, and every state a copy holds, is a state of the schema. -/
def Good (m : Machine) (s : Rec) (cs : List SCopy) (prev : Rec) : Prop :=
  s ∈ m.states ∧ prev ∈ m.states ∧ ∀ c ∈ cs, CopyGood m c

theorem IReach.good {m : Machine} {maxc : Nat} {cmds : List Rec} (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} (h : IReach m maxc cmds s v cs prev) : Good m s cs prev := by
  obtain ⟨_, run⟩ := h
  induction run with
  | init hs =>
    refine ⟨hinit _ hs, hinit _ hs, ?_⟩
    intro c hc
    obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hc
    trivial
  | @now _ s v cs prev p c rest n s' em _ hcs hn ha hem hs' hns ih =>
    obtain ⟨h1, _, h3⟩ := ih
    refine ⟨hns, h1, fun c' hc' => ?_⟩
    rcases List.mem_or_eq_of_mem_set hc' with h | h
    · exact h3 c' h
    · subst h; exact SCopy.after_good m _ _
  | @empty _ s v cs prev p c rest n em _ hcs hn ha hem ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1, h2, fun c' hc' => ?_⟩
    rcases List.mem_or_eq_of_mem_set hc' with h | h
    · exact h3 c' h
    · subst h; exact SCopy.after_good m _ _
  | @start _ s v cs prev p c rest n e es em _ hcs hn ha hem hall _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1, h2, fun c' hc' => ?_⟩
    rcases List.mem_or_eq_of_mem_set hc' with h | h
    · exact h3 c' h
    · subst h; exact ⟨h1, hall⟩
  | refuse _ _ _ _ _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1, h2, fun c' hc' => ?_⟩
    rcases List.mem_or_eq_of_mem_set hc' with h | h
    · exact h3 c' h
    · subst h; trivial
  | @write _ s v cs prev p plan pc seen rv em q n e _ hcs hpl hnr hns ih =>
    obtain ⟨h1, _, h3⟩ := ih
    refine ⟨hns, h1, fun c' hc' => ?_⟩
    rcases List.mem_or_eq_of_mem_set hc' with h | h
    · exact h3 c' h
    · have hrun := h3 _ (List.mem_of_getElem? hcs)
      simp only [CopyGood] at hrun
      subst h
      by_cases hl : pc + 1 = plan.length
      · simp only [hl, if_true]; exact SCopy.after_good m _ _
      · simp only [hl, if_false, CopyGood]
        exact ⟨hrun.2 e (List.mem_of_getElem? hpl), hrun.2⟩

theorem encFields_keys : ∀ r : Rec, (encFields r).map Prod.fst = r.map Prod.fst
  | [] => rfl
  | (k, v) :: rest => by simp [encFields, encFields_keys rest]

theorem tfieldsCompat_enc (r : Rec) : ∀ r' : Rec, (r'.map Prod.fst).Nodup → Comparable r r' →
    tfieldsCompat (encFields r') (encFields r) = true := by
  intro r'
  induction r' with
  | nil => intro _ _; rfl
  | cons kv rest ih =>
    intro hn hc
    obtain ⟨k, v⟩ := kv
    simp only [List.map_cons, List.nodup_cons] at hn
    have hrest : Comparable r rest := by
      intro k2 a b ha hb
      by_cases hk : k = k2
      · exact absurd (hk ▸ lookup_some_mem rest k2 b hb) hn.1
      · exact hc k2 a b ha (by rw [lookup_cons_ne _ _ _ _ (Ne.symm hk)]; exact hb)
    simp only [encFields, tfieldsCompat, lookup_encFields]
    cases hl : lookup r k with
    | none => simp [ih hn.2 hrest]
    | some a =>
      have hs := hc k a v hl (lookup_cons_self _ _ _)
      simp only [Option.map]
      simp only [TVal.same] at hs
      split at hs
      · rename_i hcond
        simp [TVal.kindOk, hcond.1, hcond.2, ih hn.2 hrest]
      · split at hs
        · rename_i hnul
          have hok : (TVal.kindOk v.enc a.enc && TVal.compat v.enc a.enc) = true := by
            rcases hnul with h | h <;> cases ha' : a.enc <;> cases hv' : v.enc <;>
              simp_all [TVal.kindOk, TVal.compat, TVal.tkind]
          simp [hok, ih hn.2 hrest]
        · simp at hs

/-- Of two states of the machine, `=` in TLA+ is defined and is `deepEqual`. -/
theorem same_states {m : Machine} (hreg : m.Regular) {s s' : Rec} (hs : s ∈ m.states) (hs' : s' ∈ m.states) :
    TVal.same (TVal.ofRec (encFields s')) (TVal.ofRec (encFields s)) = some (Val.deepEq (.obj s') (.obj s)) := by
  have hn' := hreg.nodup hs'
  have hcmp : Comparable s s' := fun k a b ha hb => ((hreg.agree hs hs') k a b ha hb).2
  show TVal.same (Val.obj s').enc (Val.obj s).enc = _
  rw [same_enc]
  cases s with
  | nil => exact absurd rfl (hreg.ne_nil hs)
  | cons x xs =>
    cases s' with
    | nil => exact absurd rfl (hreg.ne_nil hs')
    | cons y ys =>
      have hc := tfieldsCompat_enc (x :: xs) (y :: ys) hn' hcmp
      simp [Val.tkind, Val.enc, ofRec_encFields_cons, TVal.tkind, TVal.compat, hc]

theorem SCopy.rel_after (u : TCopy) (q : List Rec) (n : Nat) (hq : u.queue = q.map encFields) (hn : u.started = n)
    (hs : u.status = if (q.map encFields).isEmpty then "finished" else "idle") : (SCopy.after q n).rel u := by
  cases q with
  | nil => simpa [SCopy.after, SCopy.rel] using hs
  | cons c r =>
    refine ⟨?_, hq, hn⟩
    simpa [SCopy.after] using hs

theorem SCopy.rel_settle (tc : TCopy) (q : List Rec) (n : Nat) :
    (SCopy.after q n).rel (tc.settle (q.map encFields) n) :=
  SCopy.rel_after _ q n rfl rfl rfl

theorem SCopy.rel_settle' (tc : TCopy) (q : List Rec) (n : Nat) (rest em : List Rec) (hq : q = rest ++ em) (hn : tc.started + 1 = n) :
    (SCopy.after q n).rel (tc.settle (rest.map encFields ++ em.map encFields) (tc.started + 1)) := by
  subst hq; subst hn
  have := SCopy.rel_settle tc (rest ++ em) (tc.started + 1)
  rwa [List.map_append] at this

/-- Agreement on every command for which the source evaluator returns an answer. -/
def Machine.IComplete (m : Machine) (maxc : Nat) (cmds : List Rec) : Prop :=
  ∀ s v cs prev, IReach m maxc cmds s v cs prev → ∀ c a, m.ians s c = some a →
    m.translate.tians (encFields s) (encFields c) = some a.enc

/-- The forward simulation needs agreement only for a command at the head of an idle
copy with budget left. It includes commands emitted by previous steps. -/
def Machine.IReadyComplete (m : Machine) (maxc : Nat) (cmds : List Rec) : Prop :=
  ∀ s v cs prev, IReach m maxc cmds s v cs prev →
    ∀ (p : Nat) c rest n a, cs[p]? = some (.idle (c :: rest) n) → n < maxc →
      m.ians s c = some a → m.translate.tians (encFields s) (encFields c) = some a.enc

theorem Machine.IComplete.ready {m : Machine} {maxc : Nat} {cmds : List Rec}
    (h : m.IComplete maxc cmds) : m.IReadyComplete maxc cmds :=
  fun s v cs prev hr _ c _ _ a _ _ => h s v cs prev hr c a

theorem getElem?_map_enc {cmds : List Rec} {p : Nat} {c : Rec} (h : cmds[p]? = some c) :
    (cmds.map encFields)[p]? = some (encFields c) := by
  simp [List.getElem?_map, h]

/-- Each source run has a target run with the same choices and corresponding configurations. -/
theorem irun_forward {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IReadyComplete maxc cmds) {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {hist} (h : IRun m maxc cmds hist s v cs prev) :
    ∃ tc th, TIRun m.translate (cmds.map encFields) th tc ∧ TraceRel hist th ∧ CfgRel s v cs prev tc := by
  induction h with
  | init hs =>
    exact ⟨_, _, TIRun.init (List.mem_map_of_mem hs), .nil, rfl, rfl, rfl, CopiesRel.init cmds _⟩
  | @now _ s v cs prev p c rest n s' em hr hcs hn ha hem hs' hns ih =>
    obtain ⟨tc, _, htc, trace, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hstat, hq, hstd⟩ := hrel
    have hgood := IReach.good hinit ⟨_, hr⟩
    have hta := hc _ _ _ _ ⟨_, hr⟩ p c rest n _ hcs hn ha
    have hsame := same_states hreg hgood.1 hs'
    have hpat : patched m.keys s s s' none = s' :=
      patched_now m.keys hreg.1 s s' (hreg.sub hgood.1) (hreg.sub hs') (fun k a b ha hb => ((hreg.agree hgood.1 hs') k a b ha hb).1)
    have hwr : wrote m.keys s s' none = !(Val.deepEq (.obj s') (.obj s)) := by
      rw [deepEq_wrote m.keys s s' (hreg.nodup hgood.1) (hreg.nodup hs') (hreg.sub hgood.1) (hreg.sub hs')]
      simp
    refine ⟨_, _, TIRun.now (b := Val.deepEq (.obj s') (.obj s)) htc htcp hstat hq
      (by rw [hst]; exact hta) (by rw [hst]; exact hsame), .cons ⟨hst, hpr, hve, hcr⟩ trace, ?_⟩
    refine ⟨?_, hst, ?_, ?_⟩
    · show encFields s' = encFields (patched m.keys s s s' none)
      rw [hpat]
    · show tc.version + _ = v + _
      rw [hve, hwr]
      cases Val.deepEq (.obj s') (.obj s) <;> simp
    · exact hcr.set (SCopy.rel_settle' tcp _ _ rest em rfl (by rw [hstd]))
  | @empty _ s v cs prev p c rest n em hr hcs hn ha hem ih =>
    obtain ⟨tc, _, htc, trace, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hstat, hq, hstd⟩ := hrel
    have hta := hc _ _ _ _ ⟨_, hr⟩ p c rest n _ hcs hn ha
    refine ⟨_, _, TIRun.empty htc htcp hstat hq (by rw [hst]; exact hta), .cons ⟨hst, hpr, hve, hcr⟩ trace, ?_⟩
    exact ⟨hst, hpr, hve, hcr.set (SCopy.rel_settle' tcp _ _ rest em rfl (by rw [hstd]))⟩
  | @start _ s v cs prev p c rest n e es em hr hcs hn ha hem hall _ ih =>
    obtain ⟨tc, _, htc, trace, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hstat, hq, hstd⟩ := hrel
    have hta := hc _ _ _ _ ⟨_, hr⟩ p c rest n _ hcs hn ha
    refine ⟨_, _, TIRun.start htc htcp hstat hq (by rw [hst]; exact hta) (by simp), .cons ⟨hst, hpr, hve, hcr⟩ trace, ?_⟩
    refine ⟨hst, hpr, hve, hcr.set ?_⟩
    refine ⟨rfl, rfl, rfl, hve, ?_, rfl, rfl, by rw [hstd]⟩
    simp [TCopy.seen, hst]
  | @refuse _ s v cs prev p plan pc seen rv em q n e hr hcs hpl hif hne ih =>
    obtain ⟨tc, _, htc, trace, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hrel
    refine ⟨_, _, TIRun.refuse (e := e.enc) htc htcp hs1 ?_ hif (by rw [hve, hs4]; exact hne), .cons ⟨hst, hpr, hve, hcr⟩ trace, ?_⟩
    · rw [hs2, hs3]; simp [List.getElem?_map, hpl]
    · exact ⟨hst, hpr, hve, hcr.set rfl⟩
  | @write _ s v cs prev p plan pc seen rv em q n e hr hcs hpl hnr hns ih =>
    obtain ⟨tc, _, htc, trace, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hrel
    have hgood := IReach.good hinit ⟨_, hr⟩
    have hrun := hgood.2.2 _ (List.mem_of_getElem? hcs)
    simp only [CopyGood] at hrun
    obtain ⟨hseen, hplan⟩ := hrun
    have hes : e.state ∈ m.states := hplan e (List.mem_of_getElem? hpl)
    have hcmp : Comparable seen e.state := fun k a b ha hb => ((hreg.agree hseen hes) k a b ha hb).2
    obtain ⟨hp1, hp2⟩ := tpatched_enc seen e.state e.writes hcmp s m.keys
    refine ⟨_, _, TIRun.write (e := e.enc) (seen := encFields seen) (t' := encFields (patched m.keys s seen e.state e.writes))
      (w := wrote m.keys seen e.state e.writes) htc htcp hs1 ?_ ?_ hs5 ?_ ?_, .cons ⟨hst, hpr, hve, hcr⟩ trace, ?_⟩
    · rw [hs2, hs3]; simp [List.getElem?_map, hpl]
    · rw [hve, hs4]; exact hnr
    · rw [hst]; exact hp1
    · exact hp2
    · refine ⟨rfl, hst, ?_, ?_⟩
      · show tc.version + _ = v + _
        rw [hve]
      · show CopiesRel _ _
        refine hcr.set ?_
        have hlen : (tcp.pc + 1 = tcp.plan.length) ↔ (pc + 1 = plan.length) := by
          rw [hs2, hs3]; simp
        by_cases hl : pc + 1 = plan.length
        · simp only [hl, if_true]
          refine SCopy.rel_after _ _ _ ?_ ?_ ?_
          · simp [TCopy.advance, TCopy.settle, hlen.mpr hl, hs6, hs7, List.map_append]
          · simp [TCopy.advance, TCopy.settle, hlen.mpr hl, hs8]
          · simp [TCopy.advance, TCopy.settle, hlen.mpr hl, hs6, hs7, List.map_append]
        · simp only [hl, ite_false, SCopy.rel]
          have hl' : ¬ (tcp.pc + 1 = tcp.plan.length) := fun h => hl (hlen.mp h)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [TCopy.advance, hl', hl, hs2, hs3, hs1]
          · simp [TCopy.advance, hl', hl, hs2, hs3, hs2]
          · simp [TCopy.advance, hl', hl, hs2, hs3, hs3]
          · simp [TCopy.advance, hl', hl, hs2, hs3, hs4]
          · simp [TCopy.seen, TCopy.advance, hl', hl, hs2, hs3, List.getElem?_map, hpl, IEff.enc]
          · simp [TCopy.advance, hl', hl, hs2, hs3, hs6]
          · simp [TCopy.advance, hl', hl, hs2, hs3, hs7]
          · simp [TCopy.advance, hl', hl, hs2, hs3, hs8]

/-- Every configuration TypeScript reaches is the writing of one TLC reaches, once the validation passes. -/
theorem ireach_forward {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IComplete maxc cmds) {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} (h : IReach m maxc cmds s v cs prev) :
    ∃ tc, TIReach m.translate (cmds.map encFields) tc ∧ CfgRel s v cs prev tc := by
  obtain ⟨_, run⟩ := h
  obtain ⟨tc, _, ht, _, rel⟩ := irun_forward hreg hinit hc.ready run
  exact ⟨tc, ⟨_, ht⟩, rel⟩

theorem SCopy.rel_idle {sc : SCopy} {t : TCopy} (h : sc.rel t) (ht : t.status = "idle") :
    ∃ q n, sc = .idle q n ∧ t.queue = q.map encFields ∧ t.started = n := by
  cases sc with
  | idle q n => exact ⟨q, n, rfl, h.2.1, h.2.2⟩
  | running => have := h.1; rw [ht] at this; simp at this
  | finished => have : t.status = "finished" := h; rw [ht] at this; simp at this
  | refused => have : t.status = "refused" := h; rw [ht] at this; simp at this

theorem SCopy.rel_running {sc : SCopy} {t : TCopy} (h : sc.rel t) (ht : t.status = "running") :
    ∃ plan pc seen rv em q n, sc = .running plan pc seen rv em q n ∧ t.plan = plan.map IEff.enc ∧ t.pc = pc ∧
      t.readVersion = rv ∧ t.seen = some (encFields seen) ∧ t.emits = em.map encFields ∧ t.queue = q.map encFields ∧ t.started = n := by
  cases sc with
  | running plan pc seen rv em q n =>
    exact ⟨plan, pc, seen, rv, em, q, n, rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  | idle q n => have := h.1; rw [ht] at this; simp at this
  | finished => have : t.status = "finished" := h; rw [ht] at this; simp at this
  | refused => have : t.status = "refused" := h; rw [ht] at this; simp at this

/-- What TLC checks of every configuration it reaches that the proof needs: `StateOK` (the state is a state of the schema),
`PlanOK` (so is the state every effect of a plan leaves) and `WritesKnown` (every field an effect declares it writes is a field of
the state), `QueueOK` (every command a copy has to run or has emitted is a command of the machine) and `Budget` (no copy that has a
command to run has started `maxc` already). -/
structure TOk (tm : TMachine) (maxc : Nat) (tc : TCfg) : Prop where
  state : tc.state ∈ tm.states
  plan : ∀ c ∈ tc.copies, ∀ e ∈ c.plan, e.state ∈ tm.states ∧
    ∀ ws, e.writes = some ws → ∀ k ∈ ws, k ∈ tm.keys
  queue : ∀ c ∈ tc.copies, (∀ e ∈ c.queue, e ∈ tm.commands) ∧ ∀ e ∈ c.emits, e ∈ tm.commands
  budget : ∀ c ∈ tc.copies, ¬ (c.status = "idle" ∧ maxc ≤ c.started)

theorem mem_states_of_enc {m : Machine} {s : Rec} (h : encFields s ∈ m.translate.states) : s ∈ m.states := by
  obtain ⟨s0, hs0, he⟩ := List.mem_map.mp h
  have := encFields_inj s0 s he
  subst this
  exact hs0

theorem mem_commands_of_enc {m : Machine} {e : Rec} (h : encFields e ∈ m.translate.commands) : e ∈ m.commands := by
  obtain ⟨e0, he0, he⟩ := List.mem_map.mp h
  have := encFields_inj e0 e he
  subst this
  exact he0

theorem mem_set_self {α : Type} {l : List α} {p : Nat} {y : α} (x : α) (h : l[p]? = some y) : x ∈ l.set p x := by
  have hlt : p < l.length := (List.getElem?_eq_some_iff.mp h).1
  have hget : (l.set p x)[p]? = some x := by rw [List.getElem?_set_self hlt]
  exact List.mem_of_getElem? hget

theorem exists_cmd {cmds : List Rec} {p : Nat} {c' : TRec} (h : (cmds.map encFields)[p]? = some c') :
    ∃ c, cmds[p]? = some c ∧ encFields c = c' := by
  simp only [List.getElem?_map] at h
  cases hc : cmds[p]? with
  | none => simp [hc] at h
  | some c => simp only [hc, Option.map, Option.some.injEq] at h; exact ⟨c, rfl, h⟩

/-- Local source checks suffice in place of global target checks when
reconstructing a finite prefix. No bound on future emissions is needed. -/
structure BackwardChecks (m : Machine) (limit : Nat) (cmds : List Rec) : Prop where
  now : ∀ {hist s v cs prev} {p : Nat} {c rest n t em}, IRun m limit cmds hist s v cs prev →
    cs[p]? = some (.idle (c :: rest) n) → m.ians s c = some (.now t em) →
    t ∈ m.states ∧ ∀ x ∈ em, x ∈ m.commands
  plan : ∀ {hist s v cs prev} {p : Nat} {c rest n es em}, IRun m limit cmds hist s v cs prev →
    cs[p]? = some (.idle (c :: rest) n) → m.ians s c = some (.plan es em) →
    (∀ x ∈ em, x ∈ m.commands) ∧ (∀ e ∈ es, e.state ∈ m.states) ∧ (∀ e ∈ es, WritesKnown m.keys e)
  write : ∀ {hist s v cs prev} {p pc : Nat} {plan seen rv em q n e}, IRun m limit cmds hist s v cs prev →
    cs[p]? = some (.running plan pc seen rv em q n) → plan[pc]? = some e →
    ¬ (e.ifUnchanged = true ∧ v ≠ rv) → patched m.keys s seen e.state e.writes ∈ m.states

private theorem TIRun.started_le {tm cmds hist cfg} (run : TIRun tm cmds hist cfg) :
    ∀ tc ∈ cfg.copies, tc.started ≤ hist.length := by
  induction run with
  | init _ =>
    intro tc h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact Nat.le_refl _
  | now _ get _ _ _ _ ih | empty _ get _ _ _ ih | start _ get _ _ _ _ ih
  | refuse _ get _ _ _ _ ih | write _ get _ _ _ _ _ _ ih =>
    intro tc h
    rcases List.mem_or_eq_of_mem_set h with old | rfl
    · exact Nat.le_succ_of_le (ih _ old)
    · have le := ih _ (List.mem_of_getElem? get)
      simp only [List.length_cons, TCopy.advance, TCopy.settle]
      first | exact Nat.succ_le_succ le | exact Nat.le_succ_of_le le
            | split <;> exact Nat.le_succ_of_le le

def BackwardBound (m : Machine) (limit : Nat) (cmds : List Rec) (len : Nat) : Prop :=
  (∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate limit tc) ∨
  (BackwardChecks m limit cmds ∧ len ≤ limit)

private theorem BackwardBound.tail {m limit cmds len} (h : BackwardBound m limit cmds (len + 1)) :
    BackwardBound m limit cmds len :=
  Or.imp_right (fun ⟨checks, le⟩ => ⟨checks, Nat.le_of_succ_le le⟩) h

private theorem BackwardBound.slot {m limit cmds} {hist : List (IFrame TCfg)} {cfg : TCfg} {tc : TCopy} {n}
    (h : BackwardBound m limit cmds (hist.length + 1))
    (run : TIRun m.translate (cmds.map encFields) hist cfg)
    (mem : tc ∈ cfg.copies) (idle : tc.status = "idle") (eq : tc.started = n) : n < limit := by
  subst n
  rcases h with ok | ⟨_, le⟩
  · exact Nat.lt_of_not_le fun ge => (ok _ ⟨_, run⟩).budget tc mem ⟨idle, ge⟩
  · exact Nat.lt_of_le_of_lt (run.started_le _ mem) le

theorem irun_backward_checked {m : Machine} {maxc : Nat} {cmds : List Rec}
    (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    {tc th} (h : TIRun m.translate (cmds.map encFields) th tc)
    (hok : BackwardBound m maxc cmds th.length) :
    ∃ s v cs prev hist, IRun m maxc cmds hist s v cs prev ∧ TraceRel hist th ∧ CfgRel s v cs prev tc := by
  induction h with
  | init ht =>
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp ht
    subst hse
    exact ⟨s, 0, _, s, _, IRun.init hs, .nil, rfl, rfl, rfl, CopiesRel.init cmds _⟩
  | @now _ cfg p tcp c rest t' em b hr hcp hst hq hta hsame ih =>
    obtain ⟨s, v, cs, prev, _, hrs, trace, hs, hpr, hve, hcr⟩ := ih hok.tail
    obtain ⟨scp, hscp, hrel⟩ := hcr.get' hcp
    obtain ⟨q0, n, hscp', hq0, hn0⟩ := SCopy.rel_idle hrel hst
    subst hscp'
    have h2 : c :: rest = q0.map encFields := hq.symm.trans hq0
    obtain ⟨c0, rest0, rfl, hcc, hrr⟩ : ∃ c0 rest0, q0 = c0 :: rest0 ∧ encFields c0 = c ∧ rest0.map encFields = rest := by
      cases q0 with
      | nil => simp at h2
      | cons c0 r0 => simp only [List.map, List.cons.injEq] at h2; exact ⟨c0, r0, rfl, h2.1.symm, h2.2.symm⟩
    subst hcc
    subst hrr
    have hn := hok.slot hr (List.mem_of_getElem? hcp) hst hn0
    have hta' := hta
    rw [hs] at hta'
    obtain ⟨a, ha, hae⟩ := tians_sound hta'
    cases a with
    | plan _ _ => simp [IAns.enc] at hae
    | now s' em0 =>
      simp only [IAns.enc, TIAns.now.injEq] at hae
      obtain ⟨hs'e, hem⟩ := hae
      subst hem
      subst hs'e
      have hgood := IReach.good hinit ⟨_, hrs⟩
      obtain ⟨hs'm, hem0⟩ : s' ∈ m.states ∧ ∀ e ∈ em0, e ∈ m.commands := by
        rcases hok with hok | ⟨checks, _⟩
        · have hokn := hok _ ⟨_, TIRun.now hr hcp hst hq hta hsame⟩
          refine ⟨mem_states_of_enc hokn.state, ?_⟩
          intro e he
          have hmem := mem_set_self (tcp.settle (List.map encFields rest0 ++ List.map encFields em0) (tcp.started + 1)) hcp
          have := (hokn.queue _ hmem).1 (encFields e) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem he)))
          exact mem_commands_of_enc this
        · exact checks.now hrs hscp ha
      have hpat : patched m.keys s s s' none = s' :=
        patched_now m.keys hreg.1 s s' (hreg.sub hgood.1) (hreg.sub hs'm) (fun k a b ha hb => ((hreg.agree hgood.1 hs'm) k a b ha hb).1)
      have hwr : wrote m.keys s s' none = !(Val.deepEq (.obj s') (.obj s)) := by
        rw [deepEq_wrote m.keys s s' (hreg.nodup hgood.1) (hreg.nodup hs'm) (hreg.sub hgood.1) (hreg.sub hs'm)]
        simp
      have hb : b = Val.deepEq (.obj s') (.obj s) := by
        have := same_states hreg hgood.1 hs'm
        rw [hs] at hsame
        rw [this] at hsame
        exact (Option.some.inj hsame).symm
      refine ⟨_, _, _, s, _, IRun.now hrs hscp hn ha hem0 hs'm (by rw [hpat]; exact hs'm), .cons ⟨hs, hpr, hve, hcr⟩ trace, ?_⟩
      refine ⟨?_, ?_, ?_, hcr.set (SCopy.rel_settle' tcp _ _ rest0 em0 rfl (by rw [hn0]))⟩
      · show encFields s' = encFields (patched m.keys s s s' none)
        rw [hpat]
      · exact hs
      · show cfg.version + _ = v + _
        rw [hve, hwr, hb]
        cases Val.deepEq (.obj s') (.obj s) <;> simp
  | @empty _ cfg p tcp c rest em hr hcp hst hq hta ih =>
    obtain ⟨s, v, cs, prev, _, hrs, trace, hs, hpr, hve, hcr⟩ := ih hok.tail
    obtain ⟨scp, hscp, hrel⟩ := hcr.get' hcp
    obtain ⟨q0, n, hscp', hq0, hn0⟩ := SCopy.rel_idle hrel hst
    subst hscp'
    have h2 : c :: rest = q0.map encFields := hq.symm.trans hq0
    obtain ⟨c0, rest0, rfl, hcc, hrr⟩ : ∃ c0 rest0, q0 = c0 :: rest0 ∧ encFields c0 = c ∧ rest0.map encFields = rest := by
      cases q0 with
      | nil => simp at h2
      | cons c0 r0 => simp only [List.map, List.cons.injEq] at h2; exact ⟨c0, r0, rfl, h2.1.symm, h2.2.symm⟩
    subst hcc
    subst hrr
    have hn := hok.slot hr (List.mem_of_getElem? hcp) hst hn0
    have hta' := hta
    rw [hs] at hta'
    obtain ⟨a, ha, hae⟩ := tians_sound hta'
    cases a with
    | now _ _ => simp [IAns.enc] at hae
    | plan es em0 =>
      simp only [IAns.enc, TIAns.plan.injEq] at hae
      obtain ⟨hes, hem⟩ := hae
      subst hem
      have hes' : es = [] := by
        cases es with
        | nil => rfl
        | cons _ _ => simp at hes
      subst hes'
      have hem0 : ∀ e ∈ em0, e ∈ m.commands := by
        rcases hok with hok | ⟨checks, _⟩
        · have hokn := hok _ ⟨_, TIRun.empty hr hcp hst hq hta⟩
          intro e he
          have hmem := mem_set_self (tcp.settle (List.map encFields rest0 ++ List.map encFields em0) (tcp.started + 1)) hcp
          have := (hokn.queue _ hmem).1 (encFields e) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem he)))
          exact mem_commands_of_enc this
        · exact (checks.plan hrs hscp ha).1
      exact ⟨s, v, _, prev, _, IRun.empty hrs hscp hn ha hem0, .cons ⟨hs, hpr, hve, hcr⟩ trace, hs, hpr, hve,
        hcr.set (SCopy.rel_settle' tcp _ _ rest0 em0 rfl (by rw [hn0]))⟩
  | @start _ cfg p tcp c rest es em hr hcp hst hq hta hne ih =>
    obtain ⟨s, v, cs, prev, _, hrs, trace, hs, hpr, hve, hcr⟩ := ih hok.tail
    obtain ⟨scp, hscp, hrel⟩ := hcr.get' hcp
    obtain ⟨q0, n, hscp', hq0, hn0⟩ := SCopy.rel_idle hrel hst
    subst hscp'
    have h2 : c :: rest = q0.map encFields := hq.symm.trans hq0
    obtain ⟨c0, rest0, rfl, hcc, hrr⟩ : ∃ c0 rest0, q0 = c0 :: rest0 ∧ encFields c0 = c ∧ rest0.map encFields = rest := by
      cases q0 with
      | nil => simp at h2
      | cons c0 r0 => simp only [List.map, List.cons.injEq] at h2; exact ⟨c0, r0, rfl, h2.1.symm, h2.2.symm⟩
    subst hcc
    subst hrr
    have hn := hok.slot hr (List.mem_of_getElem? hcp) hst hn0
    have hta' := hta
    rw [hs] at hta'
    obtain ⟨a, ha, hae⟩ := tians_sound hta'
    cases a with
    | now _ _ => simp [IAns.enc] at hae
    | plan ps em0 =>
      simp only [IAns.enc, TIAns.plan.injEq] at hae
      obtain ⟨hes, hem⟩ := hae
      subst hem
      cases ps with
      | nil => exact absurd (by simpa using hes : es = []) hne
      | cons e es' =>
        obtain ⟨hem0, hall, hwk⟩ : (∀ x ∈ em0, x ∈ m.commands) ∧
            (∀ x ∈ e :: es', x.state ∈ m.states) ∧ (∀ x ∈ e :: es', WritesKnown m.keys x) := by
          rcases hok with hok | ⟨checks, _⟩
          · have hokn := hok _ ⟨_, TIRun.start hr hcp hst hq hta hne⟩
            have hmem := mem_set_self (⟨"running", 0, cfg.state, es, cfg.version, List.map encFields rest0, List.map encFields em0,
              tcp.started + 1⟩ : TCopy) hcp
            refine ⟨fun x hx => mem_commands_of_enc ((hokn.queue _ hmem).2 _ (List.mem_map_of_mem hx)), ?_, ?_⟩
            · intro x hx
              exact mem_states_of_enc ((hokn.plan _ hmem (IEff.enc x) (by rw [← hes]; exact List.mem_map_of_mem hx)).1)
            · intro x hx ws hws k hk
              exact (hokn.plan _ hmem (IEff.enc x) (by rw [← hes]; exact List.mem_map_of_mem hx)).2 ws hws k hk
          · exact checks.plan hrs hscp ha
        refine ⟨s, v, _, prev, _, IRun.start hrs hscp hn ha hem0 hall hwk, .cons ⟨hs, hpr, hve, hcr⟩ trace, hs, hpr, hve, hcr.set ?_⟩
        refine ⟨rfl, ?_, rfl, ?_, ?_, rfl, rfl, ?_⟩
        · rw [← hes]
        · exact hve
        · simp [TCopy.seen, hs]
        · rw [hn0]
  | @refuse _ cfg p tcp e hr hcp hst hpl hif hne ih =>
    obtain ⟨s, v, cs, prev, _, hrs, trace, hs, hpr, hve, hcr⟩ := ih hok.tail
    obtain ⟨scp, hscp, hrel⟩ := hcr.get' hcp
    obtain ⟨plan, pc, seen, rv, em, q, n, hscp', h1, h2, h3, h4, h5, h6, h7⟩ := SCopy.rel_running hrel hst
    subst hscp'
    rw [h1, h2] at hpl
    obtain ⟨e0, he0, hee⟩ : ∃ e0, plan[pc]? = some e0 ∧ e0.enc = e := by
      simp only [List.getElem?_map] at hpl
      cases hp : plan[pc]? with
      | none => simp [hp] at hpl
      | some e0 => simp only [hp, Option.map, Option.some.injEq] at hpl; exact ⟨e0, rfl, hpl⟩
    subst hee
    exact ⟨s, v, _, prev, _, IRun.refuse hrs hscp he0 hif (by rw [← hve, ← h3]; exact hne), .cons ⟨hs, hpr, hve, hcr⟩ trace, hs, hpr, hve, hcr.set rfl⟩
  | @write _ cfg p tcp e seen t' w hr hcp hst hpl hnr hseen hp hw ih =>
    obtain ⟨s, v, cs, prev, _, hrs, trace, hs, hpr, hve, hcr⟩ := ih hok.tail
    obtain ⟨scp, hscp, hrel⟩ := hcr.get' hcp
    obtain ⟨plan, pc, sseen, rv, em, q, n, hscp', h1, h2, h3, h4, h5, h6, h7⟩ := SCopy.rel_running hrel hst
    subst hscp'
    have hpl' : (plan.map IEff.enc)[pc]? = some e := by rw [← h1, ← h2]; exact hpl
    obtain ⟨e0, he0, hee⟩ : ∃ e0, plan[pc]? = some e0 ∧ e0.enc = e := by
      simp only [List.getElem?_map] at hpl'
      cases hp : plan[pc]? with
      | none => simp [hp] at hpl'
      | some e0 => simp only [hp, Option.map, Option.some.injEq] at hpl'; exact ⟨e0, rfl, hpl'⟩
    subst hee
    have hseen' : seen = encFields sseen := by rw [h4] at hseen; exact (Option.some.inj hseen).symm
    subst hseen'
    have hgood := IReach.good hinit ⟨_, hrs⟩
    have hrun := hgood.2.2 _ (List.mem_of_getElem? hscp)
    simp only [CopyGood] at hrun
    obtain ⟨hsseen, hplan⟩ := hrun
    have hes : e0.state ∈ m.states := hplan e0 (List.mem_of_getElem? he0)
    have hcmp : Comparable sseen e0.state := fun k a b ha hb => ((hreg.agree hsseen hes) k a b ha hb).2
    obtain ⟨hp1, hp2⟩ := tpatched_enc sseen e0.state e0.writes hcmp s m.keys
    have hp' := hp
    have hw' := hw
    rw [hs] at hp'
    have ht' : t' = encFields (patched m.keys s sseen e0.state e0.writes) := by
      simp only [IEff.enc] at hp'; change tpatched _ _ _ _ m.keys = _ at hp'; rw [hp1] at hp'; exact (Option.some.inj hp').symm
    have hwe : w = wrote m.keys sseen e0.state e0.writes := by
      simp only [IEff.enc] at hw'; change twrote _ _ _ m.keys = _ at hw'; rw [hp2] at hw'; exact (Option.some.inj hw').symm
    have enabled : ¬ (e0.ifUnchanged = true ∧ v ≠ rv) := by simpa [IEff.enc, hve, h3] using hnr
    have hpm : patched m.keys s sseen e0.state e0.writes ∈ m.states := by
      rcases hok with hok | ⟨checks, _⟩
      · apply mem_states_of_enc
        rw [← ht']
        exact (hok _ ⟨_, TIRun.write hr hcp hst hpl hnr hseen hp hw⟩).state
      · exact checks.write hrs hscp he0 enabled
    refine ⟨_, _, _, s, _, IRun.write hrs hscp he0 enabled hpm, .cons ⟨hs, hpr, hve, hcr⟩ trace, ?_⟩
    refine ⟨ht', hs, ?_, ?_⟩
    · show cfg.version + _ = v + _
      rw [hve, hwe]
    · show CopiesRel _ _
      refine hcr.set ?_
      have hlen : (tcp.pc + 1 = tcp.plan.length) ↔ (pc + 1 = plan.length) := by
        rw [h1, h2]; simp
      by_cases hl : pc + 1 = plan.length
      · simp only [hl, if_true]
        refine SCopy.rel_after _ _ _ ?_ ?_ ?_
        · simp [TCopy.advance, TCopy.settle, hlen.mpr hl, h5, h6, List.map_append]
        · simp [TCopy.advance, TCopy.settle, hlen.mpr hl, h7]
        · simp [TCopy.advance, TCopy.settle, hlen.mpr hl, h5, h6, List.map_append]
      · simp only [hl, ite_false, SCopy.rel]
        have hl' : ¬ (tcp.pc + 1 = tcp.plan.length) := fun h => hl (hlen.mp h)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [TCopy.advance, hl', hl, h1, h2, hst]
        · simp [TCopy.advance, hl', hl, h1, h2]
        · simp [TCopy.advance, hl', hl, h1, h2, h3]
        · simp [TCopy.advance, hl', hl, h1, h2, h3]
        · simp [TCopy.seen, TCopy.advance, hl', hl, h1, h2, h3, List.getElem?_map, he0, IEff.enc]
        · simp [TCopy.advance, hl', hl, h5]
        · simp [TCopy.advance, hl', hl, h6]
        · simp [TCopy.advance, hl', hl, h7]

/-- Every target run satisfying the global checks has a corresponding source run, including
every scheduled choice. This direction does not assume command completeness. -/
theorem irun_backward {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc) :
    ∀ tc {th}, TIRun m.translate (cmds.map encFields) th tc →
      ∃ s v cs prev hist, IRun m maxc cmds hist s v cs prev ∧ TraceRel hist th ∧ CfgRel s v cs prev tc := by
  intro tc th h
  exact irun_backward_checked hreg hinit h (.inl hok)

/-- Every configuration TLC reaches, once `StateOK`, `PlanOK`, `QueueOK` and `Budget` hold of all of them, is the writing of one
TypeScript reaches. -/
theorem ireach_backward {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc) :
    ∀ tc, TIReach m.translate (cmds.map encFields) tc →
      ∃ s v cs prev, IReach m maxc cmds s v cs prev ∧ CfgRel s v cs prev tc := by
  rintro tc ⟨_, run⟩
  obtain ⟨s, v, cs, prev, _, hs, _, rel⟩ := irun_backward hreg hinit hok tc run
  exact ⟨s, v, cs, prev, ⟨_, hs⟩, rel⟩

/-! ## What TLC reports about the interleavings -/

/-- The environment `Trans_i` is evaluated in: `before` and `after` are the two states. -/
def transEnvOf (before after : TRec) : TEnv :=
  { state := [], command := [], locals := [("before", TVal.ofRec before), ("after", TVal.ofRec after)] }

/-- What TLC holds a configuration of `interleavingsToTla` to: the invariants of the state and `Trans_i`, which is
`previous = state \/ formula`. -/
def ITLAOk (tm : TMachine) (tc : TCfg) : Prop :=
  (∀ f ∈ tm.invariants, f.eval { state := tc.state, command := [] } = some true) ∧
  (∀ f ∈ tm.transitions, ∃ b, TVal.same (TVal.ofRec tc.previous) (TVal.ofRec tc.state) = some b ∧
    (b = true ∨ f.eval (transEnvOf tc.previous tc.state) = some true))

/-- What `checkInterleavingsTla` reports as held is true of every interleaving TypeScript runs: every state keeps the invariants, and every write that changed the state keeps the
transitions. -/
theorem iheld_sound {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IComplete maxc cmds)
    (h : ∀ tc, TIReach m.translate (cmds.map encFields) tc → ITLAOk m.translate tc) :
    ∀ s v cs prev, IReach m maxc cmds s v cs prev →
      (∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true) ∧
      (Val.deepEq (.obj prev) (.obj s) = true ∨ ∀ r ∈ m.transitions, r.ts (transEnv prev s) = true) := by
  intro s v cs prev hs
  obtain ⟨tc, htc, hs1, hp1, _, _⟩ := ireach_forward hreg hinit hc hs
  obtain ⟨hinv, htr⟩ := h tc htc
  rw [hs1] at hinv
  rw [hs1, hp1] at htr
  refine ⟨fun r hr => Rule.sound r { state := s, command := [] } (hinv r.translate (List.mem_map_of_mem hr)), ?_⟩
  have hsame : TVal.same (TVal.ofRec (encFields prev)) (TVal.ofRec (encFields s)) =
      TVal.same (Val.obj prev).enc (Val.obj s).enc := rfl
  by_cases hdeep : Val.deepEq (.obj prev) (.obj s) = true
  · exact Or.inl hdeep
  · right
    intro r hr
    obtain ⟨b, hb, hf⟩ := htr r.translate (List.mem_map_of_mem hr)
    rw [hsame] at hb
    have hb' := same_sound _ _ hb
    rw [alike_eq] at hb'
    rcases hf with hf | hf
    · exact absurd (hb'.trans hf) hdeep
    · exact Rule.sound r (transEnv prev s) hf

/-- What `checkInterleavingsTla` reports as broken by an invariant is true of the machine: some interleaving reaches a
state that breaks it. -/
theorem ibroken_invariant_sound {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc)
    {tc : TCfg} (ht : TIReach m.translate (cmds.map encFields) tc)
    {f : TForm} (hf : f ∈ m.translate.invariants) (hb : f.eval { state := tc.state, command := [] } = some false) :
    ∃ s v cs prev, IReach m maxc cmds s v cs prev ∧ ∃ r ∈ m.invariants, r.ts { state := s, command := [] } = false := by
  obtain ⟨s, v, cs, prev, hs, hs1, _⟩ := ireach_backward hreg hinit hok tc ht
  rw [hs1] at hb
  obtain ⟨r, hr, hfr⟩ := List.mem_map.mp hf
  subst hfr
  exact ⟨s, v, cs, prev, hs, r, hr, Rule.sound r { state := s, command := [] } hb⟩

/-- What `checkInterleavingsTla` reports as broken by a transition is true of the machine: some interleaving writes a
state that is not the one before it and does not keep the transition. -/
theorem ibroken_transition_sound {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc)
    {tc : TCfg} (ht : TIReach m.translate (cmds.map encFields) tc)
    {f : TForm} (hf : f ∈ m.translate.transitions)
    (hchanged : TVal.same (TVal.ofRec tc.previous) (TVal.ofRec tc.state) = some false)
    (hb : f.eval (transEnvOf tc.previous tc.state) = some false) :
    ∃ s v cs prev, IReach m maxc cmds s v cs prev ∧ Val.deepEq (.obj prev) (.obj s) = false ∧
      ∃ r ∈ m.transitions, r.ts (transEnv prev s) = false := by
  obtain ⟨s, v, cs, prev, hs, hs1, hp1, _⟩ := ireach_backward hreg hinit hok tc ht
  rw [hs1, hp1] at hb hchanged
  obtain ⟨r, hr, hfr⟩ := List.mem_map.mp hf
  subst hfr
  have hsame : TVal.same (TVal.ofRec (encFields prev)) (TVal.ofRec (encFields s)) =
      TVal.same (Val.obj prev).enc (Val.obj s).enc := rfl
  rw [hsame] at hchanged
  have h1 := same_sound _ _ hchanged
  rw [alike_eq] at h1
  exact ⟨s, v, cs, prev, hs, h1, r, hr, Rule.sound r (transEnv prev s) hb⟩

end ChiselTla
