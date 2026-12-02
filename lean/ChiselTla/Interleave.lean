import ChiselTla.Run

/-!
# Copies of a machine sharing one state

`checkInterleavingsTla` runs copies of a machine as processes that share one state. Each copy runs one command: it reads the
state, and then performs the effects that command declared one step at a time, so that the steps of the copies interleave. This
file states what TypeScript does (`checkInterleavings` in `src/interleave.ts`) and what the translated module does (`Begin`, `Run`
and `Next` in `interleavingsToTla`) and proves that the configurations TLC reaches are the configurations TypeScript reaches.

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
states the schemas allow are assumed to be lists of the same fields. An emitted value that is not a record leaves the answer of
the command undefined in the model (`temittedOf`), where the module leaves it in the queue for `QueueOK` to refuse.
-/
namespace ChiselTla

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
def Machine.ians (m : Machine) (s c : Rec) : Option IAns :=
  match m.effects with
  | none =>
    match evalUpd { state := s, command := c } m.update m.carry, m.emit.ts { state := s, command := c } with
    | some s', some (.arr xs) => (emittedOf xs).map (fun em => .now s' em)
    | _, _ => none
  | some ds =>
    match evalEffs { state := s, command := c } ds, m.emit.ts { state := s, command := c } with
    | some rs, some (.arr xs) => (emittedOf xs).map (fun em => .plan (ieffsOf ds rs) em)
    | _, _ => none

def TMachine.tians (tm : TMachine) (t c : TRec) : Option TIAns :=
  match tm.effects with
  | none =>
    match tevalUpd { state := t, command := c } tm.update tm.carry, tm.emit.eval { state := t, command := c } with
    | some t', some (.seq xs) => (temittedOf xs).map (fun em => .now t' em)
    | _, _ => none
  | some ds =>
    match tevalEffs { state := t, command := c } ds, tm.emit.eval { state := t, command := c } with
    | some rs, some (.seq xs) => (temittedOf xs).map (fun em => .plan (tieffsOf ds rs) em)
    | _, _ => none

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
  have hef' : m.translate.effects = m.effects.map (fun ds => ds.map EffDecl.translate) := rfl
  have hemit : m.translate.emit = m.emit.translate := rfl
  have hupd : m.translate.update = m.update.map (fun p => (p.1, p.2.translate)) := rfl
  have hcar : m.translate.carry = m.carry := rfl
  simp only [TMachine.tians, hef', hemit, hupd, hcar] at h
  cases hef : m.effects with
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
          refine ⟨.now r em, by simp [Machine.ians, hef, hr1, hys, hem], ?_⟩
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
          refine ⟨.plan (ieffsOf ds rs) em, by simp [Machine.ians, hef, hrs1, hys, hem], ?_⟩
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
value differs between what the command saw last and the state the effect leaves. -/

/-- Whether an effect writes the field `k`. -/
def fieldChanged (seen after : Rec) (writes : Option (List String)) (k : String) : Bool :=
  match writes with
  | some ws => ws.contains k
  | none =>
    match lookup seen k, lookup after k with
    | some a, some b => !b.deepEq a
    | none, none => false
    | _, _ => true

/-- The state after the effect wrote the fields it changes onto the state `now`. -/
def patched (now seen after : Rec) (writes : Option (List String)) : Rec :=
  now.filterMap (fun kv =>
    if fieldChanged seen after writes kv.1 then (lookup after kv.1).map (fun v => (kv.1, v)) else some kv)

/-- Whether the write changes any field: the version of the state is then a new one. -/
def wrote (now seen after : Rec) (writes : Option (List String)) : Bool :=
  now.any (fun kv => fieldChanged seen after writes kv.1)

/-- `Changed(p, e, k)` of the module. -/
def tchanged (seen after : TRec) (writes : Option (List String)) (k : String) : Option Bool :=
  match writes with
  | some ws => some (ws.contains k)
  | none =>
    match lookup after k, lookup seen k with
    | some a, some b => (TVal.same a b).map (!·)
    | _, _ => none

/-- `Patched(p, e)` of the module. -/
def tpatched (seen after : TRec) (writes : Option (List String)) : TRec → Option TRec
  | [] => some []
  | kv :: rest =>
    match tchanged seen after writes kv.1, tpatched seen after writes rest with
    | some true, some r => (lookup after kv.1).map (fun v => (kv.1, v) :: r)
    | some false, some r => some (kv :: r)
    | _, _ => none

/-- `Wrote(p, e)` of the module. -/
def twrote (seen after : TRec) (writes : Option (List String)) : TRec → Option Bool
  | [] => some false
  | kv :: rest =>
    match tchanged seen after writes kv.1, twrote seen after writes rest with
    | some a, some b => some (a || b)
    | _, _ => none

/-! ### What the module computes of a write is what TypeScript computes -/

theorem lookup_encFields (r : Rec) (k : String) : lookup (encFields r) k = (lookup r k).map Val.enc := by
  rw [encFields_eq]; exact lookup_map Val.enc r k

/-- Where both states hold a field, TLA+ can compare what they hold there (what TLC refuses otherwise). -/
def Comparable (seen after : Rec) : Prop :=
  ∀ k a b, lookup seen k = some a → lookup after k = some b → (TVal.same b.enc a.enc).isSome = true

theorem tchanged_enc (seen after : Rec) (ws : Option (List String)) (k : String)
    (hc : Comparable seen after) (hk : ws = none → (lookup seen k).isSome = true ∧ (lookup after k).isSome = true) :
    tchanged (encFields seen) (encFields after) ws k = some (fieldChanged seen after ws k) := by
  cases ws with
  | some l => simp [tchanged, fieldChanged]
  | none =>
    obtain ⟨h1, h2⟩ := hk rfl
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
    have hcb := hc k a b ha hb
    cases hs : TVal.same b.enc a.enc with
    | none => simp [hs] at hcb
    | some r =>
      have hr := same_sound b a hs
      rw [alike_eq] at hr
      simp [tchanged, fieldChanged, lookup_encFields, ha, hb, hs, hr]

theorem tpatched_enc (seen after : Rec) (ws : Option (List String)) (hc : Comparable seen after) :
    ∀ now : Rec, (∀ kv ∈ now, ws = none → (lookup seen kv.1).isSome = true ∧ (lookup after kv.1).isSome = true) →
      (∀ kv ∈ now, fieldChanged seen after ws kv.1 = true → (lookup after kv.1).isSome = true) →
      tpatched (encFields seen) (encFields after) ws (encFields now) = some (encFields (patched now seen after ws)) ∧
      twrote (encFields seen) (encFields after) ws (encFields now) = some (wrote now seen after ws) := by
  intro now
  induction now with
  | nil => intro _ _; exact ⟨rfl, rfl⟩
  | cons kv rest ih =>
    intro hk hch
    obtain ⟨ih1, ih2⟩ := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx)) (fun x hx => hch x (List.mem_cons_of_mem _ hx))
    have hc1 := tchanged_enc seen after ws kv.1 hc (hk kv (List.mem_cons_self ..))
    obtain ⟨k, v⟩ := kv
    have hpe : patched ((k, v) :: rest) seen after ws = (if fieldChanged seen after ws k = true then
        (Option.map (fun v => (k, v)) (lookup after k)).toList else [(k, v)]) ++ patched rest seen after ws := by
      unfold patched
      by_cases h : fieldChanged seen after ws k = true
      · cases hl : lookup after k <;> simp [List.filterMap_cons, h, hl]
      · simp [List.filterMap_cons, h]
    have hwe : wrote ((k, v) :: rest) seen after ws = (fieldChanged seen after ws k || wrote rest seen after ws) := by
      simp [wrote]
    cases hf : fieldChanged seen after ws k
    · rw [hpe, hwe, hf]
      simp [encFields, tpatched, twrote, hc1, ih1, ih2, hf]
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hch (k, v) (List.mem_cons_self ..) hf)
      rw [hpe, hwe, hf]
      simp [encFields, tpatched, twrote, hc1, ih1, ih2, hf, hw, lookup_encFields]

/-! ### States of one machine: what the schemas promise, as far as a write needs it -/

/-- The states of the machine are lists of the same fields, each named once; where two of them hold a field, a value that is
`deepEqual` to the other is the other (a field is not written two ways), and TLA+ can compare them. -/
def Machine.Regular (m : Machine) : Prop :=
  ∀ s ∈ m.states, ∀ s' ∈ m.states, (s.map Prod.fst).Nodup ∧ s.map Prod.fst = s'.map Prod.fst ∧
    ∀ k a b, lookup s k = some a → lookup s' k = some b →
      (Val.deepEq b a = true → b = a) ∧ (TVal.same b.enc a.enc).isSome = true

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

theorem fieldChanged_cons_ne (seen after : Rec) (ws : Option (List String)) (k k' : String) (v v' : Val) (h : k' ≠ k) :
    fieldChanged ((k, v) :: seen) ((k, v') :: after) ws k' = fieldChanged seen after ws k' := by
  simp [fieldChanged, lookup_cons_ne k k' _ _ h]

theorem fieldsIn_cons_ne : ∀ (xs ys : List (String × Val)) (k : String) (v : Val), (∀ kv ∈ xs, kv.1 ≠ k) →
    fieldsIn xs ((k, v) :: ys) = fieldsIn xs ys := by
  intro xs ys k v
  induction xs with
  | nil => intro _; rfl
  | cons kv rest ih =>
    intro h
    obtain ⟨k', w⟩ := kv
    have hne : k' ≠ k := h (k', w) (List.mem_cons_self ..)
    simp only [fieldsIn, lookup_cons_ne k k' _ _ hne]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem any_congr' {α : Type} (f g : α → Bool) : ∀ l : List α, (∀ x ∈ l, f x = g x) → l.any f = l.any g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    simp only [List.any_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Of two aligned records, `deepEqual` holds exactly when no field changed. -/
theorem deepEq_obj_aligned : ∀ (r r' : Rec), r.map Prod.fst = r'.map Prod.fst → (r.map Prod.fst).Nodup →
    Val.deepEq (.obj r') (.obj r) = !(r.any (fun kv => fieldChanged r r' none kv.1)) := by
  intro r
  induction r with
  | nil =>
    intro r' hk _
    cases r' with
    | nil => rfl
    | cons _ _ => simp at hk
  | cons kv rest ih =>
    intro r' hk hn
    obtain ⟨k, v⟩ := kv
    cases r' with
    | nil => simp at hk
    | cons kv' rest' =>
      obtain ⟨k', v'⟩ := kv'
      simp only [List.map_cons, List.cons.injEq] at hk
      obtain ⟨rfl, hk⟩ := hk
      simp only [List.map_cons, List.nodup_cons] at hn
      obtain ⟨hnot, hn'⟩ := hn
      have hne : ∀ kv ∈ rest', kv.1 ≠ k := by
        intro kv hkv heq
        apply hnot
        rw [hk]
        exact List.mem_map.mpr ⟨kv, hkv, heq⟩
      have hne2 : ∀ kv ∈ rest, kv.1 ≠ k := by
        intro kv hkv heq
        exact hnot (List.mem_map.mpr ⟨kv, hkv, heq⟩)
      have hlen : rest'.length = rest.length := by simpa using congrArg List.length hk.symm
      have hany : rest.any (fun kv => fieldChanged ((k, v) :: rest) ((k, v') :: rest') none kv.1) =
          rest.any (fun kv => fieldChanged rest rest' none kv.1) := by
        apply any_congr'
        intro kv hkv
        rw [fieldChanged_cons_ne _ _ _ _ _ _ _ (hne2 kv hkv)]
      have ihr := ih rest' hk hn'
      simp only [Val.deepEq, List.length_cons, hlen, fieldsIn, lookup_cons_self, List.any_cons, hany,
        fieldsIn_cons_ne rest' rest k v hne]
      simp only [Val.deepEq, hlen] at ihr
      simp [fieldChanged, lookup_cons_self] at *
      simp_all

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

theorem filterMap_congr' {α β : Type} (f g : α → Option β) : ∀ l : List α, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    simp only [List.filterMap_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- An effect that leaves a state, written over the state it came from, leaves that state (where what is `deepEqual` is equal). -/
theorem patched_now : ∀ (r r' : Rec), r.map Prod.fst = r'.map Prod.fst → (r.map Prod.fst).Nodup →
    (∀ k a b, lookup r k = some a → lookup r' k = some b → Val.deepEq b a = true → b = a) →
    patched r r r' none = r' := by
  intro r
  induction r with
  | nil =>
    intro r' hk _ _
    cases r' with
    | nil => rfl
    | cons _ _ => simp at hk
  | cons kv rest ih =>
    intro r' hk hn hreg
    obtain ⟨k, v⟩ := kv
    cases r' with
    | nil => simp at hk
    | cons kv' rest' =>
      obtain ⟨k', v'⟩ := kv'
      simp only [List.map_cons, List.cons.injEq] at hk
      obtain ⟨rfl, hk'⟩ := hk
      simp only [List.map_cons, List.nodup_cons] at hn
      obtain ⟨hnot, hn'⟩ := hn
      have hne : ∀ kv ∈ rest, kv.1 ≠ k := by
        intro kv hkv heq
        exact hnot (List.mem_map.mpr ⟨kv, hkv, heq⟩)
      have htail : (List.filterMap (fun kv => if fieldChanged ((k, v) :: rest) ((k, v') :: rest') none kv.1 then
            (lookup ((k, v') :: rest') kv.1).map (fun w => (kv.1, w)) else some kv) rest) = patched rest rest rest' none := by
        unfold patched
        apply filterMap_congr'
        intro kv hkv
        rw [fieldChanged_cons_ne _ _ _ _ _ _ _ (hne kv hkv), lookup_cons_ne _ _ _ _ (hne kv hkv)]
      have ih' := ih rest' hk' hn' (by
        intro k2 a b ha hb
        have hmem := lookup_some_mem rest k2 a ha
        have hne2 : k2 ≠ k := fun h => hnot (h ▸ hmem)
        exact hreg k2 a b (by rw [lookup_cons_ne _ _ _ _ hne2]; exact ha) (by rw [lookup_cons_ne _ _ _ _ hne2]; exact hb))
      have hhead := hreg k v v' (lookup_cons_self _ _ _) (lookup_cons_self _ _ _)
      have key := htail.trans ih'
      have hfc : fieldChanged ((k, v) :: rest) ((k, v') :: rest') none k = !(v'.deepEq v) := by
        simp [fieldChanged, lookup_cons_self]
      unfold patched
      simp only [List.filterMap_cons, hfc, key]
      by_cases hd : v'.deepEq v = true
      · have := hhead hd
        subst this
        simp [hd]
      · simp [hd, lookup_cons_self]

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

/-- Every field an effect declares it writes is a field of the state: `checkInterleavings` throws at the command's entry
otherwise (`Effect … writes …, which the state does not have`), so no configuration follows. -/
def WritesKnown (s : Rec) (x : IEff) : Prop :=
  ∀ ws, x.writes = some ws → ∀ k ∈ ws, k ∈ s.map Prod.fst

/-- The configurations `checkInterleavings` reaches: the shared state, its version, the copies, and the state before the last write
(what a transition is read of). The commands the copies start with are `cmds`; a copy runs at most `maxc` commands, and what a
command emits are commands of the machine (`checkInterleavings` parses them, and throws otherwise). -/
inductive IReach (m : Machine) (maxc : Nat) (cmds : List Rec) : Rec → Nat → List SCopy → Rec → Prop
  | init {s : Rec} : s ∈ m.initial → IReach m maxc cmds s 0 (cmds.map (fun c => SCopy.idle [c] 0)) s
  /-- A command that declares the next state: it is written at once. -/
  | now {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {c : Rec} {rest : List Rec} {n : Nat} {s' : Rec}
      {em : List Rec} :
      IReach m maxc cmds s v cs prev → cs[p]? = some (.idle (c :: rest) n) → n < maxc → m.ians s c = some (.now s' em) →
      (∀ e ∈ em, e ∈ m.commands) → s' ∈ m.states → patched s s s' none ∈ m.states →
      IReach m maxc cmds (patched s s s' none) (v + if wrote s s s' none then 1 else 0)
        (cs.set p (SCopy.after (rest ++ em) (n + 1))) s
  /-- A command that declares effects, none of them: it finishes having read the state. -/
  | empty {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {c : Rec} {rest : List Rec} {n : Nat} {em : List Rec} :
      IReach m maxc cmds s v cs prev → cs[p]? = some (.idle (c :: rest) n) → n < maxc → m.ians s c = some (.plan [] em) →
      (∀ e ∈ em, e ∈ m.commands) →
      IReach m maxc cmds s v (cs.set p (SCopy.after (rest ++ em) (n + 1))) prev
  /-- A command that declares effects: it reads the state and the version. -/
  | start {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {c : Rec} {rest : List Rec} {n : Nat} {e : IEff}
      {es : List IEff} {em : List Rec} :
      IReach m maxc cmds s v cs prev → cs[p]? = some (.idle (c :: rest) n) → n < maxc →
      m.ians s c = some (.plan (e :: es) em) → (∀ e ∈ em, e ∈ m.commands) →
      (∀ x ∈ e :: es, x.state ∈ m.states) → (∀ x ∈ e :: es, WritesKnown s x) →
      IReach m maxc cmds s v (cs.set p (.running (e :: es) 0 s v em rest (n + 1))) prev
  /-- The effect declares `ifUnchanged` and the state has changed since the command read it: the copy is refused. -/
  | refuse {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {plan : List IEff} {pc : Nat} {seen : Rec}
      {rv : Nat} {em : List Rec} {q : List Rec} {n : Nat} {e : IEff} :
      IReach m maxc cmds s v cs prev → cs[p]? = some (.running plan pc seen rv em q n) → plan[pc]? = some e →
      e.ifUnchanged = true → v ≠ rv →
      IReach m maxc cmds s v (cs.set p .refused) prev
  /-- The effect is written onto the state as it is now. -/
  | write {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} {p : Nat} {plan : List IEff} {pc : Nat} {seen : Rec}
      {rv : Nat} {em : List Rec} {q : List Rec} {n : Nat} {e : IEff} :
      IReach m maxc cmds s v cs prev → cs[p]? = some (.running plan pc seen rv em q n) → plan[pc]? = some e →
      ¬ (e.ifUnchanged = true ∧ v ≠ rv) → patched s seen e.state e.writes ∈ m.states →
      IReach m maxc cmds (patched s seen e.state e.writes) (v + if wrote s seen e.state e.writes then 1 else 0)
        (cs.set p (if pc + 1 = plan.length then SCopy.after (q ++ em) n else .running plan (pc + 1) e.state rv em q n)) s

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
inductive TIReach (tm : TMachine) (cmds : List TRec) : TCfg → Prop
  | init {t : TRec} : t ∈ tm.initial →
      TIReach tm cmds ⟨t, t, 0, cmds.map (fun c => ⟨"idle", 0, t, [], 0, [c], [], 0⟩)⟩
  | now {cfg : TCfg} {p : Nat} {tc : TCopy} {c : TRec} {rest : List TRec} {t' : TRec} {em : List TRec} {b : Bool} :
      TIReach tm cmds cfg → cfg.copies[p]? = some tc → tc.status = "idle" → tc.queue = c :: rest →
      tm.tians cfg.state c = some (.now t' em) → TVal.same (TVal.ofRec t') (TVal.ofRec cfg.state) = some b →
      TIReach tm cmds ⟨t', cfg.state, cfg.version + (if b then 0 else 1),
        cfg.copies.set p (tc.settle (rest ++ em) (tc.started + 1))⟩
  | empty {cfg : TCfg} {p : Nat} {tc : TCopy} {c : TRec} {rest : List TRec} {em : List TRec} :
      TIReach tm cmds cfg → cfg.copies[p]? = some tc → tc.status = "idle" → tc.queue = c :: rest →
      tm.tians cfg.state c = some (.plan [] em) →
      TIReach tm cmds { cfg with copies := cfg.copies.set p (tc.settle (rest ++ em) (tc.started + 1)) }
  | start {cfg : TCfg} {p : Nat} {tc : TCopy} {c : TRec} {rest : List TRec} {es : List TIEff} {em : List TRec} :
      TIReach tm cmds cfg → cfg.copies[p]? = some tc → tc.status = "idle" → tc.queue = c :: rest →
      tm.tians cfg.state c = some (.plan es em) → es ≠ [] →
      TIReach tm cmds { cfg with
        copies := cfg.copies.set p ⟨"running", 0, cfg.state, es, cfg.version, rest, em, tc.started + 1⟩ }
  | refuse {cfg : TCfg} {p : Nat} {tc : TCopy} {e : TIEff} :
      TIReach tm cmds cfg → cfg.copies[p]? = some tc → tc.status = "running" → tc.plan[tc.pc]? = some e →
      e.ifUnchanged = true → cfg.version ≠ tc.readVersion →
      TIReach tm cmds { cfg with copies := cfg.copies.set p { tc with status := "refused", queue := [], emits := [] } }
  | write {cfg : TCfg} {p : Nat} {tc : TCopy} {e : TIEff} {seen t' : TRec} {w : Bool} :
      TIReach tm cmds cfg → cfg.copies[p]? = some tc → tc.status = "running" → tc.plan[tc.pc]? = some e →
      ¬ (e.ifUnchanged = true ∧ cfg.version ≠ tc.readVersion) → tc.seen = some seen →
      tpatched seen e.state e.writes cfg.state = some t' → twrote seen e.state e.writes cfg.state = some w →
      TIReach tm cmds ⟨t', cfg.state, cfg.version + (if w then 1 else 0),
        cfg.copies.set p tc.advance⟩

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
  induction h with
  | init hs =>
    refine ⟨hinit _ hs, hinit _ hs, ?_⟩
    intro c hc
    obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hc
    trivial
  | @now s v cs prev p c rest n s' em _ hcs hn ha hem hs' hns ih =>
    obtain ⟨h1, _, h3⟩ := ih
    refine ⟨hns, h1, fun c' hc' => ?_⟩
    rcases List.mem_or_eq_of_mem_set hc' with h | h
    · exact h3 c' h
    · subst h; exact SCopy.after_good m _ _
  | @empty s v cs prev p c rest n em _ hcs hn ha hem ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1, h2, fun c' hc' => ?_⟩
    rcases List.mem_or_eq_of_mem_set hc' with h | h
    · exact h3 c' h
    · subst h; exact SCopy.after_good m _ _
  | @start s v cs prev p c rest n e es em _ hcs hn ha hem hall _ ih =>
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
  | @write s v cs prev p plan pc seen rv em q n e _ hcs hpl hnr hns ih =>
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

theorem keys_isSome {r r' : Rec} (h : r.map Prod.fst = r'.map Prod.fst) {kv : String × Val} (hkv : kv ∈ r) :
    (lookup r' kv.1).isSome = true :=
  lookup_isSome_of_mem r' kv.1 (h ▸ List.mem_map_of_mem (f := Prod.fst) hkv)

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
  obtain ⟨hn, hk, hf⟩ := hreg s hs s' hs'
  have hcmp : Comparable s s' := fun k a b ha hb => (hf k a b ha hb).2
  show TVal.same (Val.obj s').enc (Val.obj s).enc = _
  rw [same_enc]
  cases s with
  | nil =>
    cases s' with
    | nil => simp [Val.tkind, Val.enc, TVal.ofRec, encFields, TVal.compat]
    | cons _ _ => simp at hk
  | cons x xs =>
    cases s' with
    | nil => simp at hk
    | cons y ys =>
      have hc := tfieldsCompat_enc (x :: xs) (y :: ys) (by rw [← hk]; exact hn) hcmp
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

/-- What the translation validation checks of the answers of a command: wherever TypeScript answers, the module answers the
same. -/
def Machine.IComplete (m : Machine) (maxc : Nat) (cmds : List Rec) : Prop :=
  ∀ s v cs prev, IReach m maxc cmds s v cs prev → ∀ c a, m.ians s c = some a →
    m.translate.tians (encFields s) (encFields c) = some a.enc

theorem getElem?_map_enc {cmds : List Rec} {p : Nat} {c : Rec} (h : cmds[p]? = some c) :
    (cmds.map encFields)[p]? = some (encFields c) := by
  simp [List.getElem?_map, h]

/-- Every configuration TypeScript reaches is the writing of one TLC reaches, once the validation passes. -/
theorem ireach_forward {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hc : m.IComplete maxc cmds) {s : Rec} {v : Nat} {cs : List SCopy} {prev : Rec} (h : IReach m maxc cmds s v cs prev) :
    ∃ tc, TIReach m.translate (cmds.map encFields) tc ∧ CfgRel s v cs prev tc := by
  induction h with
  | init hs =>
    exact ⟨_, TIReach.init (List.mem_map_of_mem hs), rfl, rfl, rfl, CopiesRel.init cmds _⟩
  | @now s v cs prev p c rest n s' em hr hcs hn ha hem hs' hns ih =>
    obtain ⟨tc, htc, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hstat, hq, hstd⟩ := hrel
    have hgood := hr.good hinit
    have hta := hc _ _ _ _ hr c _ ha
    have hsame := same_states hreg hgood.1 hs'
    have hpat := patched_now s s' (hreg s hgood.1 s' hs').2.1 (hreg s hgood.1 s' hs').1
      (fun k a b ha hb => ((hreg s hgood.1 s' hs').2.2 k a b ha hb).1)
    have hwr : wrote s s s' none = !(Val.deepEq (.obj s') (.obj s)) := by
      rw [wrote, deepEq_obj_aligned s s' (hreg s hgood.1 s' hs').2.1 (hreg s hgood.1 s' hs').1]
      simp
    refine ⟨_, TIReach.now (b := Val.deepEq (.obj s') (.obj s)) htc htcp hstat hq
      (by rw [hst]; exact hta) (by rw [hst]; exact hsame), ?_⟩
    refine ⟨?_, hst, ?_, ?_⟩
    · show encFields s' = encFields (patched s s s' none)
      rw [hpat]
    · show tc.version + _ = v + _
      rw [hve, hwr]
      cases Val.deepEq (.obj s') (.obj s) <;> simp
    · exact hcr.set (SCopy.rel_settle' tcp _ _ rest em rfl (by rw [hstd]))
  | @empty s v cs prev p c rest n em hr hcs hn ha hem ih =>
    obtain ⟨tc, htc, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hstat, hq, hstd⟩ := hrel
    have hta := hc _ _ _ _ hr c _ ha
    refine ⟨_, TIReach.empty htc htcp hstat hq (by rw [hst]; exact hta), ?_⟩
    exact ⟨hst, hpr, hve, hcr.set (SCopy.rel_settle' tcp _ _ rest em rfl (by rw [hstd]))⟩
  | @start s v cs prev p c rest n e es em hr hcs hn ha hem hall _ ih =>
    obtain ⟨tc, htc, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hstat, hq, hstd⟩ := hrel
    have hta := hc _ _ _ _ hr c _ ha
    refine ⟨_, TIReach.start htc htcp hstat hq (by rw [hst]; exact hta) (by simp), ?_⟩
    refine ⟨hst, hpr, hve, hcr.set ?_⟩
    refine ⟨rfl, rfl, rfl, hve, ?_, rfl, rfl, by rw [hstd]⟩
    simp [TCopy.seen, hst]
  | @refuse s v cs prev p plan pc seen rv em q n e hr hcs hpl hif hne ih =>
    obtain ⟨tc, htc, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hrel
    refine ⟨_, TIReach.refuse (e := e.enc) htc htcp hs1 ?_ hif (by rw [hve, hs4]; exact hne), ?_⟩
    · rw [hs2, hs3]; simp [List.getElem?_map, hpl]
    · exact ⟨hst, hpr, hve, hcr.set rfl⟩
  | @write s v cs prev p plan pc seen rv em q n e hr hcs hpl hnr hns ih =>
    obtain ⟨tc, htc, hst, hpr, hve, hcr⟩ := ih
    obtain ⟨tcp, htcp, hrel⟩ := hcr.get hcs
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hrel
    have hgood := hr.good hinit
    have hrun := hgood.2.2 _ (List.mem_of_getElem? hcs)
    simp only [CopyGood] at hrun
    obtain ⟨hseen, hplan⟩ := hrun
    have hes : e.state ∈ m.states := hplan e (List.mem_of_getElem? hpl)
    obtain ⟨hnd, hk, hf⟩ := hreg seen hseen e.state hes
    obtain ⟨hnd2, hk2, hf2⟩ := hreg s hgood.1 e.state hes
    obtain ⟨hnd3, hk3, hf3⟩ := hreg s hgood.1 seen hseen
    have hcmp : Comparable seen e.state := fun k a b ha hb => (hf k a b ha hb).2
    have hkeys : ∀ kv ∈ s, (lookup seen kv.1).isSome = true ∧ (lookup e.state kv.1).isSome = true :=
      fun kv hkv => ⟨keys_isSome hk3 hkv, keys_isSome hk2 hkv⟩
    obtain ⟨hp1, hp2⟩ := tpatched_enc seen e.state e.writes hcmp s (fun kv hkv _ => hkeys kv hkv)
      (fun kv hkv _ => (hkeys kv hkv).2)
    refine ⟨_, TIReach.write (e := e.enc) (seen := encFields seen) (t' := encFields (patched s seen e.state e.writes))
      (w := wrote s seen e.state e.writes) htc htcp hs1 ?_ ?_ hs5 ?_ ?_, ?_⟩
    · rw [hs2, hs3]; simp [List.getElem?_map, hpl]
    · rw [hve, hs4]; exact hnr
    · rw [hst]; exact hp1
    · rw [hst]; exact hp2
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
    ∀ ws, e.writes = some ws → ∀ k ∈ ws, k ∈ tc.state.map Prod.fst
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

/-- Every configuration TLC reaches, once `StateOK`, `PlanOK`, `QueueOK` and `Budget` hold of all of them, is the writing of one
TypeScript reaches. -/
theorem ireach_backward {m : Machine} {maxc : Nat} {cmds : List Rec} (hreg : m.Regular) (hinit : ∀ s ∈ m.initial, s ∈ m.states)
    (hok : ∀ tc, TIReach m.translate (cmds.map encFields) tc → TOk m.translate maxc tc) :
    ∀ tc, TIReach m.translate (cmds.map encFields) tc →
      ∃ s v cs prev, IReach m maxc cmds s v cs prev ∧ CfgRel s v cs prev tc := by
  intro tc h
  induction h with
  | init ht =>
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp ht
    subst hse
    exact ⟨s, 0, _, s, IReach.init hs, rfl, rfl, rfl, CopiesRel.init cmds _⟩
  | @now cfg p tcp c rest t' em b hr hcp hst hq hta hsame ih =>
    obtain ⟨s, v, cs, prev, hrs, hs, hpr, hve, hcr⟩ := ih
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
    have hbud := (hok _ hr).budget tcp (List.mem_of_getElem? hcp)
    have hn : n < maxc := Nat.lt_of_not_le (fun hge => hbud ⟨hst, by rw [hn0]; exact hge⟩)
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
      have hgood := hrs.good hinit
      have hokn := hok _ (TIReach.now hr hcp hst hq hta hsame)
      have hs'm : s' ∈ m.states := mem_states_of_enc hokn.state
      have hpat := patched_now s s' (hreg s hgood.1 s' hs'm).2.1 (hreg s hgood.1 s' hs'm).1
        (fun k a b ha hb => ((hreg s hgood.1 s' hs'm).2.2 k a b ha hb).1)
      have hwr : wrote s s s' none = !(Val.deepEq (.obj s') (.obj s)) := by
        rw [wrote, deepEq_obj_aligned s s' (hreg s hgood.1 s' hs'm).2.1 (hreg s hgood.1 s' hs'm).1]
        simp
      have hb : b = Val.deepEq (.obj s') (.obj s) := by
        have := same_states hreg hgood.1 hs'm
        rw [hs] at hsame
        rw [this] at hsame
        exact (Option.some.inj hsame).symm
      have hem0 : ∀ e ∈ em0, e ∈ m.commands := by
        intro e he
        have hmem := mem_set_self (tcp.settle (List.map encFields rest0 ++ List.map encFields em0) (tcp.started + 1)) hcp
        have := (hokn.queue _ hmem).1 (encFields e) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem he)))
        exact mem_commands_of_enc this
      refine ⟨_, _, _, s, IReach.now hrs hscp hn ha hem0 hs'm (by rw [hpat]; exact hs'm), ?_⟩
      refine ⟨?_, ?_, ?_, hcr.set (SCopy.rel_settle' tcp _ _ rest0 em0 rfl (by rw [hn0]))⟩
      · show encFields s' = encFields (patched s s s' none)
        rw [hpat]
      · exact hs
      · show cfg.version + _ = v + _
        rw [hve, hwr, hb]
        cases Val.deepEq (.obj s') (.obj s) <;> simp
  | @empty cfg p tcp c rest em hr hcp hst hq hta ih =>
    obtain ⟨s, v, cs, prev, hrs, hs, hpr, hve, hcr⟩ := ih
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
    have hbud := (hok _ hr).budget tcp (List.mem_of_getElem? hcp)
    have hn : n < maxc := Nat.lt_of_not_le (fun hge => hbud ⟨hst, by rw [hn0]; exact hge⟩)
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
      have hokn := hok _ (TIReach.empty hr hcp hst hq hta)
      have hem0 : ∀ e ∈ em0, e ∈ m.commands := by
        intro e he
        have hmem := mem_set_self (tcp.settle (List.map encFields rest0 ++ List.map encFields em0) (tcp.started + 1)) hcp
        have := (hokn.queue _ hmem).1 (encFields e) (List.mem_append.mpr (Or.inr (List.mem_map_of_mem he)))
        exact mem_commands_of_enc this
      exact ⟨s, v, _, prev, IReach.empty hrs hscp hn ha hem0, hs, hpr, hve,
        hcr.set (SCopy.rel_settle' tcp _ _ rest0 em0 rfl (by rw [hn0]))⟩
  | @start cfg p tcp c rest es em hr hcp hst hq hta hne ih =>
    obtain ⟨s, v, cs, prev, hrs, hs, hpr, hve, hcr⟩ := ih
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
    have hbud := (hok _ hr).budget tcp (List.mem_of_getElem? hcp)
    have hn : n < maxc := Nat.lt_of_not_le (fun hge => hbud ⟨hst, by rw [hn0]; exact hge⟩)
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
        have hokn := hok _ (TIReach.start hr hcp hst hq hta hne)
        have hmem := mem_set_self (⟨"running", 0, cfg.state, es, cfg.version, List.map encFields rest0, List.map encFields em0,
          tcp.started + 1⟩ : TCopy) hcp
        have hem0 : ∀ e ∈ em0, e ∈ m.commands := by
          intro e he
          exact mem_commands_of_enc ((hokn.queue _ hmem).2 (encFields e) (List.mem_map_of_mem he))
        have hall : ∀ x ∈ e :: es', x.state ∈ m.states := by
          intro x hx
          exact mem_states_of_enc ((hokn.plan _ hmem (IEff.enc x) (by rw [← hes]; exact List.mem_map_of_mem hx)).1)
        have hwk : ∀ x ∈ e :: es', WritesKnown s x := by
          intro x hx ws hws k hk
          have := (hokn.plan _ hmem (IEff.enc x) (by rw [← hes]; exact List.mem_map_of_mem hx)).2 ws hws k hk
          rw [hs] at this
          simpa [encFields_keys] using this
        refine ⟨s, v, _, prev, IReach.start hrs hscp hn ha hem0 hall hwk, hs, hpr, hve, hcr.set ?_⟩
        refine ⟨rfl, ?_, rfl, ?_, ?_, rfl, rfl, ?_⟩
        · rw [← hes]
        · exact hve
        · simp [TCopy.seen, hs]
        · rw [hn0]
  | @refuse cfg p tcp e hr hcp hst hpl hif hne ih =>
    obtain ⟨s, v, cs, prev, hrs, hs, hpr, hve, hcr⟩ := ih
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
    exact ⟨s, v, _, prev, IReach.refuse hrs hscp he0 hif (by rw [← hve, ← h3]; exact hne), hs, hpr, hve, hcr.set rfl⟩
  | @write cfg p tcp e seen t' w hr hcp hst hpl hnr hseen hp hw ih =>
    obtain ⟨s, v, cs, prev, hrs, hs, hpr, hve, hcr⟩ := ih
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
    have hgood := hrs.good hinit
    have hrun := hgood.2.2 _ (List.mem_of_getElem? hscp)
    simp only [CopyGood] at hrun
    obtain ⟨hsseen, hplan⟩ := hrun
    have hes : e0.state ∈ m.states := hplan e0 (List.mem_of_getElem? he0)
    obtain ⟨hnd2, hk2, hf2⟩ := hreg s hgood.1 e0.state hes
    obtain ⟨hnd3, hk3, hf3⟩ := hreg s hgood.1 sseen hsseen
    obtain ⟨hnd, hk, hf⟩ := hreg sseen hsseen e0.state hes
    have hcmp : Comparable sseen e0.state := fun k a b ha hb => (hf k a b ha hb).2
    have hkeys : ∀ kv ∈ s, (lookup sseen kv.1).isSome = true ∧ (lookup e0.state kv.1).isSome = true :=
      fun kv hkv => ⟨keys_isSome hk3 hkv, keys_isSome hk2 hkv⟩
    obtain ⟨hp1, hp2⟩ := tpatched_enc sseen e0.state e0.writes hcmp s (fun kv hkv _ => hkeys kv hkv)
      (fun kv hkv _ => (hkeys kv hkv).2)
    have hp' := hp
    have hw' := hw
    rw [hs] at hp' hw'
    have ht' : t' = encFields (patched s sseen e0.state e0.writes) := by
      simp only [IEff.enc] at hp'; rw [hp1] at hp'; exact (Option.some.inj hp').symm
    have hwe : w = wrote s sseen e0.state e0.writes := by
      simp only [IEff.enc] at hw'; rw [hp2] at hw'; exact (Option.some.inj hw').symm
    have hokn := hok _ (TIReach.write hr hcp hst hpl hnr hseen hp hw)
    have hpm : patched s sseen e0.state e0.writes ∈ m.states := by
      apply mem_states_of_enc
      rw [← ht']
      exact hokn.state
    refine ⟨_, _, _, s, IReach.write hrs hscp he0 (by simpa [IEff.enc, hve, h3] using hnr) hpm, ?_⟩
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
