import ChiselTla.PairedStep

/-!
# Transitions that pair the entries of a record by their key

`Compiler.paired` of `src/tla.ts` writes, for `each: { path }` over a record (an object whose keys are the elements, with no `by`), the entries of the states before
and after as `before[key]` and `after[key]` and holds the transition to every key both records have:
`\A key \in (DOMAIN before \cap DOMAIN after): before[key] = after[key] \/ (rule)`. `refusedBy` of `src/world.ts` pairs the same entries by looking the key up in
the other record. A key of a record is unique, so there is no uniqueness to hold and no key to compare: the pairing is `lookup`. The translator refuses `by` over a
record (`refusedBy` would then pair by that field, which no key of the record stands for).

The empty record is `<<>>` in the text (the empty function; `{{}}` is a set and has no `DOMAIN`), and `Val.enc` writes it as `emptyObject`: both have no field, which
`recFields` reads alike.
-/

namespace ChiselTla

/-! ## The fields of a record, in TLA+ -/

/-- The entries of a record as TLA+ holds them: the fields of a function, none for the empty function (`<<>>`, or `{{}}` in the encoding of `Val.enc`). -/
def recFields : TVal → Option (List (String × TVal))
  | .record fs => some fs
  | .emptyObject => some []
  | .seq [] => some []
  | _ => none

theorem recFields_ofRec (fs : List (String × TVal)) : recFields (TVal.ofRec fs) = some fs := by
  cases fs <;> rfl

/-- `\A key \in keys: f(key)`. -/
def keysAll (f : String → Option Bool) : List String → Option Bool
  | [] => some true
  | k :: ks =>
    match f k, keysAll f ks with
    | some a, some b => some (a && b)
    | _, _ => none

theorem keysAll_some {f : String → Option Bool} {g : String → Bool} :
    ∀ {l : List String}, (∀ k ∈ l, f k = some (g k)) → keysAll f l = some (l.all g) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons k ks ih =>
    intro h
    have h1 := h k (List.mem_cons_self ..)
    have h2 := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp [keysAll, h1, h2]

/-! ## The source: `refusedBy` over a record -/

/-- Whether the step keeps a transition paired by the keys of a record, once the two states differ: every entry that has a partner under its key in the other record
did not change or keeps the rule. -/
def pairedRecOk (keeps : Val → Val → Bool) (bs as : List (String × Val)) : Bool :=
  bs.all (fun r =>
    match lookup as r.1 with
    | none => true
    | some y => Val.deepEq r.2 y || keeps r.2 y)

/-! ## TLA+: `Compiler.paired` of a record -/

/-- `\A key \in (DOMAIN b \cap DOMAIN a): b[key] = a[key] \/ rule`. -/
def tPairedRec (rule : TVal → TVal → Option Bool) (bs as : List (String × TVal)) : Option Bool :=
  keysAll (fun k =>
    match lookup bs k, lookup as k with
    | some x, some y =>
      match TVal.same x y with
      | some true => some true
      | some false => rule x y
      | none => none
    | _, _ => none) ((bs.map (·.1)).filter (fun k => (lookup as k).isSome))

theorem lookup_of_mem {α : Type} :
    ∀ {bs : List (String × α)}, (bs.map (·.1)).Nodup → ∀ {k : String} {x : α}, (k, x) ∈ bs → lookup bs k = some x := by
  intro bs
  induction bs with
  | nil => intro _ k x h; simp at h
  | cons p rest ih =>
    obtain ⟨k0, v0⟩ := p
    intro hnd k x hmem
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [lookup]
    · have hne : k0 ≠ k := fun heq => hnd.1 (List.mem_map.mpr ⟨(k, x), h, heq.symm⟩)
      simp [lookup, hne, ih hnd.2 h]

/-- `Compiler.paired` of a record, as TLC evaluates it, is `refusedBy`'s pairing of the entries by their key, when the keys of the first record are distinct, the two
entries of one key are of one kind TLC can compare, and TLC evaluates the rule on every such pair the way TypeScript does. -/
theorem tPairedRec_eq {rule : TVal → TVal → Option Bool} {keeps : Val → Val → Bool} {bs as : List (String × Val)}
    (hnd : (bs.map (·.1)).Nodup)
    (hce : ∀ r ∈ bs, ∀ y, lookup as r.1 = some y → r.2.tkind = y.tkind ∧ r.2.enc.compat y.enc = true)
    (hr : ∀ r ∈ bs, ∀ y, lookup as r.1 = some y → rule r.2.enc y.enc = some (keeps r.2 y)) :
    tPairedRec rule (encFields bs) (encFields as) = some (pairedRecOk keeps bs as) := by
  let g : String → Bool := fun k =>
    match lookup bs k, lookup as k with
    | some x, some y => Val.deepEq x y || keeps x y
    | _, _ => true
  have hk : (encFields bs).map (·.1) = bs.map (·.1) := by simp [encFields_eq]
  unfold tPairedRec
  rw [hk]
  refine (keysAll_some (g := g) ?_).trans ?_
  · intro k hk'
    obtain ⟨hkb, hsome⟩ := List.mem_filter.mp hk'
    obtain ⟨⟨k', x⟩, hmem, rfl⟩ := List.mem_map.mp hkb
    have hb := lookup_of_mem hnd hmem
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (by simpa [encFields_eq, lookup_map] using hsome)
    have hy' : lookup as k' = some y := by simpa [encFields_eq, lookup_map] using hy
    simp only [encFields_eq, lookup_map, g, hb, hy', Option.map_some]
    obtain ⟨hkind, hcompat⟩ := hce (k', x) hmem y hy'
    rw [same_enc, if_pos ⟨hkind, hcompat⟩]
    cases hd : Val.deepEq x y <;> simp [hr (k', x) hmem y hy']
  · congr 1
    unfold pairedRecOk
    have hfilter : ((bs.map (·.1)).filter (fun k => (lookup (encFields as) k).isSome)).all g = (bs.map (·.1)).all g := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, List.mem_filter]
      constructor
      · intro h k hk'
        by_cases hs : (lookup (encFields as) k).isSome = true
        · exact h k ⟨hk', hs⟩
        · have : lookup as k = none := by
            cases hl : lookup as k with
            | none => rfl
            | some y => exact absurd (by simp [encFields_eq, lookup_map, hl]) hs
          simp [g, this]
      · intro h k hk'; exact h k hk'.1
    rw [hfilter, List.all_map]
    refine all_congr_mem (fun r hr' => ?_)
    obtain ⟨k, x⟩ := r
    simp only [Function.comp_apply, g, lookup_of_mem hnd hr']
    cases lookup as k <;> rfl

/-! ## A paired transition over a record on two states -/

/-- `each: { path }` over a record with the rule: the rule reads `before` and `after`, the two entries of one key. -/
structure PairedRecRule where
  rule : Rule
  path : List String

structure TPairedRecRule where
  rule : TForm
  path : List String

def PairedRecRule.translate (q : PairedRecRule) : TPairedRecRule := ⟨q.rule.translate, q.path⟩

/-- The entries the record at the path holds in a state; none where the state holds no record there. -/
def PairedRecRule.entries (q : PairedRecRule) (s : Rec) : List (String × Val) :=
  match (Val.obj s).get q.path with
  | some (.obj fs) => fs
  | _ => []

/-- `refusedBy` for a transition that pairs the entries of a record: a step that leaves the state as it was is not held to it. -/
def PairedRecRule.ok (q : PairedRecRule) (p s : Rec) : Bool :=
  Val.deepEq (.obj p) (.obj s) ||
    pairedRecOk (fun was is => q.rule.ts (pairEnv was is)) (q.entries p) (q.entries s)

/-- What TLC evaluates of the paired formula in the scope of `Trans_i`. -/
def TPairedRecRule.eval (q : TPairedRecRule) (e : TEnv) : Option Bool :=
  match (e.read ⟨.local "before", q.path⟩).bind recFields, (e.read ⟨.local "after", q.path⟩).bind recFields with
  | some xs, some ys => tPairedRec (fun x y => q.rule.eval (pairTEnv x y)) xs ys
  | _, _ => none

/-- The clause of `Trans_i`: `previous = state \/ formula`. -/
def TPairedRecRule.clause (q : TPairedRecRule) (tp t : TRec) : Prop :=
  ∃ b, TVal.same (TVal.ofRec tp) (TVal.ofRec t) = some b ∧ (b = true ∨ q.eval (transEnvOf tp t) = some true)

/-- What the states and the rule must keep for the two to agree. -/
structure PairedRecRegular (q : PairedRecRule) (p s : Rec) (bs as : List (String × Val)) : Prop where
  before : (Val.obj p).get q.path = some (.obj bs)
  after : (Val.obj s).get q.path = some (.obj as)
  distinct : (bs.map (·.1)).Nodup
  elements : ∀ r ∈ bs, ∀ y, lookup as r.1 = some y → r.2.tkind = y.tkind ∧ r.2.enc.compat y.enc = true
  defined : ∀ r ∈ bs, ∀ y, lookup as r.1 = some y → ∃ b, q.rule.translate.eval (pairTEnv r.2.enc y.enc) = some b
  states : TVal.same (TVal.ofRec (encFields p)) (TVal.ofRec (encFields s)) = some (Val.deepEq (.obj p) (.obj s))

theorem paired_rec_eval {q : PairedRecRule} {p s : Rec} {bs as : List (String × Val)} (h : PairedRecRegular q p s bs as) :
    q.translate.eval (transEnvOf (encFields p) (encFields s)) =
      some (pairedRecOk (fun was is => q.rule.ts (pairEnv was is)) bs as) := by
  have hb : (TVal.ofRec (encFields p)).get q.path = some (Val.obj bs).enc := by
    have := get_enc q.path (Val.obj p)
    rw [h.before] at this
    simp only [Option.map_some] at this
    rw [show (TVal.ofRec (encFields p)) = (Val.obj p).enc from rfl, ← this]
  have ha : (TVal.ofRec (encFields s)).get q.path = some (Val.obj as).enc := by
    have := get_enc q.path (Val.obj s)
    rw [h.after] at this
    simp only [Option.map_some] at this
    rw [show (TVal.ofRec (encFields s)) = (Val.obj s).enc from rfl, ← this]
  simp only [PairedRecRule.translate, TPairedRecRule.eval, TEnv.read, transEnvOf, lookup, if_true, Option.bind_some, hb, ha]
  rw [if_neg (by decide)]
  simp only [lookup, if_true, Option.bind_some, hb, ha]
  simp only [Val.enc, recFields_ofRec, Option.bind_some]
  exact tPairedRec_eq h.distinct h.elements (fun r hr y hy => by
      obtain ⟨b, hb⟩ := h.defined r hr y hy
      have hs := Rule.sound q.rule (pairEnv r.2 y) (b := b) (by rw [pairEnv_enc]; exact hb)
      show q.rule.translate.eval (pairTEnv r.2.enc y.enc) = some (q.rule.ts (pairEnv r.2 y))
      rw [hs]; exact hb)

theorem PairedRecRegular.ok_eq {q : PairedRecRule} {p s : Rec} {bs as : List (String × Val)} (h : PairedRecRegular q p s bs as) :
    q.ok p s = (Val.deepEq (.obj p) (.obj s) || pairedRecOk (fun was is => q.rule.ts (pairEnv was is)) bs as) := by
  simp [PairedRecRule.ok, PairedRecRule.entries, h.before, h.after]

/-- `Trans_i` holds of a paired transition over a record exactly when `refusedBy` accepts the step. -/
theorem paired_rec_clause_iff {q : PairedRecRule} {p s : Rec} {bs as : List (String × Val)} (h : PairedRecRegular q p s bs as) :
    q.translate.clause (encFields p) (encFields s) ↔ q.ok p s = true := by
  rw [h.ok_eq]
  unfold TPairedRecRule.clause
  rw [paired_rec_eval h, h.states]
  simp

/-- A step that changed the state and does not keep the formula is refused by `refusedBy`. -/
theorem paired_rec_broken {q : PairedRecRule} {p s : Rec} {bs as : List (String × Val)} (h : PairedRecRegular q p s bs as)
    (hb : q.translate.eval (transEnvOf (encFields p) (encFields s)) = some false) :
    q.ok p s = false ∨ Val.deepEq (.obj p) (.obj s) = true := by
  rw [h.ok_eq]
  rw [paired_rec_eval h] at hb
  have := Option.some.inj hb
  cases hd : Val.deepEq (.obj p) (.obj s) <;> simp [this]

end ChiselTla
