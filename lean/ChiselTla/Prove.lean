import ChiselTla.Machine
import ChiselTla.Sound
import ChiselTla.Run

/-!
# `proveMachine`: the schema of a state and an inductive proof

`proveMachine` of `src/tla.ts` has a prover show, for every value the schemas of the state and the command allow (`StateOK`,
`CommandOK`, which `Compiler.schema` writes), that the initial states keep the invariants and that a step from a state that keeps
them writes a state that keeps them, and that every command it emits is one the command schema allows. The schemas here are an object of
integers, booleans, enums, strings and nested objects of them, each possibly with invariants, which for an object read its fields, and invariants on the whole record (`RecSchema`) (the other kinds are not modelled yet). `Machine.update` and the invariants are the ones the rest of the proof reads.

Design: `FlatSchema.sok` is what `Schema.parse` accepts of a record, `FlatSchema.tok` is what `Compiler.schema` writes, and
they agree on a written value (`sok_iff_tok`), so that what the prover shows of every value of `tok` is true of every value
TypeScript can hold (`prove_sound`).
-/

namespace ChiselTla

/-- One kind of field: `Number.isSafeInteger`, a boolean, one of the strings of an enum, any string, or one of these with invariants
(`schema.refine(...)`: rules that read the value as the local `self`, as `Compiler.rule` reads it at the field). -/
inductive FieldKind where
  | int
  | bool
  | enum (values : List String)
  | str
  | refined (base : FieldKind) (rules : List Rule)
  /-- A field that may be left out of the record (`schema.optional()`): where it is there it is of the base kind. -/
  | optional (base : FieldKind)
  /-- A nested object: its fields are those of a record schema. -/
  | obj (fields : List (String × FieldKind))
  /-- `c.int64()`: a whole number of 64 bits (what `Compiler.schema` writes as `value \in Int /\ value >= -2^63 /\ value <= 2^63 - 1`). -/
  | int64
  /-- `c.literal(v)`: the one value `v`, a boolean, a safe integer or a string (`value = v`). -/
  | lit (v : Val)
  /-- `c.array(element)`: a sequence whose elements are each of the element kind, with a length from `lo` to `hi` (what `integralBounds`
  reads off its invariants, which `Compiler.schema` writes as `Len(value) >= lo /\ Len(value) <= hi` beside the invariants themselves). The
  invariants of the array are a `refined` around it, as for any field. -/
  | arr (elem : FieldKind) (lo : Nat) (hi : Option Nat)
  /-- `c.variants(discriminant, cases)`: an object of one of the cases. Each case is the record schema of its fields **with the discriminant as a literal field
  of the case's tag** (`(d, .lit (.tag t)) :: fields`), which is what `Compiler.schema` writes as `value.d = "t" /\ DOMAIN value = {d, ...} /\ fields`. -/
  | sum (cases : List (String × List (String × FieldKind)))

/-- A boolean, an integer or a string: the values a literal field can hold in a machine. -/
def Val.scalar : Val → Bool
  | .bool _ => true
  | .int _ => true
  | .tag _ => true
  | _ => false

/-- The range of a signed 64-bit integer. -/
def int64Ok (z : Int) : Bool := decide (-9223372036854775808 ≤ z) && decide (z ≤ 9223372036854775807)

def FieldKind.ty : FieldKind → Ty
  | .int => .int
  | .bool => .bool
  | .enum _ => .tag
  | .str => .tag
  | .refined b _ => b.ty
  | .optional b => b.ty
  | .obj _ => .obj
  | .int64 => .int
  | .lit v => v.ty
  | .arr _ _ _ => .arr
  | .sum _ => .obj

/-- Whether a record has to hold the field: only one that may be left out does not. -/
def FieldKind.required : FieldKind → Bool
  | .refined b _ => b.required
  | .optional _ => false
  | _ => true

/-- The environment an invariant of a field reads: the value is the local `self`. -/
def selfEnv (v : Val) : Env := { state := [], command := [], locals := [("self", v)] }

def selfTEnv (w : TVal) : TEnv := { state := [], command := [], locals := [("self", w)] }

abbrev FlatSchema := List (String × FieldKind)

theorem sizeOf_case_lt {cs : List (String × List (String × FieldKind))} {p : String × List (String × FieldKind)} (h : p ∈ cs) :
    sizeOf p.2 < 1 + sizeOf cs := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨k, v⟩ := p
  simp at *
  omega

theorem sizeOf_snd_lt {S : FlatSchema} {p : String × FieldKind} (h : p ∈ S) : sizeOf p.2 < sizeOf S := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨k, v⟩ := p
  simp at *
  omega

mutual
/-- What `Schema.parse` accepts. -/
def FieldKind.ok : FieldKind → Val → Prop
  | .int, .int n => safeInt n = true
  | .bool, .bool _ => True
  | .enum vs, .tag s => s ∈ vs
  | .str, .tag _ => True
  | .refined b rs, v => b.ok v ∧ ∀ r ∈ rs, r.ts (selfEnv v) = true
  | .optional b, v => b.ok v
  | .obj fs, .obj r => FlatSchema.sok fs r
  | .int64, .int n => int64Ok n = true
  | .lit v, w => w = v
  | .arr e lo hi, .arr xs => lo ≤ xs.length ∧ (∀ h, hi = some h → xs.length ≤ h) ∧ ∀ x ∈ xs, e.ok x
  | .sum cs, .obj r => ∃ p, ∃ (_ : p ∈ cs), FlatSchema.sok p.2 r
  | _, _ => False
termination_by k => sizeOf k
decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact sizeOf_case_lt ‹_›

/-- A record of the schema: each key once, none the schema does not declare, each field that is there of its kind and each
required field there. -/
def FlatSchema.sok (S : FlatSchema) (r : Rec) : Prop :=
  (r.map Prod.fst).Nodup ∧ (∀ p ∈ r, p.1 ∈ S.map Prod.fst) ∧
    ∀ p ∈ S, (∀ v, lookup r p.1 = some v → p.2.ok v) ∧ (p.2.required = true → ∃ v, lookup r p.1 = some v)
termination_by sizeOf S
decreasing_by
  all_goals simp_wf
  all_goals exact sizeOf_snd_lt ‹_›
end

mutual
/-- What `Compiler.schema` writes: `value \in Int /\ value >= MIN /\ value <= MAX`, `value \in BOOLEAN`, `value \in {"a", "b"}`,
`value \in STRING`, for a field with invariants the type and the invariants, and for an object its domain and its fields. -/
def FieldKind.tok : FieldKind → TVal → Prop
  | .int, .int n => safeInt n = true
  | .bool, .bool _ => True
  | .enum vs, .str s => s ∈ vs
  | .str, .str _ => True
  | .refined b rs, w => b.tok w ∧ ∀ r ∈ rs, r.translate.eval (selfTEnv w) = some true
  | .optional b, w => b.tok w
  | .obj fs, w => ∃ t, w = TVal.ofRec t ∧ FlatSchema.tok fs t
  | .int64, .int n => int64Ok n = true
  | .lit v, w => w = v.enc
  | .arr e lo hi, .seq ws => lo ≤ ws.length ∧ (∀ h, hi = some h → ws.length ≤ h) ∧ ∀ w ∈ ws, e.tok w
  | .sum cs, w => ∃ p, ∃ (_ : p ∈ cs), ∃ t, w = TVal.ofRec t ∧ FlatSchema.tok p.2 t
  | _, _ => False
termination_by k => sizeOf k
decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact sizeOf_case_lt ‹_›

/-- `DOMAIN value = {keys} /\ each field`. -/
def FlatSchema.tok (S : FlatSchema) (t : TRec) : Prop :=
  (t.map Prod.fst).Nodup ∧ (∀ p ∈ t, p.1 ∈ S.map Prod.fst) ∧
    ∀ p ∈ S, (∀ w, lookup t p.1 = some w → p.2.tok w) ∧ (p.2.required = true → ∃ w, lookup t p.1 = some w)
termination_by sizeOf S
decreasing_by
  all_goals simp_wf
  all_goals exact sizeOf_snd_lt ‹_›
end

theorem FieldKind.ty_of_ok : ∀ (sc : FieldKind) (v : Val), sc.ok v → v.ty = sc.ty
  | .refined b _, v, h => by
    simp only [FieldKind.ok] at h
    exact FieldKind.ty_of_ok b v h.1
  | .optional b, v, h => by
    simp only [FieldKind.ok] at h
    exact FieldKind.ty_of_ok b v h
  | .int, v, h => by cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]
  | .bool, v, h => by cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]
  | .enum _, v, h => by cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]
  | .str, v, h => by cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]
  | .obj _, v, h => by cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]
  | .int64, v, h => by cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]
  | .lit w, v, h => by simp only [FieldKind.ok] at h; subst h; rfl
  | .arr _ _ _, v, h => by cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]
  | .sum _, v, h => by cases v <;> simp_all [FieldKind.ok, FieldKind.ty, Val.ty]

/-- The fields a kind holds, where it is an object (with or without invariants of its own). -/
def FieldKind.fields? : FieldKind → Option FlatSchema
  | .obj fs => some fs
  | .refined b _ => b.fields?
  | _ => none

theorem FieldKind.fields_of_ok : ∀ (sc : FieldKind) (fs : FlatSchema) (v : Val), sc.fields? = some fs → sc.ok v →
    ∃ r, v = .obj r ∧ fs.sok r
  | .obj fs', fs, v, h, hv => by
    simp only [FieldKind.fields?, Option.some.injEq] at h
    subst h
    cases v <;> simp_all [FieldKind.ok]
  | .refined b rs, fs, v, h, hv => by
    simp only [FieldKind.fields?] at h
    simp only [FieldKind.ok] at hv
    exact FieldKind.fields_of_ok b fs v h hv.1
  | .int, _, _, h, _ => by simp [FieldKind.fields?] at h
  | .bool, _, _, h, _ => by simp [FieldKind.fields?] at h
  | .enum _, _, _, h, _ => by simp [FieldKind.fields?] at h
  | .str, _, _, h, _ => by simp [FieldKind.fields?] at h
  | .optional _, _, _, h, _ => by simp [FieldKind.fields?] at h
  | .int64, _, _, h, _ => by simp [FieldKind.fields?] at h
  | .lit _, _, _, h, _ => by simp [FieldKind.fields?] at h
  | .arr _ _ _, _, _, h, _ => by simp [FieldKind.fields?] at h
  | .sum _, _, _, h, _ => by simp [FieldKind.fields?] at h

/-- The kind a path of the state or the command reaches: every field on the way is required (a field that may be left out has no
kind a rule can read, as `gammaOf` always left it out) and every one before the last is an object. -/
def pathKind (S : FlatSchema) : List String → Option FieldKind
  | [] => none
  | [k] => (lookup S k).bind (fun sc => if sc.required then some sc else none)
  | k :: k2 :: rest => (lookup S k).bind (fun sc => if sc.required then sc.fields?.bind (fun fs => pathKind fs (k2 :: rest)) else none)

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

theorem FlatSchema.typed_path : ∀ (path : List String) (S : FlatSchema) (r : Rec) (sc : FieldKind), S.sok r →
    pathKind S path = some sc → ∃ v, (Val.obj r).get path = some v ∧ sc.ok v
  | [], S, r, sc, _, h => by simp [pathKind] at h
  | [k], S, r, sc, hr, h => by
    simp only [pathKind, Option.bind_eq_some_iff] at h
    obtain ⟨sc0, hsc, hty⟩ := h
    by_cases hreq : sc0.required = true
    · simp only [hreq, ite_true, Option.some.injEq] at hty
      subst hty
      have hr' := hr
      unfold FlatSchema.sok at hr'
      obtain ⟨hall, hex⟩ := hr'.2.2 (k, sc0) (S.mem_of_lookup hsc)
      obtain ⟨v, hv⟩ := hex hreq
      exact ⟨v, by simp [Val.get, hv], hall v hv⟩
    · simp [hreq] at hty
  | k :: k2 :: rest, S, r, sc, hr, h => by
    simp only [pathKind, Option.bind_eq_some_iff] at h
    obtain ⟨sc0, hsc, hty⟩ := h
    by_cases hreq : sc0.required = true
    · simp only [hreq, ite_true, Option.bind_eq_some_iff] at hty
      obtain ⟨fs, hfs, hrest⟩ := hty
      have hr' := hr
      unfold FlatSchema.sok at hr'
      obtain ⟨hall, hex⟩ := hr'.2.2 (k, sc0) (S.mem_of_lookup hsc)
      obtain ⟨v, hv⟩ := hex hreq
      obtain ⟨r', rfl, hr''⟩ := FieldKind.fields_of_ok sc0 fs v hfs (hall v hv)
      obtain ⟨v', hv', hok⟩ := FlatSchema.typed_path (k2 :: rest) fs r' sc hr'' hrest
      simp only at hv
      exact ⟨v', by simp only [Val.get, hv, Option.bind_some]; exact hv', hok⟩
    · simp [hreq] at hty

/-- What an invariant of a field is typed by: the value is the local `self`, of the type of the field, and where the field is an object each field
under it (at any depth, every one on the way required) is read through a path of `self`, as `pathKind` types a path of the state. -/
def selfSchema (b : FieldKind) : Schema
  | ⟨.local "self", []⟩ => some b.ty
  | ⟨.local "self", p :: ps⟩ => b.fields?.bind (fun fs => (pathKind fs (p :: ps)).map FieldKind.ty)
  | _ => none

/-- The kind of the elements, where a kind is an array (with or without invariants of its own). -/
def FieldKind.elemTy? : FieldKind → Option Ty
  | .arr e _ _ => some e.ty
  | .refined b _ => b.elemTy?
  | _ => none

/-- The arrays an invariant of a field reads through a quantifier: the value `self` where the field is an array, and an array field of `self` (at any
depth, every field on the way required) where it is an object, each named by the kind of its elements. -/
def selfElems (b : FieldKind) : Elems
  | ⟨.local "self", []⟩ => b.elemTy?
  | ⟨.local "self", p :: ps⟩ => b.fields?.bind (fun fs => (pathKind fs (p :: ps)).bind FieldKind.elemTy?)
  | _ => none

theorem FieldKind.elems_of_ok : ∀ (sc : FieldKind) (t : Ty) (v : Val), sc.elemTy? = some t → sc.ok v →
    ∃ xs, v = .arr xs ∧ ∀ x ∈ xs, x.ty = t
  | .arr e lo hi, t, v, h, hv => by
    simp only [FieldKind.elemTy?, Option.some.injEq] at h
    subst h
    cases v <;> simp only [FieldKind.ok] at hv
    rename_i xs
    exact ⟨xs, rfl, fun x hx => FieldKind.ty_of_ok e x (hv.2.2 x hx)⟩
  | .refined b rs, t, v, h, hv => by
    simp only [FieldKind.elemTy?] at h
    simp only [FieldKind.ok] at hv
    exact FieldKind.elems_of_ok b t v h hv.1
  | .int, _, _, h, _ => by simp [FieldKind.elemTy?] at h
  | .bool, _, _, h, _ => by simp [FieldKind.elemTy?] at h
  | .enum _, _, _, h, _ => by simp [FieldKind.elemTy?] at h
  | .str, _, _, h, _ => by simp [FieldKind.elemTy?] at h
  | .optional _, _, _, h, _ => by simp [FieldKind.elemTy?] at h
  | .obj _, _, _, h, _ => by simp [FieldKind.elemTy?] at h
  | .int64, _, _, h, _ => by simp [FieldKind.elemTy?] at h
  | .lit _, _, _, h, _ => by simp [FieldKind.elemTy?] at h
  | .sum _, _, _, h, _ => by simp [FieldKind.elemTy?] at h

theorem selfEnv_elemTyped {b : FieldKind} {v : Val} (h : b.ok v) : (selfEnv v).ElemTyped (selfElems b) := by
  intro p t hp
  obtain ⟨root, path⟩ := p
  match root, path, hp with
  | .local n, [], hp =>
    by_cases hn : n = "self"
    · subst hn
      simp only [selfElems] at hp
      obtain ⟨xs, rfl, hxs⟩ := FieldKind.elems_of_ok b t v hp h
      exact ⟨xs, by simp [selfEnv, Env.read, lookup, Val.get], hxs⟩
    · simp [selfElems, hn] at hp
  | .local n, k :: ks, hp =>
    by_cases hn : n = "self"
    · subst hn
      simp only [selfElems, Option.bind_eq_some_iff] at hp
      obtain ⟨fs, hfs, sc, hsc, hel⟩ := hp
      obtain ⟨r, rfl, hr⟩ := FieldKind.fields_of_ok b fs v hfs h
      obtain ⟨v', hv', hok⟩ := FlatSchema.typed_path (k :: ks) fs r sc hr hsc
      obtain ⟨xs, rfl, hxs⟩ := FieldKind.elems_of_ok sc t v' hel hok
      exact ⟨xs, by simpa [selfEnv, Env.read, lookup] using hv', hxs⟩
    · simp [selfElems, hn] at hp
  | .state, _, hp => simp [selfElems] at hp
  | .command, _, hp => simp [selfElems] at hp

mutual
/-- The invariants of a field are typed, and within the range the typed fragment reads (`Rule.ok`, `Rule.fits`), which the agreement of the two
sides needs (a typed linear term may leave the range of TLC's integers while TypeScript computes it). -/
def FieldKind.Good : FieldKind → Prop
  | .refined b rs => b.Good ∧ ∀ r ∈ rs, r.okIn (selfSchema b) (selfElems b) = true ∧ ∀ v, b.ok v → r.fits (selfEnv v)
  | .optional b => b.Good
  | .obj fs => FlatSchema.Good fs
  | .lit v => v.scalar = true ∧ ∀ n, v = .int n → safeInt n = true
  | .arr e _ _ => e.Good
  | .sum cs => ∀ p ∈ cs, (∃ d rest, p.2 = (d, .lit (.tag p.1)) :: rest) ∧ FlatSchema.Good p.2
  | _ => True
termination_by k => sizeOf k
decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact sizeOf_case_lt ‹_›

/-- Every field of the schema has its invariants typed and in range. -/
def FlatSchema.Good (S : FlatSchema) : Prop := ∀ p ∈ S, p.2.Good
termination_by sizeOf S
decreasing_by
  all_goals simp_wf
  all_goals exact sizeOf_snd_lt ‹_›
end

theorem selfEnv_typed {b : FieldKind} {v : Val} (h : b.ok v) : Env.Typed (selfSchema b) (selfEnv v) := by
  intro p t hp
  obtain ⟨root, path⟩ := p
  match root, path, hp with
  | .local n, [], hp =>
    by_cases hn : n = "self"
    · subst hn
      simp only [selfSchema, Option.some.injEq] at hp
      subst hp
      exact ⟨v, by simp [selfEnv, Env.read, lookup, Val.get], FieldKind.ty_of_ok _ _ h⟩
    · simp [selfSchema, hn] at hp
  | .local n, k :: ks, hp =>
    by_cases hn : n = "self"
    · subst hn
      simp only [selfSchema, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
      obtain ⟨fs, hfs, sc, hsc, rfl⟩ := hp
      obtain ⟨r, rfl, hr⟩ := FieldKind.fields_of_ok b fs v hfs h
      obtain ⟨v', hv', hok⟩ := FlatSchema.typed_path (k :: ks) fs r sc hr hsc
      exact ⟨v', by simpa [selfEnv, Env.read, lookup] using hv', FieldKind.ty_of_ok _ _ hok⟩
    · simp [selfSchema, hn] at hp
  | .state, _, hp => simp [selfSchema] at hp
  | .command, _, hp => simp [selfSchema] at hp

/-- A scalar is the only value written as it is written: what the literal field relies on. -/
theorem Val.enc_inj_scalar (v : Val) (hv : v.scalar = true) (v' : Val) (h : v'.enc = v.enc) : v' = v := by
  cases v' with
  | obj fs => rcases enc_obj_cases fs with h' | ⟨l, h'⟩ <;> cases v <;> simp_all [Val.scalar, Val.enc, TVal.emptyObject, TVal.record]
  | _ => cases v <;> simp_all [Val.scalar, Val.enc]

theorem ofRec_inj {t t' : TRec} (h : TVal.ofRec t = TVal.ofRec t') : t = t' := by
  cases t <;> cases t' <;> simp_all [TVal.ofRec]

mutual
theorem FieldKind.ok_iff : ∀ (sc : FieldKind), sc.Good → ∀ (v : Val), sc.ok v ↔ sc.tok v.enc
  | .optional b, hg, v => by
    simp only [FieldKind.ok, FieldKind.tok]
    simp only [FieldKind.Good] at hg
    exact FieldKind.ok_iff b hg v
  | .refined b rs, hg, v => by
    simp only [FieldKind.Good] at hg
    obtain ⟨hgb, hr⟩ := hg
    have ih := FieldKind.ok_iff b hgb v
    have key : b.ok v → ∀ r ∈ rs, (r.ts (selfEnv v) = true ↔ r.translate.eval (selfTEnv v.enc) = some true) := by
      intro hb r hmem
      obtain ⟨hok, hfit⟩ := hr r hmem
      have h := Rule.agreeIn r (selfEnv_typed hb) (selfEnv_elemTyped hb) hok (hfit v hb)
      have henc : (selfEnv v).enc = selfTEnv v.enc := rfl
      rw [henc] at h
      rw [h]; simp
    simp only [FieldKind.ok, FieldKind.tok]
    constructor
    · rintro ⟨hb, h⟩; exact ⟨ih.mp hb, fun r hmem => (key hb r hmem).mp (h r hmem)⟩
    · rintro ⟨hb, h⟩
      have hb' := ih.mpr hb
      exact ⟨hb', fun r hmem => (key hb' r hmem).mpr (h r hmem)⟩
  | .obj fs, hg, v => by
    simp only [FieldKind.Good] at hg
    cases v with
    | obj r =>
      have ih := FlatSchema.sok_iff fs hg r
      simp only [FieldKind.ok, FieldKind.tok, Val.enc]
      constructor
      · intro h; exact ⟨_, rfl, ih.mp h⟩
      · rintro ⟨t, ht, h⟩
        have := ofRec_inj ht
        subst this
        exact ih.mpr h
    | bool _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]; intro t; cases t <;> simp [TVal.ofRec]
    | int _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]; intro t; cases t <;> simp [TVal.ofRec]
    | tag _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]; intro t; cases t <;> simp [TVal.ofRec]
    | null => simp [FieldKind.ok, FieldKind.tok, Val.enc]; intro t; cases t <;> simp [TVal.ofRec]
    | arr _ => simp [FieldKind.ok, FieldKind.tok, Val.enc, encList]; intro t; cases t <;> simp [TVal.ofRec]
  | .int, _, v => by
    cases v with
    | obj fs => rcases enc_obj_cases fs with h | ⟨l, h⟩ <;> simp [FieldKind.ok, FieldKind.tok, h]
    | _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]
  | .bool, _, v => by
    cases v with
    | obj fs => rcases enc_obj_cases fs with h | ⟨l, h⟩ <;> simp [FieldKind.ok, FieldKind.tok, h]
    | _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]
  | .enum _, _, v => by
    cases v with
    | obj fs => rcases enc_obj_cases fs with h | ⟨l, h⟩ <;> simp [FieldKind.ok, FieldKind.tok, h]
    | _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]
  | .str, _, v => by
    cases v with
    | obj fs => rcases enc_obj_cases fs with h | ⟨l, h⟩ <;> simp [FieldKind.ok, FieldKind.tok, h]
    | _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]
  | .int64, _, v => by
    cases v with
    | obj fs => rcases enc_obj_cases fs with h | ⟨l, h⟩ <;> simp [FieldKind.ok, FieldKind.tok, h]
    | _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]
  | .lit w, hg, v => by
    simp only [FieldKind.Good] at hg
    simp only [FieldKind.ok, FieldKind.tok]
    exact ⟨fun h => by rw [h], Val.enc_inj_scalar w hg.1 v⟩
  | .arr e lo hi, hg, v => by
    simp only [FieldKind.Good] at hg
    cases v with
    | arr xs =>
      simp only [FieldKind.ok, FieldKind.tok, Val.enc, encList_eq, List.length_map, List.mem_map]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun w ⟨x, hx, hw⟩ => hw ▸ (FieldKind.ok_iff e hg x).mp (h3 x hx)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun x hx => (FieldKind.ok_iff e hg x).mpr (h3 x.enc ⟨x, hx, rfl⟩)⟩
    | obj fs => rcases enc_obj_cases fs with h | ⟨l, h⟩ <;> simp [FieldKind.ok, FieldKind.tok, h]
    | _ => simp [FieldKind.ok, FieldKind.tok, Val.enc]
  | .sum cs, hg, v => by
    simp only [FieldKind.Good] at hg
    have nonObj : ∀ v : Val, (∀ r, v ≠ .obj r) → ((FieldKind.sum cs).ok v ↔ (FieldKind.sum cs).tok v.enc) := by
      intro v hv
      simp only [FieldKind.tok]
      constructor
      · intro h; cases v <;> simp_all [FieldKind.ok]
      · rintro ⟨p, hp, t, ht, _⟩; cases v <;> cases t <;> simp_all [Val.enc, TVal.ofRec]
    cases v with
    | obj r =>
      simp only [FieldKind.ok, FieldKind.tok, Val.enc]
      constructor
      · rintro ⟨p, hp, h⟩
        exact ⟨p, hp, _, rfl, (FlatSchema.sok_iff p.2 (hg p hp).2 r).mp h⟩
      · rintro ⟨p, hp, t, ht, h⟩
        have := ofRec_inj ht
        subst this
        exact ⟨p, hp, (FlatSchema.sok_iff p.2 (hg p hp).2 r).mpr h⟩
    | bool b => exact nonObj (.bool b) (by simp)
    | int n => exact nonObj (.int n) (by simp)
    | tag t => exact nonObj (.tag t) (by simp)
    | null => exact nonObj .null (by simp)
    | arr xs => exact nonObj (.arr xs) (by simp)
termination_by sc => sizeOf sc
decreasing_by
  all_goals simp_wf
  all_goals first | omega | exact sizeOf_case_lt ‹_›

theorem FlatSchema.sok_iff (S : FlatSchema) (hg0 : S.Good) (r : Rec) : S.sok r ↔ S.tok (encFields r) := by
  have hg : ∀ p ∈ S, p.2.Good := by rw [FlatSchema.Good] at hg0; exact hg0
  have hk : (encFields r).map Prod.fst = r.map Prod.fst := by
    rw [encFields_eq]; simp [List.map_map, Function.comp_def]
  have hl : ∀ k, lookup (encFields r) k = (lookup r k).map Val.enc := fun k => by
    rw [encFields_eq]; exact lookup_map Val.enc r k
  have hm : ∀ p, p ∈ encFields r ↔ ∃ q ∈ r, p = (q.1, q.2.enc) := fun p => by
    rw [encFields_eq, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  rw [FlatSchema.sok, FlatSchema.tok, hk]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := (hm p).mp hp
      exact h2 q hq
    · intro p hp
      obtain ⟨hv, hreq⟩ := h3 p hp
      refine ⟨fun w hw => ?_, fun hr => ?_⟩
      · rw [hl] at hw
        cases hv' : lookup r p.1 with
        | none => simp [hv'] at hw
        | some v =>
          rw [hv'] at hw
          simp only [Option.map_some, Option.some.injEq] at hw
          subst hw
          exact (FieldKind.ok_iff p.2 (hg p hp) v).mp (hv v hv')
      · obtain ⟨v, hv'⟩ := hreq hr
        exact ⟨v.enc, by rw [hl, hv']; rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · intro q hq
      exact h2 (q.1, q.2.enc) ((hm _).mpr ⟨q, hq, rfl⟩)
    · intro p hp
      obtain ⟨hw, hreq⟩ := h3 p hp
      refine ⟨fun v hv => ?_, fun hr => ?_⟩
      · exact (FieldKind.ok_iff p.2 (hg p hp) v).mpr (hw v.enc (by rw [hl, hv]; rfl))
      · obtain ⟨w, hw'⟩ := hreq hr
        rw [hl] at hw'
        cases hv : lookup r p.1 with
        | none => simp [hv] at hw'
        | some v => exact ⟨v, rfl⟩
termination_by sizeOf S
decreasing_by
  all_goals simp_wf
  all_goals exact sizeOf_snd_lt ‹_›
end

/-- `{n: int().min(0)}`: both sides refuse `-1` and accept `3`. -/
def nonneg : FieldKind := .refined .int [Rule.cmp .ge (.pos ⟨.local "self", []⟩) (.lit (.int 0))]

example : ¬ nonneg.ok (.int (-1)) := by
  simp [nonneg, FieldKind.ok, selfEnv, Rule.ts]
  decide +revert

example : nonneg.ok (.int 3) := by
  simp only [nonneg, FieldKind.ok]
  refine ⟨by simp [FieldKind.ok, safeInt], ?_⟩
  intro r hr
  simp at hr
  subst hr
  decide +kernel

/-- `{lo: int(), hi: int()}.refine(v => v.lo <= v.hi)`: an invariant on a whole object reads the fields of `self` through a path (`selfSchema`
types `self.lo` as an integer, as `pathKind` types `state.stock.onHand`), so it is `Good`, both sides accept `{lo: 1, hi: 2}`, and both refuse
`{lo: 3, hi: 2}`. -/
def ordered : FieldKind :=
  .refined (.obj [("lo", .int), ("hi", .int)]) [Rule.cmp .le (.pos ⟨.local "self", ["lo"]⟩) (.pos ⟨.local "self", ["hi"]⟩)]

example : ordered.Good := by
  simp only [ordered, FieldKind.Good]
  refine ⟨by simp [FieldKind.Good, FlatSchema.Good], fun r hr => ?_⟩
  simp only [List.mem_singleton] at hr
  subst hr
  refine ⟨by decide +kernel, fun v hv => ?_⟩
  have ht := selfEnv_typed hv
  have hint : ∀ f, f = "lo" ∨ f = "hi" → ∀ s, (selfEnv v).read ⟨.local "self", [f]⟩ = some (.tag s) → s ∈ (selfEnv v).table := by
    intro f hf s hs
    obtain ⟨w, hw, hty⟩ := ht ⟨.local "self", [f]⟩ .int (by
      rcases hf with rfl | rfl <;> simp [selfSchema, FieldKind.fields?, pathKind, lookup, FieldKind.required, FieldKind.ty])
    rw [hw] at hs
    cases hs
    simp [Val.ty] at hty
  simp only [Rule.fits, Term.fits, Term.ranked, Term.ts]
  exact ⟨trivial, trivial, fun _ => ⟨hint "lo" (by simp), hint "hi" (by simp)⟩⟩

example : ordered.ok (.obj [("lo", .int 1), ("hi", .int 2)]) := by
  simp only [ordered, FieldKind.ok]
  refine ⟨?_, ?_⟩
  · simp only [FieldKind.ok, FlatSchema.sok]
    refine ⟨by simp, by simp, ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨fun v hv => ?_, fun _ => ⟨_, rfl⟩⟩ <;>
      simp [lookup] at hv <;> subst hv <;> simp [FieldKind.ok, safeInt]
  · intro r hr
    simp at hr
    subst hr
    decide +kernel

example : ¬ ordered.ok (.obj [("lo", .int 3), ("hi", .int 2)]) := by
  simp only [ordered, FieldKind.ok]
  rintro ⟨-, h⟩
  have := h _ (List.mem_singleton_self _)
  revert this
  decide +kernel

/-- `c.array(c.int()).max(2).refine(v => v.$all(n => n.$gte(0)))`: the length bound is `lo`/`hi`, the rule on the elements reads each as the local `n` through a
quantifier over `self` (`selfElems` names the elements, `Rule.okIn` types the body), so it is `Good`, both sides accept `[1, 2]`, and both refuse
`[1, -2]` (an element the rule refuses) and `[1, 2, 3]` (a length past the bound). -/
def nonnegItems : FieldKind :=
  .refined (.arr .int 0 (some 2)) [Rule.all (.pos ⟨.local "self", []⟩) "n" (.cmp .ge (.pos ⟨.local "n", []⟩) (.lit (.int 0)))]

example : nonnegItems.Good := by
  simp only [nonnegItems, FieldKind.Good]
  refine ⟨by simp [FieldKind.Good], fun r hr => ?_⟩
  simp only [List.mem_singleton] at hr
  subst hr
  refine ⟨by decide +kernel, fun v hv => ?_⟩
  have hel := selfEnv_elemTyped hv
  simp only [Rule.fits]
  cases hts : (Term.pos ⟨.local "self", []⟩).ts (selfEnv v) with
  | none => simp [hts]
  | some w =>
    cases w with
    | arr xs =>
      simp only [hts]
      intro x hx
      obtain ⟨xs', hxs', hty⟩ := hel ⟨.local "self", []⟩ .int (by simp [selfElems, nonnegItems, FieldKind.elemTy?, FieldKind.ty])
      have hxs : xs' = xs := by
        simp only [Term.ts, selfEnv, Env.read, lookup, Val.get] at hts hxs'
        simp_all
      subst hxs
      cases x with
      | int k => simp [Rule.fits, Term.fits, Term.ranked, Term.ts, Env.read, Env.bind, Val.get, lookup]
      | _ => have := hty _ hx; simp [Val.ty] at this
    | _ => simp [hts]

example : nonnegItems.ok (.arr [.int 1, .int 2]) := by
  simp only [nonnegItems, FieldKind.ok]
  refine ⟨⟨by simp, by simp, ?_⟩, ?_⟩
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [FieldKind.ok, safeInt]
  · intro r hr; simp at hr; subst hr; decide +kernel

example : ¬ nonnegItems.ok (.arr [.int 1, .int (-2)]) := by
  simp only [nonnegItems, FieldKind.ok]
  rintro ⟨-, h⟩
  have := h _ (List.mem_singleton_self _)
  revert this
  decide +kernel

example : ¬ nonnegItems.ok (.arr [.int 1, .int 2, .int 3]) := by
  simp only [nonnegItems, FieldKind.ok]
  rintro ⟨⟨-, h, -⟩, -⟩
  have := h 2 rfl
  simp at this

/-- A rule on a whole record reads an array field through a quantifier over `self.items`: the elements are named by the kind of the field. -/
example : selfElems (.obj [("items", .arr .int 0 none)]) ⟨.local "self", ["items"]⟩ = some .int := by
  simp [selfElems, FieldKind.fields?, pathKind, lookup, FieldKind.required, FieldKind.elemTy?, FieldKind.ty]

/-- `{kind: literal("order")}` holds `"order"` and nothing else, and `int64` holds 2^62 where an integer of the safe range does not. -/
example : (FieldKind.lit (.tag "order")).ok (.tag "order") := by simp [FieldKind.ok]
example : ¬ (FieldKind.lit (.tag "order")).ok (.tag "cart") := by simp [FieldKind.ok]
/-- `c.variants("kind", { none: c.object({}), card: c.object({ limit: c.int() }) })`: each case lists its discriminant as a literal. -/
def payment : FieldKind :=
  .sum [("none", [("kind", .lit (.tag "none"))]), ("card", [("kind", .lit (.tag "card")), ("limit", .int)])]

example : payment.Good := by
  simp only [payment, FieldKind.Good]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨⟨"kind", [], rfl⟩, ?_⟩
    simp only [FlatSchema.Good]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl; simp [FieldKind.Good, Val.scalar]
  · refine ⟨⟨"kind", [("limit", .int)], rfl⟩, ?_⟩
    simp only [FlatSchema.Good]
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [FieldKind.Good, Val.scalar]

/-- A case that does not list its discriminant as a literal of its own tag is not `Good`, so `ok_iff` makes no claim of it. -/
example : ¬ (FieldKind.sum [("a", [("n", .int)])]).Good := by
  simp only [FieldKind.Good]
  intro h
  obtain ⟨⟨d, rest, hd⟩, _⟩ := h ("a", [("n", .int)]) (by simp)
  simp at hd

example : payment.ok (.obj [("kind", .tag "none")]) := by
  simp only [payment, FieldKind.ok]
  refine ⟨("none", [("kind", .lit (.tag "none"))]), by simp, ?_⟩
  simp [FlatSchema.sok, lookup, FieldKind.ok, FieldKind.required]

example : payment.ok (.obj [("limit", .int 3), ("kind", .tag "card")]) := by
  simp only [payment, FieldKind.ok]
  refine ⟨("card", [("kind", .lit (.tag "card")), ("limit", .int)]), by simp, ?_⟩
  simp [FlatSchema.sok, lookup, FieldKind.ok, FieldKind.required, safeInt]

/-- The case a value names decides which fields it may hold: `limit` is not a field of `none`. -/
example : ¬ payment.ok (.obj [("kind", .tag "none"), ("limit", .int 3)]) := by
  simp only [payment, FieldKind.ok]
  rintro ⟨p, hp, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [FlatSchema.sok, lookup, FieldKind.ok, FieldKind.required, safeInt] at h

example : ¬ payment.ok (.obj [("kind", .tag "card")]) := by
  simp only [payment, FieldKind.ok]
  rintro ⟨p, hp, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [FlatSchema.sok, lookup, FieldKind.ok, FieldKind.required] at h

example : FieldKind.int64.ok (.int 4611686018427387904) := by simp [FieldKind.ok, int64Ok]
example : ¬ FieldKind.int.ok (.int 4611686018427387904) := by simp [FieldKind.ok, safeInt]
example : ¬ FieldKind.int64.ok (.int 9223372036854775808) := by simp [FieldKind.ok, int64Ok]

/-- `{phase: enum, note: enum.optional()}`: a record with the note and one without it are both records of the schema, one without
`phase` is not, and nor is one holding a `note` the enum does not have. -/
def phaseNote : FlatSchema := [("phase", .enum ["open", "closed"]), ("note", .optional (.enum ["a"]))]

example : phaseNote.sok [("phase", .tag "open")] := by
  unfold FlatSchema.sok
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp; simp at hp; subst hp; simp [phaseNote]
  · intro p hp
    simp only [phaseNote, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun v hv => ?_, fun _ => ⟨.tag "open", rfl⟩⟩
      simp [lookup] at hv; subst hv; simp [FieldKind.ok]
    · refine ⟨fun v hv => ?_, fun h => ?_⟩
      · simp [lookup] at hv
      · simp [FieldKind.required] at h

example : phaseNote.sok [("phase", .tag "open"), ("note", .tag "a")] := by
  unfold FlatSchema.sok
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp [phaseNote]
  · intro p hp
    simp only [phaseNote, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨fun v hv => ?_, fun _ => ⟨.tag "open", rfl⟩⟩
      simp [lookup] at hv; subst hv; simp [FieldKind.ok]
    · refine ⟨fun v hv => ?_, fun h => ?_⟩
      · simp [lookup] at hv; subst hv; simp [FieldKind.ok, FieldKind.ok]
      · simp [FieldKind.required] at h

example : ¬ phaseNote.sok [("note", .tag "a")] := by
  intro h
  unfold FlatSchema.sok at h
  obtain ⟨_, hex⟩ := h.2.2 ("phase", .enum ["open", "closed"]) (by simp [phaseNote])
  obtain ⟨v, hv⟩ := hex (by simp [FieldKind.required])
  simp [lookup] at hv

/-- A schema for a whole record: its fields, and invariants on the record itself (`c.object({...}).refine(...)` at the top of a state or
command schema), which read the record as the local `self` as an invariant on a nested object does (`FieldKind.refined (.obj fields) rules`).
`StateOK` and `CommandOK` end with these rules on `s` and `c` (`Compiler.schema` writes them after the fields). A `FlatSchema` is the case
with no rules. -/
structure RecSchema where
  fields : FlatSchema
  rules : List Rule

/-- The schema with no invariants of its own on the record. -/
def RecSchema.empty : RecSchema := ⟨[], []⟩

/-- What `Schema.parse` accepts of the record: its fields, then each invariant of the record read as `self`. -/
def RecSchema.sok (S : RecSchema) (r : Rec) : Prop :=
  S.fields.sok r ∧ ∀ q ∈ S.rules, q.ts (selfEnv (.obj r)) = true

/-- What `Compiler.schema` writes of the record: the fields, then each invariant on the record. -/
def RecSchema.tok (S : RecSchema) (t : TRec) : Prop :=
  S.fields.tok t ∧ ∀ q ∈ S.rules, q.translate.eval (selfTEnv (TVal.ofRec t)) = some true

/-- The invariants of the record are typed, and in range, for every record its fields allow (`FieldKind.Good` of `.refined (.obj fields) rules`). -/
def RecSchema.Good (S : RecSchema) : Prop :=
  S.fields.Good ∧ ∀ q ∈ S.rules, q.okIn (selfSchema (.obj S.fields)) (selfElems (.obj S.fields)) = true ∧ ∀ v, (FieldKind.obj S.fields).ok v → q.fits (selfEnv v)

theorem RecSchema.sok_iff (S : RecSchema) (hg : S.Good) (r : Rec) : S.sok r ↔ S.tok (encFields r) := by
  obtain ⟨hgf, hgr⟩ := hg
  have hf := FlatSchema.sok_iff S.fields hgf r
  have key : S.fields.sok r → ∀ q ∈ S.rules,
      (q.ts (selfEnv (.obj r)) = true ↔ q.translate.eval (selfTEnv (TVal.ofRec (encFields r))) = some true) := by
    intro hb q hmem
    obtain ⟨hok, hfit⟩ := hgr q hmem
    have hb' : (FieldKind.obj S.fields).ok (.obj r) := by simpa only [FieldKind.ok] using hb
    have h := Rule.agreeIn q (selfEnv_typed hb') (selfEnv_elemTyped hb') hok (hfit _ hb')
    have henc : (selfEnv (.obj r)).enc = selfTEnv (TVal.ofRec (encFields r)) := rfl
    rw [henc] at h
    rw [h]; simp
  unfold RecSchema.sok RecSchema.tok
  constructor
  · rintro ⟨hb, h⟩; exact ⟨hf.mp hb, fun q hmem => (key hb q hmem).mp (h q hmem)⟩
  · rintro ⟨hb, h⟩
    have hb' := hf.mpr hb
    exact ⟨hb', fun q hmem => (key hb' q hmem).mpr (h q hmem)⟩

/-- A schema with no invariants of its own on the record is the case the earlier statements were made for. -/
theorem RecSchema.sok_of_fields (S : FlatSchema) (r : Rec) : (RecSchema.mk S []).sok r ↔ S.sok r := by
  simp [RecSchema.sok]

theorem RecSchema.good_of_fields {S : FlatSchema} (h : S.Good) : (RecSchema.mk S []).Good := by
  simp [RecSchema.Good, h]

/-- The kind each field of the state (`S`) and of the command (`C`) has, as `Rule.ok` reads them, at any depth. -/
def gammaOf (S C : RecSchema) : Schema
  | ⟨.state, path⟩ => (pathKind S.fields path).map FieldKind.ty
  | ⟨.command, path⟩ => (pathKind C.fields path).map FieldKind.ty
  | _ => none

/-- `{stock: {onHand: int().min(0)}, note: {n: int()}.optional()}`: a rule reads `state.stock.onHand` as an integer, and nothing reads
through the optional object, as TypeScript refuses a comparison with a field that may be left out. -/
def stockSchema : FlatSchema := [("stock", .obj [("onHand", nonneg)]), ("note", .optional (.obj [("n", .int)]))]

example : gammaOf ⟨stockSchema, []⟩ RecSchema.empty ⟨.state, ["stock", "onHand"]⟩ = some .int := by
  simp [gammaOf, pathKind, stockSchema, lookup, FieldKind.required, FieldKind.fields?, nonneg, FieldKind.ty]

example : gammaOf ⟨stockSchema, []⟩ RecSchema.empty ⟨.state, ["note", "n"]⟩ = none := by
  simp [gammaOf, pathKind, stockSchema, lookup, FieldKind.required]

theorem gammaOf_typed {S C : RecSchema} {s c : Rec} (hs : S.sok s) (hc : C.sok c) :
    Env.Typed (gammaOf S C) { state := s, command := c } := by
  intro p t hp
  obtain ⟨root, path⟩ := p
  match root, hp with
  | .state, hp =>
    simp only [gammaOf, Option.map_eq_some_iff] at hp
    obtain ⟨sc, hsc, rfl⟩ := hp
    obtain ⟨v, hv, hok⟩ := FlatSchema.typed_path path S.fields s sc hs.1 hsc
    exact ⟨v, by simpa [Env.read] using hv, FieldKind.ty_of_ok _ _ hok⟩
  | .command, hp =>
    simp only [gammaOf, Option.map_eq_some_iff] at hp
    obtain ⟨sc, hsc, rfl⟩ := hp
    obtain ⟨v, hv, hok⟩ := FlatSchema.typed_path path C.fields c sc hc.1 hsc
    exact ⟨v, by simpa [Env.read] using hv, FieldKind.ty_of_ok _ _ hok⟩
  | .local _, hp => simp [gammaOf] at hp

/-- The obligations `proveMachine` has tla-ts discharge for a machine without effects, written as the translated module
states them: over every record the schemas of the state (`S`) and the command (`C`) allow, not over the states a run reaches.
`InitState(s) => StateOK(s) /\ Inv(s)` and `StateOK(s) /\ CommandOK(c) /\ Inv(s) => StateOK(Step(s, c)) /\ Inv(Step(s, c))`. -/
structure Obligations (m : Machine) (S C : RecSchema) : Prop where
  init : ∀ t ∈ m.translate.initial, S.tok t ∧
    ∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true
  step : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ t', tevalUpd { state := t, command := c, locals := [] } m.translate.update m.translate.carry = some t' →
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
precondition allows the change and that it forces it, together). Paired (`each`) transitions are not part of it: `Machine` has no form for them. -/
structure StepObligations (m : Machine) (S C : RecSchema) : Prop where
  trans : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ t', tevalUpd { state := t, command := c, locals := [] } m.translate.update m.translate.carry = some t' →
      ∀ f ∈ m.translate.transitions, ∃ b, TVal.same (TVal.ofRec t) (TVal.ofRec t') = some b ∧
        (b = true ∨ f.eval { state := [], command := [], locals := [("before", TVal.ofRec t), ("after", TVal.ofRec t')] } = some true)
  requires : ∀ t c, S.tok t → C.tok c →
    (∀ f ∈ m.translate.invariants, f.eval { state := t, command := [], locals := [] } = some true) →
    ∀ t', tevalUpd { state := t, command := c, locals := [] } m.translate.update m.translate.carry = some t' →
      ∀ r ∈ m.translate.requires, lookup c m.translate.discriminant = some (TVal.str r.1) →
        ∃ pre b, r.2.eval { state := t, command := c, locals := [] } = some pre ∧ TVal.same (TVal.ofRec t) (TVal.ofRec t') = some b ∧ pre = !b

/-- The states a run reaches when any command the command schema allows may be given. -/
inductive PReach (m : Machine) (C : RecSchema) : Rec → Prop
  | init {s : Rec} : s ∈ m.initial → PReach m C s
  | step {s c s' : Rec} : PReach m C s → C.sok c → evalUpd { state := s, command := c } m.update m.carry = some s' →
      PReach m C s'

/-- An invariant that is defined on both sides says the same on both. -/
theorem invariant_iff {S : RecSchema} {s : Rec} (hs : S.sok s) {r : Rule} (hr : r.ok (gammaOf S RecSchema.empty) = true)
    (hfit : r.fits { state := s, command := [] }) :
    r.translate.eval { state := encFields s, command := [], locals := [] } = some true ↔
    r.ts { state := s, command := [] } = true := by
  have hc : RecSchema.sok RecSchema.empty ([] : Rec) := by
    refine ⟨?_, by simp [RecSchema.empty]⟩
    simp [RecSchema.empty, FlatSchema.sok]
  have h := Rule.agree (gammaOf_typed hs hc) r hr
  have henc : (Env.enc { state := s, command := [] } : TEnv) = { state := encFields s, command := [], locals := [] } := rfl
  rw [henc] at h
  rw [h hfit]
  simp

/-- The prover's obligations are enough: what it shows of every record the schemas allow is true of every state a run
of the machine reaches. -/
theorem prove_sound {m : Machine} {S C : RecSchema} (ob : Obligations m S C) (hS : S.Good) (hC : C.Good)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S RecSchema.empty) = true)
    (hupdate : ∀ p ∈ m.update, ∃ ty, p.2.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitUpd : ∀ s c, S.sok s → C.sok c → ∀ p ∈ m.update, p.2.fits { state := s, command := c }) :
    ∀ s, PReach m C s → S.sok s ∧ ∀ r ∈ m.invariants, r.ts { state := s, command := [] } = true := by
  intro s hs
  induction hs with
  | init hmem =>
    obtain ⟨hok, hinvs⟩ := ob.init (encFields _) (List.mem_map_of_mem hmem)
    have hsok := (RecSchema.sok_iff S hS _).mpr hok
    refine ⟨hsok, fun r hr => ?_⟩
    exact (invariant_iff hsok (hinv r hr) (hfitInv _ hsok r hr)).mp (hinvs r.translate (List.mem_map_of_mem hr))
  | step hprev hc hev ih =>
    rename_i s c s'
    obtain ⟨hsok, hholds⟩ := ih
    have htyped := gammaOf_typed hsok hc
    obtain ⟨r, her, htr⟩ := evalUpd_agree htyped m.update m.carry hupdate (hfitUpd s c hsok hc)
    rw [her] at hev
    simp only [Option.some.injEq] at hev
    subst hev
    have hstep := ob.step (encFields s) (encFields c) ((RecSchema.sok_iff S hS s).mp hsok)
      ((RecSchema.sok_iff C hC c).mp hc)
      (fun f hf => by
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hf
        exact (invariant_iff hsok (hinv r0 hr0) (hfitInv _ hsok r0 hr0)).mpr (hholds r0 hr0))
      (encFields r) htr
    obtain ⟨hok', hinv'⟩ := hstep
    have hsok' := (RecSchema.sok_iff S hS r).mpr hok'
    refine ⟨hsok', fun r0 hr0 => ?_⟩
    exact (invariant_iff hsok' (hinv r0 hr0) (hfitInv _ hsok' r0 hr0)).mp (hinv' r0.translate (List.mem_map_of_mem hr0))

/-- What TypeScript holds a step of a machine without effects to besides the invariants (`Machine.StepOk`: a transition unless the step left
the state as it was, and the precondition of the command, which must agree with whether it changed the state) holds of every step
from a state a run reaches, whatever command of the schema is given. -/
theorem prove_step_sound {m : Machine} {S C : RecSchema} (ob : Obligations m S C) (hS : S.Good) (hC : C.Good) (sob : StepObligations m S C)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S RecSchema.empty) = true)
    (hupdate : ∀ p ∈ m.update, ∃ ty, p.2.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitUpd : ∀ s c, S.sok s → C.sok c → ∀ p ∈ m.update, p.2.fits { state := s, command := c })
    {s : Rec} (hs : PReach m C s) {c s' : Rec} (hc : C.sok c) (hev : evalUpd { state := s, command := c } m.update m.carry = some s') :
    m.StepOk s s' c false := by
  obtain ⟨hsok, hholds⟩ := prove_sound ob hS hC hinv hupdate hfitInv hfitUpd s hs
  have htyped := gammaOf_typed hsok hc
  obtain ⟨r, her, htr⟩ := evalUpd_agree htyped m.update m.carry hupdate (hfitUpd s c hsok hc)
  rw [her] at hev
  simp only [Option.some.injEq] at hev
  subst hev
  have hinvt : ∀ f ∈ m.translate.invariants, f.eval { state := encFields s, command := [], locals := [] } = some true :=
    fun f hf => by
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hf
      exact (invariant_iff hsok (hinv r0 hr0) (hfitInv _ hsok r0 hr0)).mpr (hholds r0 hr0)
  have hs := (RecSchema.sok_iff S hS s).mp hsok
  have hc' := (RecSchema.sok_iff C hC c).mp hc
  refine m.stepOk_of_tla s r c false
    (fun q hq => sob.trans (encFields s) (encFields c) hs hc' hinvt (encFields r) htr q hq) (fun q hq hl => ?_)
  obtain ⟨pre, b, hpre, hb, hcase⟩ := sob.requires (encFields s) (encFields c) hs hc' hinvt (encFields r) htr q hq hl
  exact ⟨pre, b, hpre, hb, by simpa using hcase⟩

/-- The commands a step emits at a state a run reaches are commands the command schema allows, so a run that queues them stays
inside what `PReach` covers (it lets any command of the schema be given). The emission is read as the typed fragment reads an
expression (`Expr.ty`, `Expr.fits`), as the update is. -/
theorem prove_emit_sound {m : Machine} {S C : RecSchema} (ob : Obligations m S C) (hS : S.Good) (hC : C.Good)
    (hinv : ∀ r ∈ m.invariants, r.ok (gammaOf S RecSchema.empty) = true)
    (hupdate : ∀ p ∈ m.update, ∃ ty, p.2.ty (gammaOf S C) = some ty)
    (hemit : ∃ ty, m.emit.ty (gammaOf S C) = some ty)
    (hfitInv : ∀ s, S.sok s → ∀ r ∈ m.invariants, r.fits { state := s, command := [] })
    (hfitUpd : ∀ s c, S.sok s → C.sok c → ∀ p ∈ m.update, p.2.fits { state := s, command := c })
    (hfitEmit : ∀ s c, S.sok s → C.sok c → m.emit.fits { state := s, command := c })
    {s : Rec} (hs : PReach m C s) {c : Rec} (hc : C.sok c) {xs : List Val} {em : List Rec}
    (hts : m.emit.ts { state := s, command := c } = some (.arr xs)) (hem : emittedOf xs = some em) :
    ∀ e ∈ em, C.sok e := by
  obtain ⟨hsok, hholds⟩ := prove_sound ob hS hC hinv hupdate hfitInv hfitUpd s hs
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
  have := ob.emit (encFields s) (encFields c) ((RecSchema.sok_iff S hS s).mp hsok) ((RecSchema.sok_iff C hC c).mp hc) hinvt
    _ hev _ htem (encFields e) (List.mem_map_of_mem he)
  exact (RecSchema.sok_iff C hC e).mpr this

end ChiselTla

