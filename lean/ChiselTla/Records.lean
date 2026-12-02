import ChiselTla.Run

/-!
# The bookkeeping fields of an effect record

`Compiler.value` writes an effect record of the user's model with five more fields (`src/tla.ts`, `isEffectRecord`): `failure` (the
state the effect leaves when it fails, `0` where it declares none), `hasFailure` (whether it declares one), `ifUnchanged` (`FALSE` where
it declares none), `writes` (`<<>>` where it declares none) and `hasWrites`. `Outcomes` and the interleavings module then read them back:
`IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE (the state before)`, and `IF e.hasWrites THEN (\E i: e.writes[i] = k) ELSE ...`.

`Run.lean` and `Interleave.lean` keep the declaration abstract (`failure : Option _`, `writes : Option _`). This file models the record as
TLA+ holds it and proves that reading the fields back gives the declaration, so the abstraction is the module's behaviour.
-/

namespace ChiselTla

/-- An effect record as the translated module holds it, once its expressions are evaluated. -/
structure EffRecord where
  state : TRec
  failure : TVal
  hasFailure : Bool
  ifUnchanged : Bool
  writes : List String
  hasWrites : Bool

/-- What `Compiler.value` writes of an effect: the fields the model gave, and the bookkeeping fields with their defaults
(`failure |-> 0`, `ifUnchanged |-> FALSE`, `writes |-> <<>>`). -/
def EffRecord.make (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String)) : EffRecord where
  state := after
  failure := match failure with
    | some f => TVal.ofRec f
    | none => TVal.int 0
  hasFailure := failure.isSome
  ifUnchanged := ifUnchanged
  writes := writes.getD []
  hasWrites := writes.isSome

/-- `IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE <the state before>`. -/
def EffRecord.failureState (e : EffRecord) (before : TVal) : TVal :=
  if e.hasFailure then e.failure else before

/-- The fields an effect declares it writes, as the module reads them: `e.hasWrites` and `e.writes`. -/
def EffRecord.declaredWrites (e : EffRecord) : Option (List String) :=
  if e.hasWrites then some e.writes else none

theorem failureState_make (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String))
    (before : TRec) :
    (EffRecord.make after failure ifUnchanged writes).failureState (TVal.ofRec before) = TVal.ofRec (failure.getD before) := by
  cases failure <;> simp [EffRecord.make, EffRecord.failureState]

theorem declaredWrites_make (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String)) :
    (EffRecord.make after failure ifUnchanged writes).declaredWrites = writes := by
  cases writes <;> simp [EffRecord.make, EffRecord.declaredWrites]

theorem ifUnchanged_make (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String)) :
    (EffRecord.make after failure ifUnchanged writes).ifUnchanged = ifUnchanged := rfl

/-- The outcomes where an effect fails, read from the records as `Outcomes` of the module writes them. -/
def failOutcomesRec : TVal → List (TRec × Option TRec × Bool × Option (List String)) → List (Outcome TVal)
  | _, [] => []
  | prev, (a, fl, u, w) :: rest =>
    ⟨(EffRecord.make a fl u w).failureState prev, [], true, false⟩ :: failOutcomesRec (TVal.ofRec a) rest

/-- Reading the bookkeeping fields back gives the outcomes `outcomesOf` lists. -/
theorem failOutcomesRec_eq : ∀ (prev : TRec) (ds : List (TRec × Option TRec × Bool × Option (List String))),
    failOutcomesRec (TVal.ofRec prev) ds =
      (failOutcomes prev (ds.map (fun d => (d.1, d.2.1)))).map (fun o => ⟨TVal.ofRec o.state, [], o.stopped, o.died⟩) := by
  intro prev ds
  induction ds generalizing prev with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨a, fl, u, w⟩ := d
    simp only [failOutcomesRec, List.map_cons, failOutcomes, List.map_cons, failureState_make]
    rw [ih a]

end ChiselTla
