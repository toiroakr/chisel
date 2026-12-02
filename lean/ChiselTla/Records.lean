import ChiselTla.Run

/-!
# The bookkeeping fields of an effect record

`Compiler.value` writes an effect record of the user's model with five more fields (`src/tla.ts`, `isEffectRecord`): `failure` (the
state the effect leaves when it fails, `0` where it declares none), `hasFailure` (whether it declares one), `ifUnchanged` (`FALSE` where
it declares none), `writes` (`<<>>` where it declares none) and `hasWrites`. `Outcomes` and the interleavings module then read them back:
`IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE (the state before)`, and `IF e.hasWrites THEN (\E i: e.writes[i] = k) ELSE ...`.

`Run.lean` and `Interleave.lean` keep the declaration abstract (`failure : Option _`, `writes : Option _`). This file writes the record
as the TLA+ value `Compiler.value` produces (`effTVal`: the fields the model gave, in order, then the defaults and the `has…` flags, a
`TVal.record`) and reads it back the way the module does (`readFailure`, `readIfUnchanged`, `readWrites`, which look a field up by name),
and proves that what is read is the declaration, so the abstraction is the module's behaviour.
-/

namespace ChiselTla

/-- A sequence of strings. -/
def strsOf : List TVal → Option (List String)
  | [] => some []
  | .str x :: rest => (strsOf rest).map (x :: ·)
  | _ => none

theorem strsOf_map (ws : List String) : strsOf (ws.map TVal.str) = some ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp [strsOf, ih]

/-- `r.k` of a TLA+ record. -/
def TVal.field : TVal → String → Option TVal
  | .record fs, k => lookup fs k
  | _, _ => none

/-- The fields `Compiler.value` writes of an effect record of the model: the fields the model gave (`state`, and `failure`, `ifUnchanged`
and `writes` where it declares them), then the defaults of those it did not (`failure |-> 0`, `ifUnchanged |-> FALSE`, `writes |-> <<>>`)
with `hasFailure` and `hasWrites`, in the order `src/tla.ts` pushes them. -/
def effFields (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String)) :
    List (String × TVal) :=
  [("state", TVal.ofRec after)] ++
  (match failure with | some f => [("failure", TVal.ofRec f)] | none => []) ++
  (if ifUnchanged then [("ifUnchanged", .bool true)] else []) ++
  (match writes with | some w => [("writes", .seq (w.map TVal.str))] | none => []) ++
  (match failure with | some _ => [] | none => [("failure", .int 0)]) ++
  [("hasFailure", .bool failure.isSome)] ++
  (if ifUnchanged then [] else [("ifUnchanged", .bool false)]) ++
  (match writes with | some _ => [] | none => [("writes", .seq [])]) ++
  [("hasWrites", .bool writes.isSome)]

/-- The effect record as a TLA+ value. -/
def effTVal (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String)) : TVal :=
  .record (effFields after failure ifUnchanged writes)

/-- `IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE <the state before>`. -/
def readFailure (e before : TVal) : Option TVal :=
  match e.field "hasFailure" with
  | some (.bool true) => e.field "failure"
  | some (.bool false) => some before
  | _ => none

/-- `e.ifUnchanged`. -/
def readIfUnchanged (e : TVal) : Option Bool :=
  match e.field "ifUnchanged" with
  | some (.bool b) => some b
  | _ => none

/-- The fields an effect declares it writes, as the module reads them: `IF e.hasWrites THEN e.writes ELSE …`. -/
def readWrites (e : TVal) : Option (Option (List String)) :=
  match e.field "hasWrites" with
  | some (.bool true) => match e.field "writes" with
    | some (.seq xs) => (strsOf xs).map some
    | _ => none
  | some (.bool false) => some none
  | _ => none

theorem readFailure_eff (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String))
    (before : TRec) :
    readFailure (effTVal after failure ifUnchanged writes) (TVal.ofRec before) = some (TVal.ofRec (failure.getD before)) := by
  cases failure <;> cases ifUnchanged <;> cases writes <;>
    simp [readFailure, effTVal, effFields, TVal.field, lookup]

theorem readIfUnchanged_eff (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String)) :
    readIfUnchanged (effTVal after failure ifUnchanged writes) = some ifUnchanged := by
  cases failure <;> cases ifUnchanged <;> cases writes <;>
    simp [readIfUnchanged, effTVal, effFields, TVal.field, lookup]

theorem readWrites_eff (after : TRec) (failure : Option TRec) (ifUnchanged : Bool) (writes : Option (List String)) :
    readWrites (effTVal after failure ifUnchanged writes) = some writes := by
  cases failure <;> cases ifUnchanged <;> cases writes <;>
    simp [readWrites, effTVal, effFields, TVal.field, lookup, strsOf_map]

/-- The outcomes where an effect fails, read from the records as `Outcomes` of the module reads them. -/
def failOutcomesRec : TVal → List (TRec × Option TRec × Bool × Option (List String)) → Option (List (Outcome TVal))
  | _, [] => some []
  | prev, (a, fl, u, w) :: rest =>
    match readFailure (effTVal a fl u w) prev, failOutcomesRec (TVal.ofRec a) rest with
    | some st, some more => some (⟨st, [], true, false⟩ :: more)
    | _, _ => none

/-- Reading the bookkeeping fields back gives the outcomes `outcomesOf` lists. -/
theorem failOutcomesRec_eq : ∀ (prev : TRec) (ds : List (TRec × Option TRec × Bool × Option (List String))),
    failOutcomesRec (TVal.ofRec prev) ds =
      some ((failOutcomes prev (ds.map (fun d => (d.1, d.2.1)))).map (fun o => ⟨TVal.ofRec o.state, [], o.stopped, o.died⟩)) := by
  intro prev ds
  induction ds generalizing prev with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨a, fl, u, w⟩ := d
    simp only [failOutcomesRec, readFailure_eff, ih a, List.map_cons, failOutcomes, List.map_cons]

end ChiselTla
