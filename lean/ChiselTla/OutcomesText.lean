import ChiselTla.Run

/-!
# The `Outcomes` text, read by index

`outcomesOf` (`Run.lean`) builds the outcomes of a command by recursion on its effects. The `Outcomes(s, c)` that `outcomesLines` (`Module.lean`)
writes into every module with effects does not recurse: it names an outcome by the index `i` of the effect it concerns, in a singleton set and two set
comprehensions. `byIndex` below is that text, line by line, over a list of effects `ds` (the state each leaves and the one it leaves on failure),
with `r.effects[i]` as the `i`-th element (counting from 1, as TLA+ does) and `r.effects[i].state` as its first part. `outcomesOf_byIndex` proves
that the recursion is this text: the same outcomes in the same order (a TLA+ set has no order, so this is stronger than the module needs).

`OutcomesTree.lean` makes the text a tree, whose rendering is the lines `outcomesLines` writes, and `OutcomesMeaning.lean` proves the tree evaluates to `byIndex`.
What is not proved here: that `outcomesOf` is what `runMachineOutcomes` computes (`RuntimeOutcomes.lean` proves a model of that function equal to it, in order without `crashes` and as a multiset with them, and `RuntimeRun.lean`
extends the model to whole runs; that the models are the function is checked only by the sampled `outcomes` and `run` vectors of `lake exe conformance`), and that `Step(s, c)` of the module answers the `effects` and `commands`
that `Machine.outcomes` reads (that is `touts_sound` and `touts_complete`).
-/
namespace ChiselTla

/-- `r.effects[i].state` for `i` counted from 1; `s` for an index outside `1..Len(r.effects)`, which the text never reads. -/
def effState {α : Type} (s : α) (ds : List (α × Option α)) (i : Nat) : α :=
  if i = 0 then s else ((ds[i - 1]?).map Prod.fst).getD s

/-- `IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE (IF i = 1 THEN s ELSE r.effects[i - 1].state)` -/
def failureAt {α : Type} (s : α) (ds : List (α × Option α)) (i : Nat) : α :=
  match (ds[i - 1]?).bind Prod.snd with
  | some f => f
  | none => if i = 1 then s else effState s ds (i - 1)

/-- `IF i = 0 THEN s ELSE r.effects[i].state` -/
def deathAt {α : Type} (s : α) (ds : List (α × Option α)) (i : Nat) : α :=
  if i = 0 then s else effState s ds i

/-- The three comprehensions of `Outcomes(s, c)`: the success, `i \in 1..Len(r.effects)` and (with `crashes`)
`i \in IF Len(r.effects) = 0 THEN {} ELSE 0..Len(r.effects)`. -/
def byIndex {α : Type} (crashes : Bool) (s : α) (ds : List (α × Option α)) (em : List α) : List (Outcome α) :=
  ⟨if ds.length = 0 then s else effState s ds ds.length, em, false, false⟩ ::
    (List.range ds.length).map (fun j => ⟨failureAt s ds (j + 1), [], true, false⟩) ++
    (if crashes then
      (if ds.length = 0 then [] else (List.range (ds.length + 1)).map (fun i => ⟨deathAt s ds i, [], true, true⟩))
     else [])

theorem lastState_eq (s : α) (ds : List (α × Option α)) :
    lastState s ds = if ds.length = 0 then s else effState s ds ds.length := by
  induction ds generalizing s with
  | nil => simp [lastState]
  | cons d rest ih =>
    rw [lastState, ih]
    cases rest with
    | nil => simp [effState]
    | cons e rest' => simp [effState]

theorem effState_cons_succ (prev a : α) (fl : Option α) (rest : List (α × Option α)) (j : Nat) (hj : j ≤ rest.length) :
    effState prev ((a, fl) :: rest) (j + 1) = if j = 0 then a else effState a rest j := by
  cases j with
  | zero => simp [effState]
  | succ n =>
    have : n < rest.length := hj
    simp [effState, List.getElem?_eq_getElem this]

/-- The failure of the effect after `prev`, whatever `ds` holds before it. -/
theorem failOutcomes_eq (prev : α) (ds : List (α × Option α)) :
    failOutcomes prev ds =
      (List.range ds.length).map (fun j => ⟨(match (ds[j]?).bind Prod.snd with | some f => f | none => if j = 0 then prev else effState prev ds j),
        [], true, false⟩) := by
  induction ds generalizing prev with
  | nil => simp [failOutcomes]
  | cons d rest ih =>
    obtain ⟨a, fl⟩ := d
    rw [failOutcomes, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' : j ≤ rest.length := Nat.le_of_lt (List.mem_range.mp hj)
    simp only [Function.comp_def, List.getElem?_cons_succ, effState_cons_succ _ _ _ _ _ hj']
    cases j <;> simp [effState]

theorem dieOutcomes_eq (prev : α) (ds : List (α × Option α)) :
    dieOutcomes prev ds = (List.range (ds.length + 1)).map (fun i => ⟨(if i = 0 then prev else effState prev ds i), [], true, true⟩) := by
  induction ds generalizing prev with
  | nil => simp [dieOutcomes]
  | cons d rest ih =>
    obtain ⟨a, fl⟩ := d
    rw [dieOutcomes, ih, List.length_cons, List.range_succ_eq_map (n := rest.length + 1), List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' : j ≤ rest.length := Nat.le_of_lt_succ (List.mem_range.mp hj)
    simp only [Function.comp_def, effState_cons_succ _ _ _ _ _ hj']
    simp

/-- The recursion of `outcomesOf` is the text of `Outcomes(s, c)`. -/
theorem outcomesOf_byIndex (crashes : Bool) (s : α) (ds : List (α × Option α)) (em : List α) :
    outcomesOf crashes s ds em = byIndex crashes s ds em := by
  unfold outcomesOf byIndex
  rw [lastState_eq, failOutcomes_eq, dieOutcomes_eq]
  have hmap : (List.range ds.length).map (fun j => (⟨failureAt s ds (j + 1), [], true, false⟩ : Outcome α)) =
      (List.range ds.length).map (fun j => ⟨(match (ds[j]?).bind Prod.snd with | some f => f | none => if j = 0 then s else effState s ds j),
        [], true, false⟩) := by
    refine List.map_congr_left fun j _ => ?_
    simp [failureAt]
  rw [hmap]
  cases crashes <;> cases ds <;> simp [deathAt]

end ChiselTla
