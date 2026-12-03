import ChiselTla.OutcomesText

/-!
# `runMachineOutcomes` of `src/machine.ts`, written from the TypeScript

`outcomesOf` (`Run.lean`) is one definition that both the proofs about the TLA+ module and the proofs about chisel read. This file states the
TypeScript side on its own, without `outcomesOf`: `tsOutcomes` follows `runMachineOutcomes` (the queue of tapes, the `choose` closure that
answers `false` beyond the tape and queues the same tape with one more `true`) over `follow` (the loop of `src/machine.ts` over the effects of
one command: before each effect the process may die, then the effect may fail, and after the last one the process may die once more).

`tsOutcomes_eq` proves that for one step of a command (the effects it declares, the state before, the commands it emits) the TypeScript lists the
outcomes `outcomesOf` lists: in the same order when there are no `crashes`, and the same outcomes as a multiset with them (the TypeScript
takes the choices in the order die, fail, die, fail, …, die, and `outcomesOf` lists the successes, then the failures, then the deaths).

What this does not say, since it is the model of the TypeScript and not the TypeScript: that `tsRun` is `follow`, and `tsLoop` is the loop of
`runMachineOutcomes`. `lake exe conformance` runs the real function on machines and compares (the vectors of kind `outcomes`).
Left out of the model: the schemas that `follow` parses the transition's answer against (a refusal is a `MachineFailure`, an outcome with
an `error`), the commands that a step emits and that then run as steps of their own (a machine whose transitions emit none is a single step),
and `maxOutcomes` (the model is for a command with fewer outcomes than the limit, as `fuel` here allows them all).
-/
namespace ChiselTla

variable {α : Type}

/-- The `choose` closure: the answer for the `k`-th choice of a run of tape `decided`, and the tapes it queues. -/
def tsChoose (decided : List Bool) (k : Nat) : Bool × List (List Bool) :=
  if k < decided.length then (decided.getD k false, [])
  else (false, [decided ++ List.replicate (k - decided.length) false ++ [true]])

/-- `follow` of one command whose effects leave `a` (or `fl` on failure) in turn, the choices counted from `k`; `cur` is the state so far. -/
def tsRun (crashes : Bool) (decided : List Bool) (em : List α) : Nat → α → List (α × Option α) → Outcome α × List (List Bool)
  | k, cur, [] =>
    if crashes then
      let c := tsChoose decided k
      (if c.1 then ⟨cur, [], true, true⟩ else ⟨cur, em, false, false⟩, c.2)
    else (⟨cur, em, false, false⟩, [])
  | k, cur, (a, fl) :: rest =>
    let step (j : Nat) : Outcome α × List (List Bool) :=
      let f := tsChoose decided j
      if f.1 then (⟨fl.getD cur, [], true, false⟩, f.2)
      else let r := tsRun crashes decided em (j + 1) a rest; (r.1, f.2 ++ r.2)
    if crashes then
      let d := tsChoose decided k
      if d.1 then (⟨cur, [], true, true⟩, d.2)
      else let r := step (k + 1); (r.1, d.2 ++ r.2)
    else step k

/-- The loop of `runMachineOutcomes`: take the next tape of the queue, run it, queue what it asks for. -/
def tsLoop (run : List Bool → Outcome α × List (List Bool)) : Nat → Nat → List (List Bool) → List (Outcome α) → List (Outcome α)
  | 0, _, _, outs => outs
  | fuel + 1, next, tapes, outs =>
    match tapes[next]? with
    | none => outs
    | some t => tsLoop run fuel (next + 1) (tapes ++ (run t).2) (outs ++ [(run t).1])

/-- `runMachineOutcomes` for one command that declares effects `ds` and emits `em`, in the state `s`. A command with no effects makes no choice. -/
def tsOutcomes (crashes : Bool) (s : α) (ds : List (α × Option α)) (em : List α) : List (Outcome α) :=
  match ds with
  | [] => [⟨s, em, false, false⟩]
  | _ :: _ => tsLoop (fun t => tsRun crashes t em 0 s ds) (2 * ds.length + 3) 0 [[]] []

-- The same cases `Run.lean` works out for `outcomesOf`, from the TypeScript's side.
example : tsOutcomes false (0 : Nat) [(1, none), (2, none)] [7] =
    [⟨2, [7], false, false⟩, ⟨0, [], true, false⟩, ⟨1, [], true, false⟩] := by rfl
example : tsOutcomes true (0 : Nat) [(1, none)] [] =
    [⟨1, [], false, false⟩, ⟨0, [], true, true⟩, ⟨0, [], true, false⟩, ⟨1, [], true, true⟩] := by rfl

/-! ## The outcome at the `j`-th choice point -/

/-- What the run is when its `j`-th choice (from here) is the one that comes out `true`. -/
def pointAt (crashes : Bool) : α → List (α × Option α) → Nat → Outcome α
  | cur, [], _ => ⟨cur, [], true, true⟩
  | cur, (a, fl) :: rest, j =>
    if crashes then
      match j with
      | 0 => ⟨cur, [], true, true⟩
      | 1 => ⟨fl.getD cur, [], true, false⟩
      | j + 2 => pointAt crashes a rest j
    else
      match j with
      | 0 => ⟨fl.getD cur, [], true, false⟩
      | j + 1 => pointAt crashes a rest j

/-- The number of choices a run makes when all of them come out `false`. -/
def points (crashes : Bool) : List (α × Option α) → Nat
  | [] => if crashes then 1 else 0
  | _ :: rest => (if crashes then 2 else 1) + points crashes rest

theorem tsChoose_nil (k : Nat) : tsChoose [] k = (false, [List.replicate k false ++ [true]]) := by
  simp [tsChoose]

theorem tsChoose_tape (m k : Nat) (h : k ≤ m) :
    tsChoose (List.replicate m false ++ [true]) k = (decide (k = m), []) := by
  have hk : k < (List.replicate m false ++ [true]).length := by simp; omega
  simp only [tsChoose, hk, ite_true]
  congr 1
  rcases Nat.lt_or_eq_of_le h with h | h
  · have h1 : k < (List.replicate m false).length := by simpa using h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
    simp [Nat.ne_of_lt h]
  · subst h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp

/-- With every choice `false`, the run queues one tape for each choice point, and succeeds. -/
theorem tsRun_nil (crashes : Bool) (em : List α) :
    ∀ (ds : List (α × Option α)) (k : Nat) (cur : α),
      tsRun crashes [] em k cur ds = (⟨lastState cur ds, em, false, false⟩,
        (List.range (points crashes ds)).map (fun j => List.replicate (k + j) false ++ [true])) := by
  intro ds
  induction ds with
  | nil =>
    intro k cur
    cases crashes <;> simp [tsRun, points, lastState, tsChoose]
  | cons d rest ih =>
    obtain ⟨a, fl⟩ := d
    intro k cur
    cases crashes
    · simp [tsRun, tsChoose, ih, points, lastState, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    · simp [tsRun, tsChoose, ih, points, lastState, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1,
        Nat.add_comm 2]

/-- With the `m`-th choice `true` and the others `false`, the run stops at the choice point `m - k`, and queues nothing. -/
theorem tsRun_tape (crashes : Bool) (em : List α) (m : Nat) :
    ∀ (ds : List (α × Option α)) (k : Nat) (cur : α), k ≤ m → m - k < points crashes ds →
      tsRun crashes (List.replicate m false ++ [true]) em k cur ds = (pointAt crashes cur ds (m - k), []) := by
  intro ds
  induction ds with
  | nil =>
    intro k cur hk hp
    cases crashes
    · simp [points] at hp
    · have : k = m := by simp [points] at hp; omega
      subst this
      simp [tsRun, tsChoose_tape _ _ (Nat.le_refl _), pointAt]
  | cons d rest ih =>
    obtain ⟨a, fl⟩ := d
    intro k cur hk hp
    cases crashes
    · have hp : m - k < 1 + points false rest := by simpa [points] using hp
      rcases Nat.lt_or_eq_of_le hk with h | h
      · have := ih (k + 1) a (by omega) (by omega)
        have e : m - k = (m - (k + 1)) + 1 := by omega
        simp [tsRun, tsChoose_tape _ _ hk, Nat.ne_of_lt h, this, e, pointAt]
      · subst h
        simp [tsRun, tsChoose_tape _ _ hk, pointAt]
    · have hp : m - k < 2 + points true rest := by simpa [points] using hp
      rcases Nat.lt_or_eq_of_le hk with h | h
      · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with h2 | h2
        · have := ih (k + 2) a (by omega) (by omega)
          have e : m - k = (m - (k + 1 + 1)) + 2 := by omega
          simp [tsRun, tsChoose_tape _ _ hk, tsChoose_tape _ _ (Nat.succ_le_of_lt h), Nat.ne_of_lt h, Nat.ne_of_lt h2, this, e, pointAt,
            Nat.add_assoc]
        · obtain rfl : m = k + 1 := h2.symm
          simp [tsRun, tsChoose_tape _ _ hk, tsChoose_tape _ _ (Nat.succ_le_of_lt h), Nat.ne_of_lt h, pointAt]
      · subst h
        simp [tsRun, tsChoose_tape _ _ hk, pointAt]

/-- The loop, when no run queues a tape: it answers the run of every tape in the queue from `next` on. -/
theorem tsLoop_done (run : List Bool → Outcome α × List (List Bool)) :
    ∀ (fuel next : Nat) (tapes : List (List Bool)) (outs : List (Outcome α)),
      (∀ t ∈ tapes.drop next, (run t).2 = []) → (tapes.drop next).length ≤ fuel →
      tsLoop run fuel next tapes outs = outs ++ (tapes.drop next).map (fun t => (run t).1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro next tapes outs _ hl
    have : tapes.drop next = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [tsLoop, this]
  | succ n ih =>
    intro next tapes outs hno hl
    by_cases hn : next < tapes.length
    · have hget : tapes[next]? = some tapes[next] := List.getElem?_eq_getElem hn
      have hd : tapes.drop next = tapes[next] :: tapes.drop (next + 1) := List.drop_eq_getElem_cons hn
      have hmem : tapes[next] ∈ tapes.drop next := by rw [hd]; exact List.Mem.head _
      have h0 : (run tapes[next]).2 = [] := hno tapes[next] hmem
      have hm : (tapes.drop next).map (fun t => (run t).1) = (run tapes[next]).1 :: (tapes.drop (next + 1)).map (fun t => (run t).1) := by
        rw [hd]; rfl
      rw [tsLoop, hget]
      simp only [h0, List.append_nil]
      rw [ih (next + 1) tapes (outs ++ [(run tapes[next]).1])
        (fun t ht => hno t (by rw [hd]; exact List.mem_cons_of_mem _ ht)) (by simp only [List.length_drop] at hl ⊢; omega)]
      rw [hm]
      simp
    · have : tapes[next]? = none := List.getElem?_eq_none (by omega)
      have hd : tapes.drop next = [] := List.drop_eq_nil_of_le (by omega)
      simp [tsLoop, this, hd]

theorem points_le (crashes : Bool) : ∀ ds : List (α × Option α), points crashes ds ≤ 2 * ds.length + 1 := by
  intro ds
  induction ds with
  | nil => cases crashes <;> simp [points]
  | cons d rest ih => cases crashes <;> simp [points] <;> omega

theorem range_pointAt_false : ∀ (ds : List (α × Option α)) (cur : α),
    (List.range (points false ds)).map (pointAt false cur ds) = failOutcomes cur ds := by
  intro ds
  induction ds with
  | nil => intro cur; simp [points, failOutcomes]
  | cons d rest ih =>
    obtain ⟨a, fl⟩ := d
    intro cur
    have : points false ((a, fl) :: rest) = points false rest + 1 := by simp [points]; omega
    rw [this, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [failOutcomes, pointAt, Function.comp_def, Bool.false_eq_true, ite_false]
    rw [← ih a]

theorem range_add_two (n : Nat) : List.range (n + 2) = 0 :: 1 :: (List.range n).map (· + 2) := by
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem range_pointAt_true : ∀ (ds : List (α × Option α)) (cur : α),
    ((List.range (points true ds)).map (pointAt true cur ds)).Perm (failOutcomes cur ds ++ dieOutcomes cur ds) := by
  intro ds
  induction ds with
  | nil => intro cur; simp [points, failOutcomes, dieOutcomes, pointAt]
  | cons d rest ih =>
    obtain ⟨a, fl⟩ := d
    intro cur
    have : points true ((a, fl) :: rest) = points true rest + 2 := by simp [points]; omega
    rw [this, range_add_two, List.map_cons, List.map_cons, List.map_map]
    simp only [failOutcomes, dieOutcomes, pointAt, Function.comp_def, ite_true]
    have ih' := ih a
    refine (List.Perm.swap _ _ _).trans ?_
    refine List.Perm.cons _ ?_
    refine (List.Perm.cons _ ih').trans ?_
    exact (List.perm_middle).symm

theorem tsOutcomes_cons (crashes : Bool) (s : α) (d : α × Option α) (rest : List (α × Option α)) (em : List α) :
    tsOutcomes crashes s (d :: rest) em =
      ⟨lastState s (d :: rest), em, false, false⟩ :: (List.range (points crashes (d :: rest))).map (pointAt crashes s (d :: rest)) := by
  have hrun := tsRun_nil crashes em (d :: rest) 0 s
  have hp := points_le crashes (d :: rest)
  have hlen : (2 * (d :: rest).length + 3) = (2 * (d :: rest).length + 2) + 1 := rfl
  unfold tsOutcomes
  simp only [hlen]
  rw [tsLoop, show ([[]] : List (List Bool))[0]? = some [] from rfl]
  simp only [hrun]
  have hd : ∀ L : List (List Bool), List.drop (0 + 1) ([[]] ++ L) = L := fun _ => rfl
  have hall : ∀ j ∈ List.range (points crashes (d :: rest)),
      tsRun crashes (List.replicate j false ++ [true]) em 0 s (d :: rest) = (pointAt crashes s (d :: rest) j, []) := by
    intro j hj
    have hj' := List.mem_range.mp hj
    simpa using tsRun_tape crashes em j (d :: rest) 0 s (Nat.zero_le _) (by simpa using hj')
  rw [tsLoop_done, hd]
  · simp only [List.nil_append, List.singleton_append]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun j hj => by simp [Function.comp_def, hall j hj]
  · rw [hd]
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    simp [hall j hj]
  · rw [hd]
    simp only [List.length_map, List.length_range]
    omega

/-- Without `crashes`, `runMachineOutcomes` lists the outcomes `outcomesOf` lists, in the same order. -/
theorem tsOutcomes_eq (s : α) (ds : List (α × Option α)) (em : List α) :
    tsOutcomes false s ds em = outcomesOf false s ds em := by
  cases ds with
  | nil => simp [tsOutcomes, outcomesOf, lastState, failOutcomes]
  | cons d rest => rw [tsOutcomes_cons, range_pointAt_false]; simp [outcomesOf]

/-- With `crashes`, it lists them in another order: it takes the choices as the run meets them (the process may die, then the effect may fail,
and so on), where `outcomesOf` lists the failures before the deaths. -/
theorem tsOutcomes_perm (s : α) (ds : List (α × Option α)) (em : List α) :
    (tsOutcomes true s ds em).Perm (outcomesOf true s ds em) := by
  cases ds with
  | nil => simp [tsOutcomes, outcomesOf, lastState, failOutcomes]
  | cons d rest =>
    rw [tsOutcomes_cons]
    simp only [outcomesOf, Bool.true_and, List.isEmpty_cons, Bool.not_false, ite_true, List.cons_append]
    exact List.Perm.cons _ (range_pointAt_true _ _)

end ChiselTla
