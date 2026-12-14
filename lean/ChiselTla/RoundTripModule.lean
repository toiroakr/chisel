import ChiselTla.RoundTrip
import ChiselTla.Module
import ChiselTla.ModuleInterleave
import ChiselTla.ModuleInduction

/-!
# Reading the module back: `readModule sh fuel (renderModule sh fills) = some fills`

A line is read by its pattern: the text outside the holes is dropped as it is, and each hole is read by `pTX`, which `rt_tx` shows gives the tree back
when what follows is no identifier character, access or bracket. `Pattern.ok` says that of the text after each hole.
-/
set_option linter.unusedSimpArgs false

namespace ChiselTla

theorem dropLit_append (s r : List Char) : dropLit s (s ++ r) = some r := by
  simp [dropLit]

theorem read_fill (fuel : Nat) : ∀ (p : Pattern) (ts : List TX) (rest : List Char),
    Pattern.ok p = true → ts.length = Pattern.holes p → (∀ t ∈ ts, t.wf = true ∧ t.size ≤ fuel) →
    Pattern.read fuel p (Pattern.fill p ts ++ rest) = some (ts, rest)
  | [], ts, rest, _, hl, _ => by
    have : ts = [] := List.length_eq_zero_iff.mp (by simpa [Pattern.holes] using hl)
    subst this
    simp [Pattern.fill, Pattern.read]
  | .lit s :: p, ts, rest, hok, hl, hts => by
    have ih := read_fill fuel p ts rest (by simpa [Pattern.ok] using hok) (by simpa [Pattern.holes] using hl) hts
    simp [Pattern.fill, Pattern.read, dropLit_append, ih]
  | .hole :: p, ts, rest, hok, hl, hts => by
    cases ts with
    | nil => simp [Pattern.holes] at hl
    | cons t ts =>
      have hl' : ts.length = Pattern.holes p := by simpa [Pattern.holes] using hl
      have hts' : ∀ u ∈ ts, u.wf = true ∧ u.size ≤ fuel := fun u hu => hts u (List.mem_cons_of_mem _ hu)
      have ht := hts t (by simp)
      have hs : Stop (Pattern.fill p ts ++ rest) ∧ Pattern.ok p = true := by
        match p, hok with
        | .lit [] :: _, hok => simp [Pattern.ok] at hok
        | .lit (c :: cs) :: p', hok =>
          simp only [Pattern.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
          obtain ⟨hc, hp'⟩ := hok
          refine ⟨?_, by simpa [Pattern.ok] using hp'⟩
          intro d hd
          simp only [Pattern.fill, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hd
          subst hd
          rcases hc with (((h | h) | h) | h) | h <;> subst h <;> decide
        | .hole :: _, hok => simp [Pattern.ok] at hok
        | [], hok => simp [Pattern.ok] at hok
      have h1 := (rt_tx t).1 fuel _ ht.1 hs.1 ht.2
      have ih := read_fill fuel p ts rest hs.2 hl' hts'
      simp only [Pattern.fill, List.append_assoc]
      simp [Pattern.read, h1, ih]

theorem holesSep_holes : ∀ n, Pattern.holes (holesSep n) = n
  | 0 => rfl
  | 1 => by simp [holesSep, Pattern.holes]
  | n + 2 => by simp [holesSep, Pattern.holes, holesSep_holes (n + 1)]

theorem holesSep_ok (post : String) : ∀ n, Pattern.ok (holesSep n ++ [lits ("}" ++ post ++ "\n")]) = true
  | 0 => by simp [holesSep, Pattern.ok, lits]
  | 1 => by simp [holesSep, Pattern.ok, lits]
  | n + 2 => by
    have ih := holesSep_ok post (n + 1)
    simp [holesSep, Pattern.ok, ih]

theorem setPattern_ok (pre post : String) (n : Nat) : Pattern.ok (setPattern pre n post) = true := by
  have h := holesSep_ok post n
  simp only [setPattern, List.singleton_append, Pattern.ok]
  exact h

inductive Fit : List Pattern → Fills → Prop
  | nil : Fit [] []
  | cons (p : Pattern) (f : List TX) (ps : List Pattern) (fs : Fills) : f.length = Pattern.holes p → Fit ps fs → Fit (p :: ps) (f :: fs)

theorem readLines_renderLines (fuel : Nat) : ∀ (ps : List Pattern) (fs : Fills), (∀ p ∈ ps, Pattern.ok p = true) →
    Fit ps fs → (∀ f ∈ fs, ∀ t ∈ f, t.wf = true ∧ t.size ≤ fuel) →
    readLines fuel ps (renderLines ps fs) = some fs := by
  intro ps fs hok hf hts
  induction hf with
  | nil => simp [renderLines, readLines]
  | @cons p f ps fs hl _ ih =>
    have h1 := read_fill fuel p f (renderLines ps fs) (hok p (by simp)) hl (hts f (by simp))
    have h2 := ih (fun q hq => hok q (List.mem_cons_of_mem _ hq)) (fun g hg => hts g (List.mem_cons_of_mem _ hg))
    simp [renderLines, readLines, h1, h2]

theorem reqPattern_ok (sh : Shape) (i : Nat) (tag : String) : Pattern.ok (sh.reqPattern i tag) = true := by
  unfold Shape.reqPattern
  split <;> simp [Pattern.ok, lits]

theorem trPattern_ok (i : Nat) (k : TrKind) : Pattern.ok (trPattern i k) = true := by
  cases k <;> simp [trPattern, trPatternWith, Pattern.ok, lits]

theorem textLine_ok (s : String) : Pattern.ok (textLine s) = true := by
  simp [textLine, Pattern.ok, lits]

theorem goalLines_ok (sh : Shape) : ∀ p ∈ sh.goalLines, Pattern.ok p = true := by
  simp [Shape.goalLines, indexed, Pattern.ok, lits]

theorem terminalLines_ok (sh : Shape) : ∀ p ∈ sh.terminalLines, Pattern.ok p = true := by
  unfold Shape.terminalLines
  split <;> simp [textLine, Pattern.ok, lits]

theorem lines_ok (sh : Shape) : ∀ p ∈ sh.lines, Pattern.ok p = true := by
  simp [Shape.lines, List.forall_mem_append, List.mem_ite_nil_right, indexed, textLine_ok, setPattern_ok, reqPattern_ok, trPattern_ok,
    Pattern.ok, lits]
  intro a ha
  rcases ha with ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨x, y, _, rfl⟩ | ⟨x, y, _, rfl⟩ | hg | ht | rfl
  all_goals first | exact goalLines_ok sh _ hg | exact terminalLines_ok sh _ ht | simp [textLine_ok, setPattern_ok, reqPattern_ok, trPattern_ok, Pattern.ok, lits]

theorem readModule_render (sh : Shape) (fills : Fills) (fuel : Nat) (hf : Fit sh.lines fills)
    (hts : ∀ f ∈ fills, ∀ t ∈ f, t.wf = true ∧ t.size ≤ fuel) :
    readModule fuel sh (renderModule sh fills) = some fills :=
  readLines_renderLines fuel sh.lines fills (lines_ok sh) hf hts

theorem trPatternWith_ok (pre : String) (i : Nat) (k : TrKind) : Pattern.ok (trPatternWith pre i k) = true := by
  cases k <;> simp [trPatternWith, Pattern.ok, lits]

theorem ilines_ok (sh : IShape) : ∀ p ∈ sh.lines, Pattern.ok p = true := by
  simp [IShape.lines, List.forall_mem_append, List.mem_ite_nil_right, indexed, textLine_ok, setPattern_ok, trPatternWith_ok,
    Pattern.ok, lits]
  intro a ha
  rcases ha with ⟨_, _, rfl⟩ | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨x, y, _, rfl⟩ | rfl
  all_goals simp [textLine_ok, setPattern_ok, trPatternWith_ok, Pattern.ok, lits]

theorem readInterleave_render (sh : IShape) (fills : Fills) (fuel : Nat) (hf : Fit sh.lines fills)
    (hts : ∀ f ∈ fills, ∀ t ∈ f, t.wf = true ∧ t.size ≤ fuel) :
    readInterleave fuel sh (renderInterleave sh fills) = some fills :=
  readLines_renderLines fuel sh.lines fills (ilines_ok sh) hf hts

theorem ok_two_lits : ∀ (p : Pattern) (a b : List Char), Pattern.ok (p ++ [.lit a, .lit b]) = Pattern.ok (p ++ [.lit a])
  | [], a, b => by simp [Pattern.ok]
  | .lit s :: p, a, b => by simp [Pattern.ok, ok_two_lits p a b]
  | .hole :: [], a, b => by cases a <;> simp [Pattern.ok]
  | .hole :: .lit s :: p, a, b => by cases s <;> simp [Pattern.ok, ok_two_lits p a b]
  | .hole :: .hole :: p, a, b => by simp [Pattern.ok]

theorem about_ok (sh : NShape) (body : Pattern) (h : Pattern.ok (body ++ [lits " PROOF BY DEF "]) = true) : Pattern.ok (sh.about body) = true := by
  unfold NShape.about
  simp only [lits, List.singleton_append, Pattern.ok, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
  rw [ok_two_lits body " PROOF BY DEF ".toList (sh.defs ++ "\n").toList]
  exact h

theorem transitionLine_ok (sh : NShape) : Pattern.ok sh.transitionLine = true :=
  about_ok sh _ (by simp [Pattern.ok, lits])

theorem requireLines_ok (sh : NShape) (tag : String) : ∀ b ∈ sh.requireLines tag, Pattern.ok b = true := by
  intro b hb
  simp only [NShape.requireLines, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl
  · exact about_ok sh _ (by simp [Pattern.ok, lits])
  · exact about_ok sh _ (by simp [Pattern.ok, lits])

theorem nlines_ok (sh : NShape) : ∀ p ∈ sh.lines, Pattern.ok p = true := by
  simp only [NShape.lines, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, indexed, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact textLine_ok _
  · exact textLine_ok _
  · simp [Pattern.ok, lits]
  · intro x hx
    split at hx
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact textLine_ok _
    · simp at hx
  · simp [Pattern.ok]
  · simp [Pattern.ok]
  · exact setPattern_ok _ _ _
  · intro j _
    simp [Pattern.ok, lits]
  · simp [NShape.initialLine, Pattern.ok, lits]
  · exact about_ok sh _ (by simp [Pattern.ok, lits])
  · exact about_ok sh _ (by simp [Pattern.ok, lits])
  · intro j _
    exact about_ok sh _ (by simp [Pattern.ok, lits])
  · intro j _
    exact transitionLine_ok sh
  · intro a _
    exact requireLines_ok sh a
  · simp [Pattern.ok, lits]

theorem readInduction_render (sh : NShape) (fills : Fills) (fuel : Nat) (hf : Fit sh.lines fills)
    (hts : ∀ f ∈ fills, ∀ t ∈ f, t.wf = true ∧ t.size ≤ fuel) :
    readInduction fuel sh (renderInduction sh fills) = some fills :=
  readLines_renderLines fuel sh.lines fills (nlines_ok sh) hf hts

end ChiselTla
