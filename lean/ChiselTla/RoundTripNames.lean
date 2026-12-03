import ChiselTla.RoundTripBase

/-!
# Names: what is read back as the name that was written
-/
set_option linter.unusedSimpArgs false

namespace ChiselTla

/-- The words the text gives a meaning of its own where an atom or a parenthesised form begins. -/
def reserved : List String := ["TRUE", "FALSE", "Null", "Len", "Step", "IF", "LET", "CHOOSE"]

/-- A name of the state or of the command: an identifier no word of the text and no generated name reads as. -/
def wfRoot (s : String) : Bool := isIdent s && !(reserved.contains s) && classify s.toList == .root s

def wfName : VName → Bool
  | .root s => wfRoot s
  | _ => true

theorem isPrefixOf_self_append (pre l : List Char) : pre.isPrefixOf (pre ++ l) = true := by
  induction pre with
  | nil => rfl
  | cons c cs ih => simp [List.isPrefixOf, ih]

theorem genName_self (pre : List Char) (mk : Nat → VName) (n : Nat) :
    genName pre mk (pre ++ digitsOf n) = some (mk n) := by
  simp [genName, digitsOf_canonical, readNat_digitsOf, isPrefixOf_self_append, List.drop_left']

theorem genName_other (pre other : List Char) (mk : Nat → VName) (ds : List Char) (h : pre.isPrefixOf (other ++ ds) = false) :
    genName pre mk (other ++ ds) = none := by
  simp [genName, h]

theorem classify_elem (n : Nat) : classify ("element".toList ++ digitsOf n) = .elem n := by
  rw [classify, genName_self]

theorem classify_idx (n : Nat) : classify ("index".toList ++ digitsOf n) = .idx n := by
  rw [classify, genName_other "element".toList "index".toList _ _ (by rfl), genName_self]

theorem classify_loc (n : Nat) : classify ("local".toList ++ digitsOf n) = .loc n := by
  rw [classify, genName_other "element".toList "local".toList _ _ (by rfl),
    genName_other "index".toList "local".toList _ _ (by rfl), genName_self]

theorem classify_render (x : VName) (h : wfName x = true) : classify (renderName x) = x := by
  cases x with
  | root s =>
    simp only [wfName, wfRoot, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  | elem n => exact classify_elem n
  | idx n => exact classify_idx n
  | loc n => exact classify_loc n

theorem digitName_all (pre : List Char) (n : Nat) (h : pre.all isIdentChar = true) : (pre ++ digitsOf n).all isIdentChar = true := by
  rw [List.all_append, h]
  have := digitsOf_all n
  simp only [Bool.true_and]
  revert this
  generalize digitsOf n = ds
  induction ds with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨by simp [isIdentChar, h1], ih h2⟩

theorem renderName_all (x : VName) (h : wfName x = true) : (renderName x).all isIdentChar = true := by
  cases x with
  | root s =>
    simp only [wfName, wfRoot, Bool.and_eq_true] at h
    have hi := h.1.1
    simp only [isIdent] at hi
    simp only [renderName]
    revert hi
    cases s.toList with
    | nil => simp
    | cons c cs =>
      intro h
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨by simp [isIdentChar, h.1], h.2⟩
  | elem n => exact digitName_all "element".toList n (by decide)
  | idx n => exact digitName_all "index".toList n (by decide)
  | loc n => exact digitName_all "local".toList n (by decide)

end ChiselTla
