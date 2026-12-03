import ChiselTla.Parse

/-!
# What the round trip rests on: spans, digits, names and strings
-/
set_option linter.unusedSimpArgs false

namespace ChiselTla

/-- What follows a token that ends in identifier characters: not another one. -/
def Tok (rest : List Char) : Prop := ∀ c ∈ rest.head?, isIdentChar c = false

/-- What follows a whole form: not another identifier character, and no access. -/
def Stop (rest : List Char) : Prop := ∀ c ∈ rest.head?, isIdentChar c = false ∧ c ≠ '.' ∧ c ≠ '['

theorem Stop.tok {rest : List Char} (h : Stop rest) : Tok rest := fun c hc => (h c hc).1

theorem spanBy_append (p : Char → Bool) (xs rest : List Char) (hx : xs.all p = true)
    (hr : ∀ c ∈ rest.head?, p c = false) : spanBy p (xs ++ rest) = (xs, rest) := by
  induction xs with
  | nil =>
    cases rest with
    | nil => simp [spanBy]
    | cons c cs => have := hr c (by simp); simp [spanBy, this]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    simp [spanBy, hx.1, ih hx.2]

theorem digit_char (d : Nat) (h : d < 10) : isDigit (Char.ofNat (48 + d)) = true := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digit_val (d : Nat) (h : d < 10) : (Char.ofNat (48 + d)).toNat - 48 = d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digit_ne_zero (d : Nat) (h : d < 10) (h0 : d ≠ 0) : (Char.ofNat (48 + d) != '0') = true := by
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digitsOf_all (n : Nat) : (digitsOf n).all isDigit = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digitsOf]
    split
    · simp [digit_char n (by assumption)]
    · rename_i h
      simp only [List.all_append, Bool.and_eq_true]
      refine ⟨ih (n / 10) (by omega), ?_⟩
      simp [digit_char (n % 10) (by omega)]

theorem readNat_append (xs : List Char) (c : Char) : readNat (xs ++ [c]) = readNat xs * 10 + (c.toNat - 48) := by
  simp [readNat, List.foldl_append]

theorem readNat_digitsOf (n : Nat) : readNat (digitsOf n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digitsOf]
    split
    · rename_i h
      simp [readNat, digit_val n h]
    · rename_i h
      rw [readNat_append, ih (n / 10) (by omega), digit_val (n % 10) (by omega)]
      omega

theorem digitsOf_ne_nil (n : Nat) : digitsOf n ≠ [] := by
  rw [digitsOf]; split <;> simp

theorem digitsOf_head (n : Nat) (hn : n ≠ 0) : ∃ c cs, digitsOf n = c :: cs ∧ (c != '0') = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digitsOf]
    split
    · rename_i h
      exact ⟨_, [], rfl, digit_ne_zero n h hn⟩
    · rename_i h
      obtain ⟨c, cs, hc, hne⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨c, cs ++ [Char.ofNat (48 + n % 10)], by rw [hc]; rfl, hne⟩

theorem digitsOf_canonical (n : Nat) : canonical (digitsOf n) = true := by
  by_cases h : n = 0
  · subst h; rw [digitsOf]; simp [canonical, isDigit]
  · obtain ⟨c, cs, hc, hne⟩ := digitsOf_head n h
    have hall := digitsOf_all n
    rw [hc] at hall ⊢
    simp only [canonical, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨hall, Or.inl hne⟩

/-- The digits of `n`, then anything that is not an identifier character, are read as the digits of `n`. -/
theorem span_digits (n : Nat) (rest : List Char) (h : Tok rest) :
    spanBy isDigit (digitsOf n ++ rest) = (digitsOf n, rest) := by
  refine spanBy_append _ _ _ (digitsOf_all n) ?_
  intro c hc
  have := h c hc
  simp only [isIdentChar, Bool.or_eq_false_iff] at this
  exact this.1.2

theorem span_ident (s : List Char) (rest : List Char) (hs : s.all isIdentChar = true) (h : Tok rest) :
    spanBy isIdentChar (s ++ rest) = (s, rest) := spanBy_append _ _ _ hs h

/-! ## Strings -/

theorem parseStr_escape (s : List Char) (rest : List Char) :
    parseStr (s.flatMap escape ++ '"' :: rest) = some (s, rest) := by
  induction s with
  | nil => simp [parseStr]
  | cons c cs ih =>
    by_cases h1 : c = '"'
    · subst h1; simp [escape, parseStr, unescape, ih]
    by_cases h2 : c = '\\'
    · subst h2; simp [escape, parseStr, unescape, ih]
    by_cases h3 : c = '\t'
    · subst h3; simp [escape, parseStr, unescape, ih]
    by_cases h4 : c = '\n'
    · subst h4; simp [escape, parseStr, unescape, ih]
    by_cases h5 : c = '\u000c'
    · subst h5; simp [escape, parseStr, unescape, ih]
    by_cases h6 : c = '\r'
    · subst h6; simp [escape, parseStr, unescape, ih]
    simp only [escape, h1, h2, h3, h4, h5, h6, ite_false, List.flatMap_cons, List.cons_append, List.nil_append]
    simp [parseStr, h2, h3, h4, h5, h6, ih]

end ChiselTla
