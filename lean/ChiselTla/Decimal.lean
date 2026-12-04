import ChiselTla.Core

/-!
# Decimals in the TLA+ translation

TLA+ has integers only, so `Compiler` in `src/tla.ts` writes a decimal of scale `s` as the whole count of units of 10^-s (1.25 in
`decimal(2)` is 125) and a comparison with a decimal in it in units of the finest scale among its two operands (`decimalComparison`).
This file proves that the integers compare as the decimals do: the order, the equality and the inequality of two decimals of any
scales are the order, the equality and the inequality of their counts at any common scale at least as fine as both.

The source side is `Decimal.comparedTo` of decimal.js, an exact comparison of the values `units / 10^scale`, written by
cross-multiplication so that no rational number is needed. What is not covered: the digits of a decimal (the translation reads them from
the text of the value, `digitsOf` in `src/tla-decimal.ts`; the translation validation and `test/tla-decimal.test.ts` compare it with
decimal.js's own arithmetic), the scale of a field (it comes from the field's schema), and the order TypeScript evaluates an expression in.

Arithmetic: the sum and the difference of two decimals, written on their counts at a scale at least as fine as both, are the exact sum and
difference (`add_agree`, `sub_agree`), the product of the counts at the sum of the scales is the exact product (`mul_agree`), and a result
of a finer scale than the field that stores it is written only where its count divides exactly (`store_agree`), as TypeScript keeps a
decimal whose trailing digits are zero. Rounding a quotient into a decimal is in `Round.lean`; `quotient` on its own is not translated.
-/
namespace ChiselTla

/-- A decimal: a whole count of units of 10^-scale. -/
structure Dec where
  units : Int
  scale : Nat

/-- The count of units at a finer scale `m`, which is what the translation writes (`(10^(m-s) * a)` for a position, the exact units for a constant). -/
def Dec.at (a : Dec) (m : Nat) : Int := a.units * 10 ^ (m - a.scale)

/-- The comparison of the values `units / 10^scale`, by cross-multiplication. -/
def Op.dec : Op → Dec → Dec → Bool
  | .eq, a, b => decide (a.units * 10 ^ b.scale = b.units * 10 ^ a.scale)
  | .ne, a, b => !decide (a.units * 10 ^ b.scale = b.units * 10 ^ a.scale)
  | .lt, a, b => decide (a.units * 10 ^ b.scale < b.units * 10 ^ a.scale)
  | .le, a, b => decide (a.units * 10 ^ b.scale ≤ b.units * 10 ^ a.scale)
  | .gt, a, b => decide (a.units * 10 ^ b.scale > b.units * 10 ^ a.scale)
  | .ge, a, b => decide (a.units * 10 ^ b.scale ≥ b.units * 10 ^ a.scale)

theorem pow_pos' (k : Nat) : (0 : Int) < 10 ^ k := by
  induction k with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by decide)

/-- Counting both at the finer scale `m` multiplies each side by a positive power of ten, which keeps every order. -/
theorem at_cross (a b : Dec) (m : Nat) (ha : a.scale ≤ m) (hb : b.scale ≤ m) :
    a.at m * 10 ^ (a.scale + b.scale) = a.units * 10 ^ b.scale * 10 ^ m ∧
    b.at m * 10 ^ (a.scale + b.scale) = b.units * 10 ^ a.scale * 10 ^ m := by
  have hm : ∀ s, s ≤ m → (10 : Int) ^ (m - s) * 10 ^ s = 10 ^ m := fun s h => by
    rw [← Int.pow_add]; congr 1; omega
  unfold Dec.at
  constructor
  · calc a.units * 10 ^ (m - a.scale) * 10 ^ (a.scale + b.scale)
        = a.units * (10 ^ (m - a.scale) * 10 ^ a.scale) * 10 ^ b.scale := by
          rw [Int.pow_add]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = a.units * 10 ^ b.scale * 10 ^ m := by rw [hm _ ha]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · calc b.units * 10 ^ (m - b.scale) * 10 ^ (a.scale + b.scale)
        = b.units * (10 ^ (m - b.scale) * 10 ^ b.scale) * 10 ^ a.scale := by
          rw [Int.pow_add]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = b.units * 10 ^ a.scale * 10 ^ m := by rw [hm _ hb]; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem lt_at (a b : Dec) (m : Nat) (ha : a.scale ≤ m) (hb : b.scale ≤ m) :
    a.at m < b.at m ↔ a.units * 10 ^ b.scale < b.units * 10 ^ a.scale := by
  obtain ⟨h1, h2⟩ := at_cross a b m ha hb
  have hp : (0 : Int) < 10 ^ (a.scale + b.scale) := pow_pos' _
  have hq : (0 : Int) < 10 ^ m := pow_pos' _
  rw [← Int.mul_lt_mul_right hp, h1, h2, Int.mul_lt_mul_right hq]

theorem eq_at (a b : Dec) (m : Nat) (ha : a.scale ≤ m) (hb : b.scale ≤ m) :
    a.at m = b.at m ↔ a.units * 10 ^ b.scale = b.units * 10 ^ a.scale := by
  obtain ⟨h1, h2⟩ := at_cross a b m ha hb
  have hp : (0 : Int) < 10 ^ (a.scale + b.scale) := pow_pos' _
  have hq : (0 : Int) < 10 ^ m := pow_pos' _
  constructor
  · intro h
    have : a.at m * 10 ^ (a.scale + b.scale) = b.at m * 10 ^ (a.scale + b.scale) := by rw [h]
    rw [h1, h2] at this
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hq) this
  · intro h
    have : a.at m * 10 ^ (a.scale + b.scale) = b.at m * 10 ^ (a.scale + b.scale) := by
      rw [h1, h2, h]
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hp) this

/-- What TLA+ answers of the two counts is what the decimals' comparison is: the agreement of the translation of a comparison with a decimal in it. -/
theorem dec_cmp_agree (U : List String) (op : Op) (a b : Dec) (m : Nat) (ha : a.scale ≤ m) (hb : b.scale ≤ m) :
    op.tla U (.int (a.at m)) (.int (b.at m)) = some (op.dec a b) := by
  have hlt := lt_at a b m ha hb
  have hgt := lt_at b a m hb ha
  have heq := eq_at a b m ha hb
  cases op <;> simp [Op.tla, Op.dec, TVal.same, TVal.tkind, TVal.compat, TVal.deepEq]
  · by_cases h : a.at m = b.at m
    · simp [h, heq.mp h]
    · have h' : ¬ (a.units * 10 ^ b.scale = b.units * 10 ^ a.scale) := fun e => h (heq.mpr e)
      simp [h, h']
  · by_cases h : a.at m = b.at m
    · simp [h, heq.mp h]
    · have h' : ¬ (a.units * 10 ^ b.scale = b.units * 10 ^ a.scale) := fun e => h (heq.mpr e)
      simp [h, h']
  · exact hlt
  · rw [← Int.not_lt, ← Int.not_lt]; exact not_congr hgt
  · exact hgt
  · rw [← Int.not_lt, ← Int.not_lt]; exact not_congr hlt

/-- Two decimals are one value: their cross products agree, as `decimal.js` compares them. -/
def Dec.eqv (a b : Dec) : Prop := a.units * 10 ^ b.scale = b.units * 10 ^ a.scale

/-- The exact sum, difference and product of the values `units / 10^scale`. -/
def Dec.add (a b : Dec) : Dec := ⟨a.units * 10 ^ b.scale + b.units * 10 ^ a.scale, a.scale + b.scale⟩
def Dec.sub (a b : Dec) : Dec := ⟨a.units * 10 ^ b.scale - b.units * 10 ^ a.scale, a.scale + b.scale⟩
def Dec.mul (a b : Dec) : Dec := ⟨a.units * b.units, a.scale + b.scale⟩

/-- Counting a decimal at a finer scale keeps its value. -/
theorem at_eqv (a : Dec) (m : Nat) (ha : a.scale ≤ m) : Dec.eqv ⟨a.at m, m⟩ a := by
  unfold Dec.eqv Dec.at
  show a.units * 10 ^ (m - a.scale) * 10 ^ a.scale = a.units * 10 ^ m
  rw [Int.mul_assoc, ← Int.pow_add]; congr 2; omega

/-- A sum written on the counts at a scale `m` at least as fine as both sides is the exact sum. -/
theorem add_agree (a b : Dec) (m : Nat) (ha : a.scale ≤ m) (hb : b.scale ≤ m) :
    Dec.eqv ⟨a.at m + b.at m, m⟩ (Dec.add a b) := by
  obtain ⟨h1, h2⟩ := at_cross a b m ha hb
  unfold Dec.eqv Dec.add
  show (a.at m + b.at m) * 10 ^ (a.scale + b.scale) = (a.units * 10 ^ b.scale + b.units * 10 ^ a.scale) * 10 ^ m
  rw [Int.add_mul, h1, h2, Int.add_mul]

theorem sub_agree (a b : Dec) (m : Nat) (ha : a.scale ≤ m) (hb : b.scale ≤ m) :
    Dec.eqv ⟨a.at m - b.at m, m⟩ (Dec.sub a b) := by
  obtain ⟨h1, h2⟩ := at_cross a b m ha hb
  unfold Dec.eqv Dec.sub
  show (a.at m - b.at m) * 10 ^ (a.scale + b.scale) = (a.units * 10 ^ b.scale - b.units * 10 ^ a.scale) * 10 ^ m
  rw [Int.sub_mul, h1, h2, Int.sub_mul]

/-- A product is the product of the counts, at the sum of the scales. -/
theorem mul_agree (a b : Dec) : Dec.eqv ⟨a.units * b.units, a.scale + b.scale⟩ (Dec.mul a b) := by
  unfold Dec.eqv Dec.mul; rfl

/-- Storing a result of scale `n` into a field of the coarser scale `t` is a division of the count by 10^(n-t), kept only when it is exact, as TypeScript
keeps a decimal whose trailing digits are zero and refuses any other. -/
theorem store_agree (u : Int) (n t : Nat) (ht : t ≤ n) (h : u % 10 ^ (n - t) = 0) :
    Dec.eqv ⟨u / 10 ^ (n - t), t⟩ ⟨u, n⟩ := by
  have hd : (10 : Int) ^ (n - t) ∣ u := Int.dvd_of_emod_eq_zero h
  have hq : u / 10 ^ (n - t) * 10 ^ (n - t) = u := Int.ediv_mul_cancel hd
  unfold Dec.eqv
  show u / 10 ^ (n - t) * 10 ^ n = u * 10 ^ t
  conv => rhs; rw [← hq]
  rw [Int.mul_assoc, ← Int.pow_add]
  congr 2; omega

end ChiselTla
