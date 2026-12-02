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
decimal.js's own arithmetic), and arithmetic on decimals (the translator refuses it, see lean/README.md).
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
theorem dec_cmp_agree (op : Op) (a b : Dec) (m : Nat) (ha : a.scale ≤ m) (hb : b.scale ≤ m) :
    op.tla (.int (a.at m)) (.int (b.at m)) = some (op.dec a b) := by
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

end ChiselTla
