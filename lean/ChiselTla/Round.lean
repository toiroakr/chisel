import ChiselTla.Decimal

/-!
# Rounding a quotient in the TLA+ translation

`round(x, scale, mode)` and `divide(a, b, scale, mode)` of `src/model.ts` work out `x * 10^scale = n / d` and give the whole count `n / d`
rounded as `mode` says, which is what a decimal of `scale` places holds (`roundedAt` in `src/exact.ts`). `Compiler.roundedValue` in
`src/tla.ts` writes it on the two integers, in TLA+, with a floor division `q = a \div b` and a remainder `r = a % b` of the sign-normalised
pair (TLC takes no other divisor in `%`, and `Rational` keeps its denominator positive):

    LET a == (IF d < 0 THEN 0 - n ELSE n) IN LET b == (IF d < 0 THEN 0 - d ELSE d) IN LET q == a \div b IN LET r == a % b IN
      IF r = 0 THEN q ELSE <the mode>

`roundSource` below is `roundedAt` on a fraction, line by line (the bigint `/` and `%` of TypeScript truncate: `Int.tdiv` and `Int.tmod`),
and `roundTla` is the formula above (`Int.ediv` and `Int.emod`, the floor division and the non-negative remainder TLC computes: checked by
running TLC on `(-7) \div 2 = -4`, `7 \div (-2) = -4` and `(-7) % 2 = 1`). `round_agree` proves, for each of the seven modes, that they give
one answer for every pair with a divisor that is not zero, and none where it is zero (a `Rational` refuses a zero denominator, and TLC meets
`The second argument of \div is 0`). What is not covered: the text of the line (`test/tla-round.test.ts` runs it in TLC for every mode, the
negatives and the exact ties, against the answers `roundedAt` gives), the reduction of a fraction by its greatest divisor that `Rational` makes
(`conformance/generate.ts` writes vectors of reduced and unreduced pairs, which `lake exe conformance` compares with `roundOfFraction`), and the
32-bit range of TLC, where an overflow is an evaluation error and the check is `undetermined`.
-/
namespace ChiselTla

/-- The modes of `Rounding` in `src/exact.ts`. -/
inductive Rounding where
  | halfUp | halfDown | halfEven | up | down | ceiling | floor
  deriving DecidableEq, Repr

/-- `roundedAt` of `src/exact.ts` on the fraction `n / d`, `d` positive, as the units it returns. -/
def roundSource (mode : Rounding) (n d : Int) : Int :=
  let fl := if n ≥ 0 then n.tdiv d else -((-n + d - 1).tdiv d)
  let rem := n - fl * d
  if rem = 0 then fl else
  let ceil := fl + 1
  let twice := rem * 2
  let away := if n ≥ 0 then ceil else fl
  let toward := if n ≥ 0 then fl else ceil
  match mode with
  | .floor => fl
  | .ceiling => ceil
  | .up => away
  | .down => toward
  | _ =>
    if twice < d then fl else if twice > d then ceil else
    match mode with
    | .halfUp => away
    | .halfDown => toward
    | _ => if fl.tmod 2 = 0 then fl else ceil

/-- What `roundedAt` is given: a `Rational` keeps its denominator positive and refuses a zero one. -/
def roundOfFraction (mode : Rounding) (n d : Int) : Option Int :=
  if d = 0 then none else if d < 0 then some (roundSource mode (-n) (-d)) else some (roundSource mode n d)

/-- The line `Compiler.roundedValue` writes, as TLC evaluates it. -/
def roundTla (mode : Rounding) (n d : Int) : Option Int :=
  if d = 0 then none else
  let a := if d < 0 then -n else n
  let b := if d < 0 then -d else d
  let q := a / b
  let r := a % b
  some (if r = 0 then q else
    match mode with
    | .floor => q
    | .ceiling => q + 1
    | .up => if a ≥ 0 then q + 1 else q
    | .down => if a ≥ 0 then q else q + 1
    | .halfUp => if 2 * r < b then q else if 2 * r > b then q + 1 else if a ≥ 0 then q + 1 else q
    | .halfDown => if 2 * r < b then q else if 2 * r > b then q + 1 else if a ≥ 0 then q else q + 1
    | .halfEven => if 2 * r < b then q else if 2 * r > b then q + 1 else if q % 2 = 0 then q else q + 1)

/-- The floor `roundSource` works out is the one TLC gives, and the remainder is `n - floor * d`. -/
theorem floor_rem (n d : Int) (hd : 0 < d) :
    (if n ≥ 0 then n.tdiv d else -((-n + d - 1).tdiv d)) = n / d ∧ n - n / d * d = n % d := by
  have key : n - n / d * d = n % d := by
    have := Int.mul_ediv_add_emod n d
    have e : d * (n / d) = n / d * d := Int.mul_comm _ _
    omega
  refine ⟨?_, key⟩
  by_cases hn : n ≥ 0
  · simp only [hn, ite_true]; exact Int.tdiv_eq_ediv_of_nonneg hn
  · simp only [hn, ite_false]
    have hm : 0 ≤ -n + d - 1 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hm]
    -- m = d * k + s with 0 ≤ s < d gives n = d * (-k) + (d - 1 - s), so the floor of n / d is -k
    have h1 := Int.mul_ediv_add_emod (-n + d - 1) d
    have h2 := Int.emod_nonneg (-n + d - 1) (Int.ne_of_gt hd)
    have h3 := Int.emod_lt_of_pos (-n + d - 1) hd
    have e : d * (-((-n + d - 1) / d)) = -(d * ((-n + d - 1) / d)) := by rw [Int.mul_neg]
    have h4 := (Int.ediv_emod_unique hd (a := n) (q := -((-n + d - 1) / d)) (r := d - 1 - (-n + d - 1) % d)).mpr
      ⟨by omega, by omega, by omega⟩
    exact h4.1.symm

theorem tmod_two (z : Int) : (z.tmod 2 = 0) ↔ (z % 2 = 0) := by
  constructor
  · intro h; exact Int.dvd_iff_emod_eq_zero.mp (Int.dvd_of_tmod_eq_zero h)
  · intro h; exact Int.tmod_eq_zero_of_dvd (Int.dvd_iff_emod_eq_zero.mpr h)

/-- Every mode: the formula TLC evaluates is the rounding of `roundedAt`, for a divisor that is positive. -/
theorem round_agree_pos (mode : Rounding) (n d : Int) (hd : 0 < d) :
    roundTla mode n d = some (roundSource mode n d) := by
  have ⟨h1, h2⟩ := floor_rem n d hd
  have hd0 : d ≠ 0 := by omega
  have hdn : ¬ d < 0 := by omega
  simp only [roundTla, roundSource, hd0, hdn, ite_false, h1, h2, tmod_two]
  cases mode <;> simp only [Int.mul_comm 2 (n % d)]

/-- Every mode, every divisor: the formula TLC evaluates answers what `roundedAt` answers on the fraction, and neither answers for a zero divisor. -/
theorem round_agree (mode : Rounding) (n d : Int) : roundTla mode n d = roundOfFraction mode n d := by
  by_cases h0 : d = 0
  · simp [roundTla, roundOfFraction, h0]
  by_cases hn : d < 0
  · have hp : 0 < -d := by omega
    have := round_agree_pos mode (-n) (-d) hp
    have h1 : ¬ (-d < 0) := by omega
    have h2 : ¬ (-d = 0) := by omega
    simp only [roundTla, h2, h1, ite_false] at this
    simp only [roundTla, roundOfFraction, h0, hn, ite_false, ite_true, this]
  · have hp : 0 < d := by omega
    simp only [roundOfFraction, h0, hn, ite_false]
    exact round_agree_pos mode n d hp

-- Vectors worked out by hand, the ties and the signs `test/tla-round.test.ts` runs against TLC: 5/2, -5/2, 7/2, -7/2, 1/3 and 2/3 and a negative divisor.
example : roundOfFraction .halfUp 5 2 = some 3 := by decide
example : roundOfFraction .halfUp (-5) 2 = some (-3) := by decide
example : roundOfFraction .halfDown (-5) 2 = some (-2) := by decide
example : roundOfFraction .halfEven 5 2 = some 2 := by decide
example : roundOfFraction .halfEven 7 2 = some 4 := by decide
example : roundOfFraction .halfEven (-7) 2 = some (-4) := by decide
example : roundOfFraction .up (-1) 3 = some (-1) := by decide
example : roundOfFraction .down (-2) 3 = some 0 := by decide
example : roundOfFraction .ceiling (-2) 3 = some 0 := by decide
example : roundOfFraction .floor (-1) 3 = some (-1) := by decide
example : roundOfFraction .floor 1 (-3) = some (-1) := by decide
example : roundOfFraction .halfEven 1 0 = none := by decide
example : roundTla .halfEven 7 (-2) = some (-4) := by decide
example : roundTla .floor 1 0 = none := by decide

end ChiselTla
