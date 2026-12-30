import QG.Scalar.BlackHoles.Binding.PrivateRegisters.Calibration

/-! Exact normalization of both scalar price rows. All band energies are
the canonical sums of ordinary frequencies on the same momentum tuple. -/

noncomputable section

namespace QG.Scalar.Binding

open QG.ScalarModel QG.ScalarModel.BH

variable {b : Radius} (p : Body.Calibration b) (c : Constants)

private theorem bandSum_nonneg {n : ℕ} (k : Shell n) (I : Set ℝ) :
    0 ≤ Body.bandSum c k I := by
  unfold Body.bandSum
  apply Finset.sum_nonneg
  intro j _
  split
  · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  · exact le_rfl

/-- In the hard row the low band is paid separately. In the static row it
enters the same calibrated power as the filling band. -/
def rowBudget {n : ℕ} (a : ℝ) (hard : Bool) (k : Shell n) : ℝ :=
  if hard then Body.bandSum c k (Body.filling a)
  else Body.bandSum c k (Body.low a) + Body.bandSum c k (Body.filling a)

def rowCharge {n : ℕ} (a : ℝ) (hard : Bool) (k : Shell n) : ℝ :=
  Body.price p c a hard k - if hard then Body.bandSum c k (Body.low a) else 0

theorem rowCharge_eq {n : ℕ} (a : ℝ) (hard : Bool) (k : Shell n) :
    rowCharge p c a hard k = Body.charge p hard (a * rowBudget c a hard k) := by
  cases hard <;> simp [rowCharge, rowBudget, Body.price]

theorem rowBudget_nonneg {n : ℕ} (a : ℝ) (hard : Bool) (k : Shell n) :
    0 ≤ rowBudget c a hard k := by
  cases hard
  · exact add_nonneg (bandSum_nonneg c k _) (bandSum_nonneg c k _)
  · exact bandSum_nonneg c k _

private theorem kappa_positive (hard : Bool) : 0 < Body.kappa p hard := by
  have hχ : 0 < p.χ := zero_lt_one.trans_le p.volume.1.1
  have hκ := p.price.1
  cases hard <;> simp only [Body.kappa, Bool.false_eq_true, ↓reduceIte, mul_one] <;> positivity

/-- Inverse calibrated price, valid also when the charged band is empty. -/
theorem rowBudget_eq {n : ℕ} {a : ℝ} (ha : 0 < a) (hard : Bool) (k : Shell n) :
    rowBudget c a hard k = (rowCharge p c a hard k / Body.kappa p hard) ^ (8 / 3 : ℝ) / a := by
  rw [rowCharge_eq, Body.charge, mul_div_cancel_left₀ _ (kappa_positive p hard).ne',
    ← Real.rpow_mul (mul_nonneg ha.le (rowBudget_nonneg c a hard k)),
    show (3 / 8 : ℝ) * (8 / 3) = 1 by norm_num, Real.rpow_one, mul_div_cancel_left₀ _ ha.ne']

/-- Pointwise support estimate at a realized row. The relative error is
uniform in the momentum, spin, copy and tuple size and uses the row's
unchanged charge window. -/
theorem rowCharge_relative {n : ℕ} {a : ℝ} (ha : 0 < a) {copy hard : Bool}
    {q : Space3} {k : Shell n} {σ : Spins n} (hr : Body.row p c a copy hard q k σ) :
    |rowCharge p c a hard k / a - 1| ≤ 8 * a ^ (-1 / 4 : ℝ) := by
  have hwindow : |rowCharge p c a hard k - a| ≤ 8 * a ^ (3 / 4 : ℝ) := hr.2.2.2.1
  rw [show rowCharge p c a hard k / a - 1 = (rowCharge p c a hard k - a) / a by
    rw [sub_div, div_self ha.ne'], abs_div, abs_of_pos ha]
  refine ((div_le_div_iff_of_pos_right ha).mpr hwindow).trans_eq ?_
  rw [mul_div_assoc, show a ^ (3 / 4 : ℝ) / a = a ^ (-1 / 4 : ℝ) by
    conv_lhs => rhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_sub ha]
    norm_num]

/-- Separate the varying relative row charge from the leading filling
scale at the exact coefficient fixed by calibration. -/
theorem rowBudget_scaled {n : ℕ} {a : ℝ} (ha : 0 < a) (hard : Bool) (k : Shell n) :
    rowBudget c a hard k =
      (rowCharge p c a hard k / a) ^ (8 / 3 : ℝ) *
        (Body.kappa p hard) ^ (-8 / 3 : ℝ) * a ^ (5 / 3 : ℝ) := by
  have hk := kappa_positive p hard
  have hq : 0 ≤ rowCharge p c a hard k := by
    rw [rowCharge_eq, Body.charge]
    exact mul_nonneg hk.le (Real.rpow_nonneg (mul_nonneg ha.le (rowBudget_nonneg c a hard k)) _)
  rw [rowBudget_eq p c ha, show rowCharge p c a hard k / Body.kappa p hard =
    (rowCharge p c a hard k / a) * ((Body.kappa p hard)⁻¹ * a) by field_simp]
  rw [Real.mul_rpow (div_nonneg hq ha.le) (by positivity), Real.mul_rpow (by positivity) ha.le,
    Real.inv_rpow hk.le, ← Real.rpow_neg hk.le, mul_div_assoc, mul_div_assoc]
  rw [show a ^ (8 / 3 : ℝ) / a = a ^ (5 / 3 : ℝ) by
    conv_lhs => rhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_sub ha]
    norm_num]
  rw [mul_assoc]
  rw [show (-(8 / 3) : ℝ) = -8 / 3 by ring]

end QG.Scalar.Binding
