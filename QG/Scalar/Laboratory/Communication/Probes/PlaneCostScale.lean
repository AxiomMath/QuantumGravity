import QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation
import QG.Boson.Removal.Pair.Plane

/-! Pointwise comparison of the physical and comoving plane weights. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Removal QG.Scalar.Fields
open private firstLeg_dilatedShell_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation

set_option autoImplicit false

/-- A physical removal leg costs at most the square root of the dilation
factor relative to its comoving version. The polynomial weight is monotone. -/
theorem planeCostLeg_scale {L : ℝ} (hL : 1 ≤ L) (m : ℕ) (k : Space3) :
    (1 + ‖k‖) ^ m * removalWeight k ≤
      Real.sqrt L * ((1 + ‖L • k‖) ^ m * removalWeight (L • k)) := by
  have hPos : 0 < L := zero_lt_one.trans_le hL
  have hNorm : ‖L • k‖ = L * ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg hPos.le]
  have hSqrt : 1 ≤ Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hRad : Real.sqrt L * ‖L • k‖ ^ (-1 / 2 : ℝ) = ‖k‖ ^ (-1 / 2 : ℝ) := by
    rw [hNorm, Real.mul_rpow hPos.le (norm_nonneg k), ← mul_assoc, Real.sqrt_eq_rpow,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hPos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hPos _).ne', one_mul]
  have hWeight : removalWeight k ≤ Real.sqrt L * removalWeight (L • k) := by
    unfold removalWeight
    rw [mul_add, mul_one, hRad]
    exact add_le_add hSqrt le_rfl
  have hPoly : (1 + ‖k‖) ^ m ≤ (1 + ‖L • k‖) ^ m := by
    apply pow_le_pow_left₀ (by positivity)
    rw [hNorm]
    exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg k) hL)
  calc
    _ ≤ (1 + ‖L • k‖) ^ m * (Real.sqrt L * removalWeight (L • k)) :=
      mul_le_mul hPoly hWeight (removalWeight_nonneg k) (by positivity)
    _ = _ := by ring

private theorem norm_costPlane (m : ℕ) (F : MomentumPair → ℂ) (p : MomentumPair) :
    ‖costPlane m F p‖ = ‖F p‖ * ((1 + ‖p.1‖) ^ m * removalWeight p.1) *
      ((1 + ‖p.2‖) ^ m * removalWeight p.2) := by
  simp only [costPlane, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ (1 + ‖p.1‖) ^ m by positivity),
    Real.norm_of_nonneg (show 0 ≤ (1 + ‖p.2‖) ^ m by positivity),
    Real.norm_of_nonneg (removalWeight_nonneg p.1),
    Real.norm_of_nonneg (removalWeight_nonneg p.2)]

/-- Before changing the integration variable, the first-leg contraction
contributes three powers of the scale and the two weights contribute one. -/
theorem firstLeg_costPlane_scale {L : ℝ} (hL : 1 ≤ L) (m : ℕ)
    (a : Component) (K : Shell 3 → ℂ) (g : Amp) (p : MomentumPair) :
    ‖costPlane m (firstLeg a K g) p‖ ≤
      L ^ 4 * ‖costPlane m (firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ g)) (L • p)‖ := by
  have hPos : 0 < L := zero_lt_one.trans_le hL
  let F := firstLeg a (rareReturn_dilatedShell L K) (dilate L⁻¹ g)
  have hRaw : firstLeg a K g p = ((L ^ 3 : ℝ) : ℂ) * F (L • p) := by
    rw [show F (L • p) = _ from firstLeg_dilatedShell_apply hPos K a g p]
    push_cast
    field_simp [hPos.ne']
  rw [norm_costPlane, norm_costPlane, hRaw, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hPos.le _)]
  simp only [Prod.smul_fst, Prod.smul_snd]
  calc
    _ ≤ (L ^ 3 * ‖F (L • p)‖) *
        (Real.sqrt L * ((1 + ‖L • p.1‖) ^ m * removalWeight (L • p.1))) *
        (Real.sqrt L * ((1 + ‖L • p.2‖) ^ m * removalWeight (L • p.2))) := by
      have hNonneg (k : Space3) : 0 ≤ (1 + ‖k‖) ^ m * removalWeight k :=
        mul_nonneg (by positivity) (removalWeight_nonneg k)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (planeCostLeg_scale hL m p.1) (by positivity))
        (planeCostLeg_scale hL m p.2) (hNonneg p.2)
        (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (hNonneg (L • p.1))))
    _ = _ := by
      rw [show L ^ 4 = L ^ 3 * (Real.sqrt L) ^ 2 by rw [Real.sq_sqrt hPos.le, pow_succ]]
      ring

end QG.Scalar.Measurements.Laboratory
