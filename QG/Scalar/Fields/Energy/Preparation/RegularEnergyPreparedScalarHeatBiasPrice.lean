import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickTraceHessian

/-! Finite-order derivative prices for the actual prepared scalar symbol. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.NativeAntiWickCoherent
open QG.Scalar.Geometry.NativeHeatCorrection

/-- The corrected compact symbol uses exactly two additional derivatives,
with the displayed cost of the ordinary-mode trace. -/
theorem regularFitLocalSymbol_iteratedFDeriv_le (P : DS.Modes) (scale : ℝ)
    {B : MeshSpace P → ℝ} {k : ℕ} (hB : ContDiff ℝ (k + 2 : ℕ) B) (z : MeshSpace P) :
    ‖iteratedFDeriv ℝ k (regularFitLocalSymbol P scale B) z‖ ≤
      ‖iteratedFDeriv ℝ k B z‖ + (scale⁻¹) ^ 2 *
        ((P.d : ℝ) / 2 * ‖iteratedFDeriv ℝ (k + 2) B z‖) := by
  have hB₂ : ContDiff ℝ 2 B := hB.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  have hBase : ContDiff ℝ k B := hB.of_le (by exact_mod_cast Nat.le_add_right k 2)
  have hCorrection := delta_contDiff P hB
  have hEq : regularFitLocalSymbol P scale B = corrected P B scale⁻¹ := by
    funext q
    unfold regularFitLocalSymbol corrected
    rw [regularModeLaplacian_eq_delta P hB₂, inv_pow]
  rw [hEq]
  change ‖iteratedFDeriv ℝ k (fun q => B q - (scale⁻¹) ^ 2 • delta P B q) z‖ ≤ _
  rw [fun_iteratedFDeriv_sub_apply hBase.contDiffAt
    (hCorrection.const_smul ((scale⁻¹) ^ 2)).contDiffAt]
  change ‖iteratedFDeriv ℝ k B z -
    iteratedFDeriv ℝ k ((scale⁻¹) ^ 2 • delta P B) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hCorrection.contDiffAt]
  have hScaled : ‖(scale⁻¹) ^ 2 • iteratedFDeriv ℝ k (delta P B) z‖ ≤
      (scale⁻¹) ^ 2 * ((P.d : ℝ) / 2 * ‖iteratedFDeriv ℝ (k + 2) B z‖) := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (scale⁻¹))]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_delta_le P hB z) (sq_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add_right hScaled _)

end QG.Scalar.Fields
