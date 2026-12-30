import QG.Scalar.Fields.Newton.Angular.NewtonBumpLimit

/-! The translated position bump with its first and second dilation factors. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev First := Space3 →L[ℝ] ℝ
private abbrev Second := Space3 →L[ℝ] First
private local instance : NormedAddCommGroup First := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ First := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup Second := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Second := ContinuousLinearMap.toNormedSpace

/-- One constant controls the fixed bump and the two derivatives after dilation. -/
theorem newton_scaled_bump : ∃ B > (0 : ℝ), ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ b : Space3,
    let f := trialEinsteinPositionBump trialPositionBump ℓ b
    Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ ∀ x,
      |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B * ℓ⁻¹ ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B * (ℓ⁻¹)^2 := by
  obtain ⟨B, hB, hBound⟩ := newton_bump_bound
  have hBase : trialEinsteinMultiplierBound trialPositionBump B := by
    have he : trialEinsteinPositionBump trialPositionBump 1 (0 : Space3) = trialPositionBump := by
      funext x
      simp [trialEinsteinPositionBump]
    rw [← he]
    exact hBound 1 le_rfl 0
  refine ⟨B, zero_lt_one.trans_le hB, ?_⟩
  intro ℓ hℓ b f
  have h := hBound ℓ hℓ b
  have hℓ₀ : 0 ≤ ℓ⁻¹ := inv_nonneg.mpr (zero_le_one.trans hℓ)
  refine ⟨h.1, h.2.1, fun x => ⟨(h.2.2 x).1, ?_, ?_⟩⟩
  · dsimp only [f]
    rw [trialEinsteinPositionBump_fderiv, norm_smul, Real.norm_of_nonneg hℓ₀]
    exact (mul_le_mul_of_nonneg_left (hBase.2.2 _).2.1 hℓ₀).trans_eq (mul_comm _ _)
  · dsimp only [f]
    rw [trialEinsteinPositionBump_fderiv₂ (trialPositionBump_contDiff 2), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hBase.2.2 _).2.2 (sq_nonneg _)).trans_eq (mul_comm _ _)

end QG.Scalar.Laboratory
