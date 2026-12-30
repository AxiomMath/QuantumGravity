import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterMultiplier

/-! Exact derivatives and uniform constants for the translated and
dilated spatial bump of the trial. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private local instance : NormedAddCommGroup (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

def trialEinsteinPositionBump (η : Space3 → ℝ) (A : ℝ) (b x : Space3) : ℝ :=
  η (A⁻¹ • (x-b))

theorem trialEinsteinPositionBump_fderiv (η : Space3 → ℝ) (A : ℝ) (b x : Space3) :
    fderiv ℝ (trialEinsteinPositionBump η A b) x =
      A⁻¹ • fderiv ℝ η (A⁻¹ • (x-b)) := by
  change fderiv ℝ (fun y => (fun z : Space3 => η (A⁻¹ • z)) (y-b)) x = _
  rw [fderiv_comp_sub (f := fun z : Space3 => η (A⁻¹ • z)) b,
    fderiv_comp_smul (f := η) A⁻¹]

theorem trialEinsteinPositionBump_fderiv₂ {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η)
    (A : ℝ) (b x : Space3) :
    fderiv ℝ (fderiv ℝ (trialEinsteinPositionBump η A b)) x =
      A⁻¹ ^ 2 • fderiv ℝ (fderiv ℝ η) (A⁻¹ • (x-b)) := by
  have hD : Differentiable ℝ (fderiv ℝ η) :=
    (hη.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hArg : DifferentiableAt ℝ (fun y : Space3 => A⁻¹ • (y-b)) x := by fun_prop
  have hComp := (hD (A⁻¹ • (x-b))).comp x hArg
  rw [funext (trialEinsteinPositionBump_fderiv η A b)]
  change fderiv ℝ (A⁻¹ • (fderiv ℝ η ∘ fun y : Space3 => A⁻¹ • (y-b))) x = _
  rw [fderiv_const_smul hComp (A⁻¹ : ℝ)]
  change A⁻¹ • fderiv ℝ (fun y => (fun z : Space3 => fderiv ℝ η (A⁻¹ • z)) (y-b)) x = _
  rw [fderiv_comp_sub (f := fun z : Space3 => fderiv ℝ η (A⁻¹ • z)) b,
    fderiv_comp_smul (f := fderiv ℝ η) A⁻¹, smul_smul, pow_two]

/-- With radius (A), the spatial derivatives pay (A^{-1}) and
(A^{-2}). No momentum cutoff or center enters these bounds. -/
theorem trialEinsteinPositionBump_multiplier {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η)
    {A U₀ U₁ U₂ : ℝ} (hA : 0 < A)
    (h₀ : ∀ x, |η x| ≤ U₀) (h₁ : ∀ x, ‖fderiv ℝ η x‖ ≤ U₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ η) x‖ ≤ U₂) (b : Space3) :
    trialEinsteinMultiplierBound (trialEinsteinPositionBump η A b)
      (max U₀ (max (A⁻¹ * U₁) (A⁻¹ ^ 2 * U₂))) := by
  have hArg : Differentiable ℝ (fun x : Space3 => A⁻¹ • (x-b)) := by fun_prop
  have hD : Differentiable ℝ (fderiv ℝ η) :=
    (hη.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  refine ⟨(hη.differentiable (by norm_num)).comp hArg, ?_, ?_⟩
  · rw [funext (trialEinsteinPositionBump_fderiv η A b)]
    exact (hD.comp hArg).const_smul (A⁻¹ : ℝ)
  intro x
  have hn : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
  refine ⟨(h₀ _).trans (le_max_left _ _), ?_, ?_⟩
  · rw [trialEinsteinPositionBump_fderiv, norm_smul, Real.norm_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (h₁ _) hn).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · rw [trialEinsteinPositionBump_fderiv₂ hη, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (h₂ _) (sq_nonneg _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem trialEinsteinPositionBump_multiplier_uniform {η : Space3 → ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hη₀ : ∀ x, |η x| ≤ 1) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ A ≥ 1, ∀ b,
      trialEinsteinMultiplierBound (trialEinsteinPositionBump η A b) U := by
  have hD : ContDiff ℝ 1 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  obtain ⟨U₁, hU₁⟩ := hD.continuous.bounded_above_of_compact_support (hηc.fderiv (𝕜 := ℝ))
  have hDD : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ η)) := hD.fderiv_right (by norm_num)
  obtain ⟨U₂, hU₂⟩ := hDD.continuous.bounded_above_of_compact_support
    ((hηc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hU₁₀ := (norm_nonneg _).trans (hU₁ 0)
  have hU₂₀ := (norm_nonneg _).trans (hU₂ 0)
  let U := max 1 (max U₁ U₂)
  refine ⟨U, le_max_left _ _, ?_⟩
  intro A hA b
  have hAp : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨hf, hd, hB⟩ := trialEinsteinPositionBump_multiplier hη hAp hη₀ hU₁ hU₂ b
  have hi : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have hi₂ : A⁻¹ ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hAp.le) hi 2).trans_eq (one_pow 2)
  have hU : max 1 (max (A⁻¹ * U₁) (A⁻¹ ^ 2 * U₂)) ≤ U := by
    exact max_le_max le_rfl (max_le_max
      ((mul_le_mul_of_nonneg_right hi hU₁₀).trans_eq (one_mul _))
      ((mul_le_mul_of_nonneg_right hi₂ hU₂₀).trans_eq (one_mul _)))
  exact ⟨hf, hd, fun x => ⟨(hB x).1.trans hU, (hB x).2.1.trans hU, (hB x).2.2.trans hU⟩⟩

end QG.Scalar.Scattering
