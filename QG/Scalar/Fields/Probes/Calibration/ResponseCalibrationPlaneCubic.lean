import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal

/-! The stage cutoff on the Einstein cubic plane density. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Fields
open ScalarModel Scattering
open private shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialEinsteinCubicBound trialEinsteinCubicBound_pos trialEinsteinCubicCoefficient_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

/-- Apply the scale cutoff and the three low-radius cutoffs on the conserving plane of the
original symmetric cubic. -/
def responseCalibrationPlaneCubic (c : Constants) (j : ℕ)
    (ρ μ : ℝ → ℝ) (k : Shell 3) (a : Spins 3) : ℂ :=
  ((ρ (Real.sqrt (∑ ν, ‖k ν‖ ^ 2)) * ∏ ν, μ ((j : ℝ)^100 * ‖k ν‖) : ℝ) : ℂ) *
    trialEinsteinPlaneCubic c k a

private theorem calibration_plane_cut_contraction (j : ℕ) {ρ μ : ℝ → ℝ}
    (hρ : ∀ y, |ρ y| ≤ 1) (hμ : ∀ y, |μ y| ≤ 1) (k : Shell 3) :
    ‖((ρ (Real.sqrt (∑ ν, ‖k ν‖ ^ 2)) * ∏ ν, μ ((j : ℝ)^100 * ‖k ν‖) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, norm_mul, norm_prod, Real.norm_eq_abs, ← one_mul (1 : ℝ)]
  apply mul_le_mul (hρ _) _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hμ _)).trans_eq (by simp)

/-- On an assignment with two macroscopic legs and one leg at dyadic scale (u), the cut
cubic has the uniform pointwise (C/u) bound. The cutoff stage and the window width do not
enter the leading constant. -/
theorem responseCalibration_plane_cubic_small_leg
    (c : Constants) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (ρ μ : ℝ → ℝ)
      (_ : ∀ y, |ρ y| ≤ 1) (_ : ∀ y, |μ y| ≤ 1)
      {u : ℝ}, 0 < u → u ≤ H → ∀ (k : Shell 3) (a : Spins 3),
      ‖k 0‖ ∈ Icc L H → ‖k 1‖ ∈ Icc L H → ‖k 2‖ ∈ Icc u (2*u) →
      ‖responseCalibrationPlaneCubic c j ρ μ k a‖ ≤ B / u := by
  let C := trialEinsteinCubicBound c
  have hC : 0 ≤ C := (trialEinsteinCubicBound_pos c).le
  refine ⟨C * (4*H) / L^2, by positivity, ?_⟩
  intro j ρ μ hρ hμ u hu huH k a h₀ h₁ h₂
  by_cases hk : k ∈ shearShell
  · have hNonzero : ∀ i, k i ≠ 0 := hk.2
    unfold responseCalibrationPlaneCubic
    rw [norm_mul, trialEinsteinPlaneCubic, indicator_of_mem hk]
    refine (mul_le_mul_of_nonneg_right (calibration_plane_cut_contraction j hρ hμ k)
      (norm_nonneg _)).trans ?_
    rw [one_mul]
    refine (trialEinsteinCubicCoefficient_bound c k hNonzero a).trans ?_
    have hsum : ∑ i, ‖k i‖ ≤ 4*H := by
      rw [Fin.sum_univ_three]
      linarith [h₀.2, h₁.2, h₂.2]
    have hprod : L^2 * u ≤ ∏ i, ‖k i‖ := by
      rw [Fin.prod_univ_three, pow_two]
      exact mul_le_mul (mul_le_mul h₀.1 h₁.1 hL.le (norm_nonneg _)) h₂.1 hu.le (by positivity)
    calc
      _ ≤ C * (4*H) / (L^2 * u) :=
        (div_le_div_of_nonneg_left (mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          (by positivity) hprod).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC) (by positivity))
      _ = _ := by rw [div_div]
  · simp only [responseCalibrationPlaneCubic, trialEinsteinPlaneCubic, indicator_of_notMem hk,
      mul_zero, norm_zero]
    positivity

end QG.Scalar.Fields
