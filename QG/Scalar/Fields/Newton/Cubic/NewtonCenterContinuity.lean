import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian

/-! Continuity of the installed center mass by finite coefficient integration. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Geometry.Dirichlet
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private densityTerm biasTerm energyPair phaseTaylorCoeff
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficients
open private coefficient_integrability densityTerm_norm biasTerm_norm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterCoefficientBounds
open private diagonal from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialCenterMultilinear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private local instance : NormedAddCommGroup (↥freeSpace →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (↥freeSpace →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Each integrated coefficient of the installed center mass is a
continuous multilinear form on the strong free space. -/
theorem newton_center_continuity (c : Constants)
    {η : Space3 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hη₀ : ∀ b, |η b| ≤ 1) {θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R) (hA : 1 ≤ A) (hθ : Measurable θ)
    (hθ₁ : ∀ k, θ k ∈ Icc 0 1) (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) (N : ℕ) (β : ℝ) :
    Continuous (trialEinsteinCenterMass L c N β) := by
  obtain ⟨M, hM, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds hη hηc hη₀
  obtain ⟨_, hLoc⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  have hWave (u v : ↥freeSpace) := trialEinsteinTaperedPosition_pair L hθ (taper_abs hθ₁) hθR u v
  let D := ‖weakHilbert‖ ^ 2
  have hWaveB (u v : ↥freeSpace) : (∫ b, ‖L.wave b u‖ * ‖L.wave b v‖) ≤ D * ‖u‖ * ‖v‖ := by
    refine (hWave u v).2.trans ?_
    exact (mul_le_mul (weakHilbert.le_opNorm u) (weakHilbert.le_opNorm v)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [D]; ring)
  have hU := trialEinsteinInstalledWave_continuous L hθ hθ₁ hθR
  have hK := trialEinsteinInstalledLocalizer_continuous L hη hηc hη₀ hA hθ hθ₁ hθR hθ' hθ'₁
  let cap (n : ℕ) := ‖energyPair‖ * M ^ 2 * (‖phaseTaylorCoeff c n‖ * M ^ n)
  let capβ := |β| * (‖energyPair‖ * M ^ 2) ^ 2
  have hTerm (n : ℕ) (u : Fin (n + 4) → ↥freeSpace) :
      Integrable (fun b => trialEinsteinCenterTerm L c n b u) ∧
        |∫ b, trialEinsteinCenterTerm L c n b u| ≤ (cap n * D) * ∏ i, ‖u i‖ :=
    coefficient_integrability L (fun b => densityTerm c (L.localize b) n)
      (C := cap n) (fun b => densityTerm_norm c (hLoc b).1 n) (fun u v => (hWave u v).1)
      hWaveB u (trialEinsteinCenterTerm_continuous L c hU hK n u).aestronglyMeasurable
  have hBias (u : Fin 6 → ↥freeSpace) :
      Integrable (fun b => trialEinsteinCenterBias L β b u) ∧
        |∫ b, trialEinsteinCenterBias L β b u| ≤ (capβ * D) * ∏ i, ‖u i‖ :=
    coefficient_integrability L (fun b => biasTerm (L.localize b) β)
      (C := capβ) (fun b => biasTerm_norm (hLoc b).1 β) (fun u v => (hWave u v).1)
      hWaveB u (trialEinsteinCenterBias_continuous L hU hK β u).aestronglyMeasurable
  let T (n : ℕ) := trialCenterIntegrateMultilinear (trialEinsteinCenterTerm L c n)
    (fun u => (hTerm n u).1) (cap n * D) (fun u => (hTerm n u).2)
  let B := trialCenterIntegrateMultilinear (trialEinsteinCenterBias L β)
    (fun u => (hBias u).1) (capβ * D) (fun u => (hBias u).2)
  have hDiagonal {m : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin m => ↥freeSpace) ℝ) :
      Continuous (diagonal P) :=
    P.cont.comp (continuous_pi fun _ => continuous_id)
  refine ((continuous_finsetSum (Finset.range (N + 3)) fun n _ => hDiagonal (T n)).add
    (hDiagonal B)).congr ?_
  intro x
  symm
  unfold trialEinsteinCenterMass
  simp_rw [trialEinsteinCenterIntegrand_coefficients]
  change (∫ b, (∑ n ∈ Finset.range (N + 3), trialEinsteinCenterTerm L c n b (fun _ => x)) +
    trialEinsteinCenterBias L β b (fun _ => x)) =
    (∑ n ∈ Finset.range (N + 3), T n (fun _ => x)) + B (fun _ => x)
  rw [integral_add (integrable_finsetSum _ fun n _ => (hTerm n (fun _ => x)).1)
    (hBias (fun _ => x)).1, integral_finsetSum _ fun n _ => (hTerm n (fun _ => x)).1]
  simp only [T, B, trialCenterIntegrateMultilinear_apply]

end QG.Scalar.Fields
