import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
import QG.Scalar.Scattering.SoftLimits.Packets.Profiles

/-! Smoothness and the reciprocal plateau of the two occupation normalizer. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open Scattering (step step_one step_smooth step_zero)
open Scattering.ParticleCalibration (beta normalizer)
open private normalizer_bound from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

set_option autoImplicit false

/-- The particle calibration normalizer on the band and global occupations. -/
def orbitCalibrationSymbol (j : ℕ) (p : Fin 2 → ℝ) : ℝ := normalizer j (p 0) (p 1)

theorem orbit_calibration_smooth (j : ℕ) : ContDiff ℝ ∞ (orbitCalibrationSymbol j) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hCoord (i : Fin 2) : ContDiffAt ℝ ∞ (fun q : Fin 2 → ℝ => q i) p :=
    contDiffAt_apply ℝ ℝ i p
  have hZero (a : ℕ) (i : Fin 2) (hi : p i = 0) :
      ∀ᶠ q in 𝓝 p, step ((j:ℝ)^a * q i) = 0 := by
    have hCont : ContinuousAt (fun q : Fin 2 → ℝ => (j:ℝ)^a * q i) p :=
      continuousAt_const.mul (hCoord i).continuousAt
    have hlt : (j:ℝ)^a * p i < 1 := by simp [hi]
    filter_upwards [hCont.eventually (eventually_lt_nhds hlt)] with q hq
    exact step_zero _ hq.le
  by_cases h₀ : p 0 = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hZero 128 0 h₀] with q hq
    simp [orbitCalibrationSymbol, normalizer, beta, hq]
  by_cases h₁ : p 1 = 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hZero 32 1 h₁] with q hq
    simp [orbitCalibrationSymbol, normalizer, beta, hq]
  have hStep : ContDiff ℝ ∞ step := contDiff_infty.mpr step_smooth
  have hBeta (a : ℕ) (i : Fin 2) (hi : p i ≠ 0) :
      ContDiffAt ℝ ∞ (fun q : Fin 2 → ℝ => beta j a (q i)) p := by
    unfold beta
    exact (hStep.contDiffAt.comp p (contDiffAt_const.mul (hCoord i))).mul
      (hStep.contDiffAt.comp p (contDiffAt_const.div (hCoord i) hi))
  exact (((hCoord 0).inv h₀).mul (hBeta 128 0 h₀)).mul (hBeta 32 1 h₁)

theorem orbit_calibration_bound (j : ℕ) (p : Fin 2 → ℝ) :
    |orbitCalibrationSymbol j p| ≤ (j:ℝ)^128 :=
  normalizer_bound j (p 0) (p 1)

theorem orbit_calibration_plateau (j : ℕ) (p : Fin 2 → ℝ)
    (h₀ : 2 < (j:ℝ)^128 * p 0) (h₀' : 2 < (j:ℝ)^128 / p 0)
    (h₁ : 2 < (j:ℝ)^32 * p 1) (h₁' : 2 < (j:ℝ)^32 / p 1) :
    orbitCalibrationSymbol j =ᶠ[𝓝 p] (fun q => (q 0)⁻¹) := by
  have hBeta (a : ℕ) (i : Fin 2) (hMul : 2 < (j:ℝ)^a * p i) (hDiv : 2 < (j:ℝ)^a / p i) :
      ∀ᶠ q in 𝓝 p, beta j a (q i) = 1 := by
    have hi : p i ≠ 0 := by
      intro h
      norm_num [h] at hDiv
    have hCoord := continuousAt_apply i p
    have hMulCont : ContinuousAt (fun q : Fin 2 → ℝ => (j:ℝ)^a * q i) p :=
      continuousAt_const.mul hCoord
    have hDivCont : ContinuousAt (fun q : Fin 2 → ℝ => (j:ℝ)^a / q i) p :=
      continuousAt_const.div hCoord hi
    filter_upwards [hMulCont.eventually (eventually_gt_nhds hMul),
      hDivCont.eventually (eventually_gt_nhds hDiv)] with q hqMul hqDiv
    rw [beta, step_one _ hqMul.le, step_one _ hqDiv.le, one_mul]
  filter_upwards [hBeta 128 0 h₀ h₀', hBeta 32 1 h₁ h₁'] with q hq₀ hq₁
  simp [orbitCalibrationSymbol, normalizer, hq₀, hq₁]

end QG.Scalar.Dynamics.Einstein
