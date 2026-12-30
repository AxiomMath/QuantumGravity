import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.CalibrationNative.NativePreparedInfrared

/-! Weighted free variations of the actual prepared native mesh. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH.FractionSymbol
open private nativeLow_project_support from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private normAmp_weighted_le weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-- The whole retained direction has the square-root low-frequency
gain in each fixed weighted energy norm. The bound includes tensor
components and is uniform over all physical translations and dyads. -/
theorem stage_retained_energy_xNorm_low {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    {v : Amp} (hv : Amplitude v) {ρ : ℝ} (hρ₁ : ρ ≤ 1)
    (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0) (x : Space3) (n : ℕ) :
    let q := S.project (DS.translate x v)
    let w := toEnergy units (weightedAmp q fun k => S.taper ‖k‖)
    X n w ∧ xNorm n w ≤
      ((Real.sqrt 17)^n * Real.sqrt (units.hbar * (4 * ρ))) * normAmp v := by
  intro q w
  have hx := amplitude_translated hv x
  have hq : Amplitude q := stage_project_amplitude S _
  have hqLow (k : Space3) (hk : 4 * ρ < ‖k‖) : q k = 0 :=
    nativeLow_project_support S hInstalled hx
      (fun p hp => by simp [DS.translate, hLow p hp]) hk
  let a (k : Space3) := bracket k ^ n *
    (Real.sqrt (units.hbar * min ‖k‖ (4 * ρ)) * S.taper ‖k‖)
  let C := (Real.sqrt 17)^n * Real.sqrt (units.hbar * (4 * ρ))
  let b := {k : Space3 | ‖k‖ ≤ 4 * ρ}.indicator a
  have hTaper : Continuous S.taper := by
    convert (continuous_const (y := (1 : ℝ))).sub ((S.taperStep.2.1 0).continuous) using 1
    funext f
    simp
  have hMeas : Measurable a := by
    dsimp only [a, bracket]
    exact (by fun_prop : Measurable fun k : Space3 => Real.sqrt (1 + ‖k‖^2) ^ n) |>.mul
      ((by fun_prop : Measurable fun k : Space3 => Real.sqrt (units.hbar * min ‖k‖ (4 * ρ))).mul
        (hTaper.measurable.comp measurable_norm))
  have hBorel : Measurable b := hMeas.indicator
    (measurableSet_le measurable_norm measurable_const)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hBound (k : Space3) : |b k| ≤ C := by
    by_cases hk : k ∈ {k : Space3 | ‖k‖ ≤ 4 * ρ}
    · have hkn : ‖k‖ ≤ 4 * ρ := hk
      have hBracket : bracket k ≤ Real.sqrt 17 := by
        have hFour : ‖k‖ ≤ 4 := hkn.trans (by linarith)
        apply Real.sqrt_le_sqrt
        nlinarith only [pow_le_pow_left₀ (norm_nonneg k) hFour 2]
      have hK := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_right ‖k‖ (4 * ρ)) units.quantum.le)
      have hT := taper_interval S ‖k‖
      rw [show b k = a k from indicator_of_mem hk a]
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
        (mul_nonneg (Real.sqrt_nonneg _) hT.1) : 0 ≤ a k)]
      exact mul_le_mul (pow_le_pow_left₀ (by unfold bracket; positivity) hBracket n)
        ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hT.2).trans hK)
        (mul_nonneg (Real.sqrt_nonneg _) hT.1) (pow_nonneg (Real.sqrt_nonneg _) _)
    · rw [show b k = 0 from indicator_of_notMem hk a, abs_zero]
      exact hC
  have hEq : xWeight n w = weightedAmp q b := by
    funext k
    by_cases hk : ‖k‖ ≤ 4 * ρ
    · have hk' : k ∈ {k : Space3 | ‖k‖ ≤ 4 * ρ} := hk
      simp [xWeight, w, toEnergy, weightedAmp, b, a, hk', min_eq_left hk, smul_smul]
    · have hk' : k ∉ {k : Space3 | ‖k‖ ≤ 4 * ρ} := hk
      simp [xWeight, w, toEnergy, weightedAmp, b, hk', hqLow k (lt_of_not_ge hk)]
  change Amplitude (xWeight n w) ∧ normAmp (xWeight n w) ≤ _
  rw [hEq]
  refine ⟨weighted_amp_of_bound hq hBorel hC hBound,
    (normAmp_weighted_le hq hBorel hC hBound).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((S.normControl _ hx).trans_eq (normAmp_translate_exact v x)) hC

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
