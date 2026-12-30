import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseAnnularApprox
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Controls.ScoreModes

/-! Exact Schwartz labels approximate annular probes in amplitude and energy. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open QG.Scalar.Laboratory (newton_energy_label)
open private score_screen from QG.Scalar.Laboratory.Controls.ScoreModes
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- Approximate an annular amplitude by labels in both prescribed norms. -/
theorem flight_annular_density (c : Constants) (j : ℕ) {f : Amp} (hf : Amplitude f)
    {a R : ℝ} (ha : 0 < a)
    (hSupp : ∀ᵐ k ∂volume, f k ≠ 0 → a ≤ ‖k‖ ∧ c.hbar * ‖k‖ ≤ R) :
    ∃ w : ℕ → Label, Tendsto (fun n => ampLp (amplitude c.hbar (w n))) atTop (𝓝 (ampLp f)) ∧
      Tendsto (fun n => xNorm j (energyData c (w n))) atTop (𝓝 (xNorm j (toEnergy c f))) := by
  let W := labelWeight (j + 1)
  let B := max 0 (R / c.hbar)
  let C := (1 + B) ^ (j + 1) * (1 + a ^ (-3 / 4 : ℝ))
  have hW := LabelBounds.measurable_labelWeight (j + 1)
  have hWNonneg (k : Space3) : 0 ≤ W k := labelWeight_nonneg _ _
  have hBound (k : Space3) (hk : a ≤ ‖k‖ ∧ c.hbar * ‖k‖ ≤ R) : W k ≤ C := by
    have hkB : ‖k‖ ≤ B :=
      ((le_div_iff₀ c.quantum).2 (by simpa only [mul_comm] using hk.2)).trans (le_max_right _ _)
    apply mul_le_mul
    · exact pow_le_pow_left₀ (by positivity) (add_le_add_right hkB 1) _
    · exact add_le_add_right
        (Real.rpow_le_rpow_of_nonpos ha hk.1 (by norm_num : (-3 / 4 : ℝ) ≤ 0)) 1
    · positivity
    · positivity
  have hfW : Amplitude (weightAmp W f) := by
    refine ⟨fun i => (((hf.1 i).const_smul (C : ℂ))).mono
      (hW.complex_ofReal.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable) ?_, ?_⟩
    · filter_upwards [hSupp] with k hk
      by_cases hz : f k = 0
      · simp [weightAmp, hz]
      · simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hWNonneg k), abs_of_nonneg (show 0 ≤ C by positivity)]
        exact mul_le_mul_of_nonneg_right (hBound k (hk hz)) (norm_nonneg _)
    · exact hf.2.mono fun k hk => screen_smul (W k : ℂ) hk
  obtain ⟨u, hu, hNear⟩ := response_annular_approx (j + 1) hf hfW
  choose w hw using fun n => annularAmplitude_exists_label c.quantum (hu n) (score_screen (hu n))
  have huW (n : ℕ) : Amplitude (weightAmp W (u n)) := by
    rw [← hw n]
    exact weighted_amplitude_valid (j + 1) c.quantum (w n)
  have hDiff (n : ℕ) : Amplitude (u n - f) := amplitude_sub (hu n).1 hf
  have hDiffW (n : ℕ) : Amplitude (weightAmp W (u n - f)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (huW n) hfW
  have hBare (n : ℕ) : normAmp (u n - f) ≤ normAmp (weightAmp W (u n - f)) := by
    have hControl := (weightAmp_budget (w := fun _ => 1) (hDiff n) measurable_const
      (hDiffW n) zero_le_one fun k => ?_).2
    · have hOne : weightAmp (fun _ => 1) (u n - f) = u n - f := by
        funext k
        simp only [weightAmp, Complex.ofReal_one, one_smul]
      simpa only [hOne, one_mul] using hControl
    · simp only [abs_one, one_mul, abs_of_nonneg (hWNonneg k)]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp : 1 ≤ 1 + ‖k‖))
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _))
  have huLimit := (ampLp_tendsto (fun n => (hu n).1) hf).mpr
    (squeeze_zero (fun _ => Real.sqrt_nonneg _) hBare hNear)
  have hfu := (newton_energy_label c j hf hfW).1
  have hnu (n : ℕ) := (newton_energy_label c j (hu n).1 (huW n)).1
  have hEnergy : Tendsto (fun n => ampLp (xWeight j (toEnergy c (u n)))) atTop
      (𝓝 (ampLp (xWeight j (toEnergy c f)))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => Real.sqrt c.hbar * normAmp (weightAmp W (u n - f)))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have hSub : xWeight j (toEnergy c (u n - f)) =
          xWeight j (toEnergy c (u n)) - xWeight j (toEnergy c f) := by
        funext k
        simp only [xWeight, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
      rw [← ampLp_sub (hnu n) hfu, ← hSub]
      obtain ⟨hValid, hNorm⟩ := newton_energy_label c j (hDiff n) (hDiffW n)
      rw [ampLp_norm hValid]
      exact hNorm
    · simpa only [mul_zero] using hNear.const_mul (Real.sqrt c.hbar)
  refine ⟨w, ?_, ?_⟩
  · simpa only [hw] using huLimit
  · simpa only [energyData, hw, xNorm, ampLp_norm (hnu _), ampLp_norm hfu] using hEnergy.norm

end QG.Scalar.Fields
