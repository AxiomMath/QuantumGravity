import QG.Scalar.Fields.Newton.Activation.NewtonEnergyCopy
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledGramStage

/-! The controlled stage margin bounds the corrected operator slack and its scalar value. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical.CellRegion
open private trialOrderedHeight trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedLengthBound_nonneg from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft
open private trialOrderedBias_range from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMass

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {F : Profiles} {a b₀ C₀ b ℓ : ℝ} {j : ℕ}
    {ha : 0 < a} {hj : 3 ≤ j} {hb : 0 < b} {hbj : b ≤ (j:ℝ)^18}
    {hℓ : 0 < ℓ} {ps : List TrialRealTaylorTerm}

/-- The physical slack and its reading fit the same interval at either controlled edge. -/
theorem newton_slack_spectral
    (W : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) hj hb hbj hℓ ps)
    (hW : W.controls) (hC : 0 < C₀) (hb₀ : 0 < b₀) {q r : ℝ}
    (hq₂ : q = 1 ∨ q = 2) (hq : 1 ≤ q) (hPaid : W.onset ≤ r)
    {z : ℝ × ℝ × ℝ} {w : ℝ} (hz : ‖z‖ ≤ 16*a) (hw : |w| ≤ (b₀*a^3)/2) :
    let h := trialOrderedHeight b
    let M := trialOrderedPhysicalMass x F j hj ha hq (W.onset_le.trans hPaid)
      W.saturation ℓ hℓ (trialOrderedGuard a j) ps
    let T := trialOrderedPhysicalSlack x F j q r h a ((c.mass⁻¹ ^ 3) • M)
    let m := (1 - 3 * Real.exp (-(j:ℝ))) * W.saturation.eval w
    IsSelfAdjoint T ∧ ‖T‖ ≤ C₀ ∧ |c.mass⁻¹ ^ 3 * m + trialOrderedLengthSymbol a h z| ≤ C₀ := by
  intro h M T m
  obtain ⟨_, hMargin, _, C, hCmin, hSat, hWick⟩ := hW
  have hd : 0 ≤ b₀*a^3 := mul_nonneg hb₀.le (pow_nonneg ha.le _)
  have hD : 0 ≤ 2*(b₀*a^3) := mul_nonneg (by norm_num) hd
  obtain ⟨hM, hMN, _⟩ := trialOrderedPhysicalMass_spec x F j hj ha hq
    (W.onset_le.trans hPaid) W.saturation W.saturation_zero ℓ hℓ (trialOrderedGuard a j)
    ps (trialPhysicalLogCutoff c) hD (hWick q hq₂ hq r hPaid) hSat
  have hh : 1 ≤ h := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨hLength, hzLength⟩ := newton_length_bound ha hh hz
  have hScale : 0 ≤ c.mass⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  have hm : |m| ≤ 2*(b₀*a^3) := by
    have hwC : w ∈ Icc (-C) C := abs_le.mp ((hw.trans (half_le_self hd)).trans hCmin)
    have hBias := trialOrderedBias_range j hj
    dsimp only [m]
    rw [abs_mul, abs_of_nonneg hBias.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hBias.2).trans (hSat w hwC)
  have hScaled : IsSelfAdjoint ((c.mass⁻¹ ^ 3) • M) :=
    IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (star_trivial _)) hM
  refine ⟨hScaled.add (trialOrderedRead_selfAdjoint x F j q r h
    (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha)), ?_, ?_⟩
  · refine (trialOrderedPhysicalSlack_norm x F j q r h a ha _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hScale]
    exact (add_le_add (mul_le_mul_of_nonneg_left hMN hScale) hLength).trans (hMargin hC)
  · refine (abs_add_le _ _).trans ((add_le_add ?_ hzLength).trans (hMargin hC))
    rw [abs_mul, abs_of_nonneg hScale]
    exact mul_le_mul_of_nonneg_left hm hScale

end QG.Scalar.Fields
