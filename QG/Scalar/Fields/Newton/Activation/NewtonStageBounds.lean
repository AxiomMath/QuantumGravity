import QG.Scalar.Fields.Newton.Activation.NewtonTaperPrice
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

/-! Uniform bounds for the parameters of the ordered trial. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open Canonical.CellRegion Scattering
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false

/-- The bias correction, damping and guard are bounded independently of the stage. -/
theorem newton_stage_bounds (a : ℝ) :
    ∃ B ≥ (1 : ℝ), ∀ {j : ℕ}, 3 ≤ j → |trialOrderedBiasCorrection j| ≤ B ∧
      |trialOrderedDamping j| ≤ B ∧ |trialOrderedGuard a j| ≤ B := by
  let B := max 3 (Real.sqrt a)
  have hB : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 3).trans (le_max_left _ _)
  refine ⟨B, hB, fun {j} hj => ?_⟩
  have hjNonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjThree : 3 ≤ (j : ℝ) := by exact_mod_cast hj
  have hExpFour : 4 ≤ Real.exp (j : ℝ) := by linarith only [Real.add_one_le_exp (j : ℝ), hjThree]
  have hExpInv : Real.exp (-(j : ℝ)) ≤ 4⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) hExpFour
  have hDenom : 0 < 1 - 3 * Real.exp (-(j : ℝ)) := by linarith only [hExpInv]
  have hBias : |trialOrderedBiasCorrection j| ≤ 3 := by
    unfold trialOrderedBiasCorrection
    rw [abs_of_nonneg (div_nonneg (by positivity) hDenom.le), div_le_iff₀ hDenom]
    linarith only [hExpInv]
  have hBand : 1 ≤ bandScale j := Real.one_le_exp (Real.rpow_nonneg hjNonneg _)
  have hDamp : |trialOrderedDamping j| ≤ 1 := by
    unfold trialOrderedDamping
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hBand)
  have hGuard : |trialOrderedGuard a j| ≤ Real.sqrt a := by
    unfold trialOrderedGuard
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  exact ⟨hBias.trans (le_max_left _ _), hDamp.trans hB, hGuard.trans (le_max_right _ _)⟩

/-- The height of the ordered taper is bounded by the reciprocal-width price. -/
private theorem ordered_height_le_width (j : ℕ) {b : ℝ} (hb : 0 < b)
    (hb' : b ≤ (j : ℝ) ^ 18) : trialOrderedHeight b ≤ 1 + (trialProfiles.epsilon j)⁻¹ := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hBase : 1 ≤ 1 + (j : ℝ) := by linarith only [hj]
  have hBasePow : 1 ≤ (1 + (j : ℝ)) ^ 18 := one_le_pow₀ hBase
  have hjPow : (j : ℝ) ^ 18 ≤ (1 + (j : ℝ)) ^ 18 :=
    pow_le_pow_left₀ hj (by linarith) _
  have hLog : Real.log (2 + b) ≤ 2 + 18 * (j : ℝ) := calc
    _ ≤ Real.log (3 * (1 + (j : ℝ)) ^ 18) :=
      Real.log_le_log (by positivity) (by linarith only [hb', hBasePow, hjPow])
    _ = Real.log 3 + 18 * Real.log (1 + (j : ℝ)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    _ ≤ _ := by
      have hThree := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      have hJ := Real.log_le_sub_one_of_pos (show 0 < 1 + (j : ℝ) by positivity)
      linarith only [hThree, hJ]
  change max 4 (Real.log (2 + b)) ≤ 1 + ((8 * (1 + (j : ℝ)) ^ 2)⁻¹)⁻¹
  rw [inv_inv]
  refine max_le (by nlinarith only [hj, sq_nonneg (j : ℝ)]) (hLog.trans ?_)
  nlinarith only [sq_nonneg ((j : ℝ) - 1 / 8)]

/-- Under the exponential stage constraint the ordered height grows below
any positive power of the observation scale. -/
theorem newton_height_subpower {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, Real.exp ((j : ℝ) ^ 4) ≤ R * L →
      ∀ b : ℝ, 0 < b → b ≤ (j : ℝ) ^ 18 →
      1 ≤ trialOrderedHeight b ∧ trialOrderedHeight b ≤ L ^ δ := by
  filter_upwards [newton_taper_subpower hR hδ] with L hTaper
  intro j hj b hb hb'
  exact ⟨(by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _),
    (ordered_height_le_width j hb hb').trans (hTaper j hj).2⟩

end QG.Scalar.Fields
