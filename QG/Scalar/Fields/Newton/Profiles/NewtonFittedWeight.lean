import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Integration.Propagation.RegisteredComovingDrift
import QG.Scalar.Integration.Propagation.RegisteredComovingShear
import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Weighted label control for the actual fitted Newton center. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Integration
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private response_weight_le_of_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
open private labelWeight_nonneg labelWeight_mono from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The original label and the exact comoving affine drift control each
fixed weight of the fitted center, uniformly over the length. -/
theorem newtonFittedCenter_weighted {c : Constants} (A : Shear c) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight m) f) →
      Amplitude (weightAmp (labelWeight (m+2)) f) →
      let F := responseLargeKickCenterLabel A hL f
      Amplitude (weightAmp (labelWeight m) F) ∧
        normAmp (weightAmp (labelWeight m) F) ≤
          normAmp (weightAmp (labelWeight m) f) + K * normAmp (weightAmp (labelWeight (m+2)) f)^2 := by
  obtain ⟨C, hC, hPrice⟩ := RegisteredQuiet.shear_label_price A m
  obtain ⟨K, hK, hDrift⟩ := RegisteredQuiet.selectedCutDrift_comoving_weighted A m hC hPrice
  refine ⟨K, hK, ?_⟩
  intro L hL f hf hw hw₂ F
  let drift := L⁻¹ • dilate L⁻¹ (configuration ((A.form (shift (dilate L (L • f)))).drift (-1/c.hbar)))
  obtain ⟨hd, hdN⟩ := hDrift hL hf hw₂
  change Amplitude (weightAmp (labelWeight m) drift) at hd
  change normAmp (weightAmp (labelWeight m) drift) ≤
    K * normAmp (weightAmp (labelWeight (m+2)) f)^2 at hdN
  have he : f + drift =ᵐ[volume] F := by
    simpa only [selectedCutCenter_eq_add_drift A hL f] using
      selectedCutCenter_ae_responseLargeKickCenter A hL f
  have hW : weightAmp (labelWeight m) (f+drift) =ᵐ[volume]
      weightAmp (labelWeight m) F := he.mono (fun k hk => by simp only [weightAmp, hk])
  have hAdd : Amplitude (weightAmp (labelWeight m) (f+drift)) := by
    rw [weighted_amp_add]
    exact amplitude_add hw hd
  refine ⟨(amplitude_congr hW).mp hAdd, ?_⟩
  rw [← normAmp_congr hW, weighted_amp_add]
  exact (normAmp_add_bound hw hd).trans (add_le_add le_rfl hdN)

/-- Every incident weighted amplitude yields the same family of valid
weights for the center and its ordinary displacement at strength L. -/
theorem newtonFittedCenter_amplitudes {c : Constants} (A : Shear c)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hw : ∀ m : ℕ, Amplitude (weightAmp (labelWeight m) f)) :
    let F := responseLargeKickCenterLabel A hL f
    Amplitude F ∧ Amplitude (L • F) ∧
      (∀ m : ℕ, Amplitude (weightAmp (labelWeight m) F)) ∧
      (∀ m : ℕ, Amplitude (weightAmp (labelWeight m) (L • F))) := by
  intro F
  have hF : Amplitude F := by
    unfold F responseLargeKickCenterLabel
    exact amplitude_add hf (amplitude_smul _ (config_valid _))
  have hWeight (m : ℕ) : Amplitude (weightAmp (labelWeight m) F) := by
    obtain ⟨_, _, h⟩ := newtonFittedCenter_weighted A m
    exact (h hL hf (hw m) (hw (m+2))).1
  refine ⟨hF, line_valid hF L, hWeight, fun m => ?_⟩
  rw [weightAmp_real_smul]
  exact line_valid (hWeight m) L

/-- A weight-twelve incident price of L^(1/64) supplies the terminal
weight-ten bound of L^(1/16) on the exact fitted center. -/
theorem newtonFittedCenter_terminal_weight {c : Constants} (A : Shear c) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) f, Amplitude f →
      (∀ m : ℕ, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 12) f) ≤ L^(1/64 : ℝ) →
      normAmp (weightAmp (labelWeight 10) (responseLargeKickCenterLabel A hL f)) ≤ L^(1/16 : ℝ) := by
  obtain ⟨K, hK, hCenter⟩ := newtonFittedCenter_weighted A 10
  have hAbsorb : ∀ᶠ L : ℝ in atTop, 1+K ≤ L^(1/32 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).eventually_ge_atTop _
  filter_upwards [hAbsorb, eventually_ge_atTop (1 : ℝ)] with L hAbsorb hL₁
  intro hL f hf hw hSize
  have hNorm := (response_weight_le_of_weight hf (LabelBounds.measurable_labelWeight 10) (hw 12)
    (fun k => by
      rw [abs_of_nonneg (labelWeight_nonneg 10 k), abs_of_nonneg (labelWeight_nonneg 12 k)]
      exact labelWeight_mono (by decide) k)).2
  calc
    _ ≤ normAmp (weightAmp (labelWeight 10) f) +
        K * normAmp (weightAmp (labelWeight 12) f)^2 := (hCenter hL hf (hw 10) (hw 12)).2
    _ ≤ L^(1/64 : ℝ) + K * (L^(1/64 : ℝ))^2 :=
      add_le_add (hNorm.trans hSize) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hSize 2) hK)
    _ = L^(1/64 : ℝ) + K * L^(1/32 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      norm_num
    _ ≤ (1+K) * L^(1/32 : ℝ) := by
      rw [add_mul, one_mul]
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)) le_rfl
    _ ≤ L^(1/32 : ℝ) * L^(1/32 : ℝ) :=
      mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Fields
