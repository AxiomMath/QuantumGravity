import QG.Scalar.Integration.Propagation.RegisteredComovingDrift
import QG.Scalar.Integration.Propagation.RegisteredComovingShear
import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights

/-! Weighted label control for the exact comoving kick drift. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Integration
open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- The kick drift has a quadratic weighted label bound uniform over positive lengths. -/
theorem kick_drift_weight {c : Constants} (A : Shear c) (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l) {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (j+2)) f) →
      let d := responseLargeKickCenterLabel A hl f - f
      Amplitude d ∧ Amplitude (weightAmp (labelWeight j) d) ∧
        normAmp (weightAmp (labelWeight j) d) ≤
          K * normAmp (weightAmp (labelWeight (j+2)) f)^2 := by
  obtain ⟨C, hC, hPrice⟩ := RegisteredQuiet.shear_label_price A j
  obtain ⟨K, hK, hDrift⟩ := RegisteredQuiet.selectedCutDrift_comoving_weighted A j hC hPrice
  refine ⟨K, hK, ?_⟩
  intro l hl f hf hfW d
  let drift := l⁻¹ • dilate l⁻¹ (configuration ((A.form (shift (dilate l (l • f)))).drift (-1 / c.hbar)))
  obtain ⟨hDriftWeight, hDriftNorm⟩ := hDrift hl hf hfW
  change Amplitude (weightAmp (labelWeight j) drift) at hDriftWeight
  change normAmp (weightAmp (labelWeight j) drift) ≤
    K * normAmp (weightAmp (labelWeight (j+2)) f)^2 at hDriftNorm
  have hDriftAmp : Amplitude drift :=
    line_valid (dilate_valid (inv_pos.mpr hl) (config_valid _)) l⁻¹
  have hCenter : f + drift =ᵐ[volume] responseLargeKickCenterLabel A hl f := by
    simpa only [selectedCutCenter_eq_add_drift A hl f] using
      selectedCutCenter_ae_responseLargeKickCenter A hl f
  have hEq : d =ᵐ[volume] drift := hCenter.mono fun k hk => by
    change responseLargeKickCenterLabel A hl f k - f k = drift k
    rw [← hk, Pi.add_apply, add_sub_cancel_left]
  have hWeightEq : weightAmp (labelWeight j) d =ᵐ[volume] weightAmp (labelWeight j) drift :=
    hEq.mono fun k hk => by simp only [weightAmp, hk]
  refine ⟨(amplitude_congr hEq).mpr hDriftAmp, (amplitude_congr hWeightEq).mpr hDriftWeight, ?_⟩
  rw [normAmp_congr hWeightEq]
  exact hDriftNorm

end QG.Scalar.Fields
