import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCoefficientPrimitive
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionVelocity
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSupport
import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights

/-! The comoving primitive combines the fitted kick drift and the middle velocity. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open QG.Scalar.Integration (selectedCutCenter_ae_responseLargeKickCenter)
open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private dilate_add_amp dilate_smul_amp dilate_congr_amp
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- Inverse dilation of the velocity of a finite contact block gives the
sum of the corresponding comoving shell velocities. -/
theorem broad_middle_block {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (I : Finset ℕ) {l : ℝ} (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f) :
    dilate l⁻¹ (idealColourVelocity completedSectors c
      (pulseContactBlock completedSectors (newtonCubicContact C w) I)
      (dilate_valid (zero_lt_one.trans_le hl) (line_valid hf l))) =ᵐ[volume]
      Einstein.middleSpeed C w I hl hf := by
  have hl₀ := zero_lt_one.trans_le hl
  let hX := dilate_valid hl₀ (line_valid hf l)
  have hSum := pulseVelocity_sum completedSectors c (newtonCubicContact C w) I hX
  refine (dilate_congr_amp (inv_pos.mpr hl₀) hSum).trans (EventuallyEq.of_eq ?_)
  change dilate l⁻¹ (∑ i ∈ I, idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX) =
    ∑ i ∈ I, dilate l⁻¹ (idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX)
  funext k a
  simp only [dilate, Finset.sum_apply, Finset.mul_sum]

/-- At each finite prefix, the normalized primitive is the fitted kick
drift plus the normalized middle velocity on the same label. -/
theorem broad_primitive {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (A : Shear c) {l : ℝ} (hl : 1 ≤ l) (M : ℕ) {f : Amp}
    (hf : Amplitude f) :
    l⁻¹ • dilate l⁻¹ (idealPulsePrimitive w completedSectors (newtonCubicContact C w) A l M f) =ᵐ[volume]
      (responseLargeKickCenterLabel A (zero_lt_one.trans_le hl) f - f) +
        l⁻¹ • Einstein.middleSpeed C w (Finset.range M) hl hf := by
  have hl₀ := zero_lt_one.trans_le hl
  have hLab : pulseLab l f = dilate l (l • f) := (dilate_smul_amp l (l : ℂ) f).symm
  have hLabDrift : idealImpulseDrift A (pulseLab l f) 0 =
      configuration ((A.form (shift (dilate l (l • f)))).drift (-1 / c.hbar)) := by
    rw [idealImpulseDrift, hLab, shift_zero]
    simp only [WickForm.drift, WickForm.translated, map_zero, smul_zero, add_zero]
  have hKick : l⁻¹ • dilate l⁻¹ (idealImpulseDrift A (pulseLab l f) 0) =ᵐ[volume]
      responseLargeKickCenterLabel A hl₀ f - f := by
    rw [hLabDrift]
    simpa only [selectedCutCenter_eq_add_drift A hl₀ f, add_sub_cancel_left] using
      (selectedCutCenter_ae_responseLargeKickCenter A hl₀ f).sub (EventuallyEq.rfl : f =ᵐ[volume] f)
  have hMiddle (X : Amp) (hX : Amplitude X) (he : X = dilate l (l • f)) :
      dilate l⁻¹ (idealColourVelocity completedSectors c
        (pulseContactBlock completedSectors (newtonCubicContact C w) (Finset.range M)) hX) =ᵐ[volume]
        Einstein.middleSpeed C w (Finset.range M) hl hf := by
    subst X
    exact broad_middle_block C w (Finset.range M) hl hf
  rw [idealPulsePrimitive, dite_eq_left (pulseLab_valid hl₀ hf), dilate_add_amp, smul_add]
  exact hKick.add ((hMiddle _ (pulseLab_valid hl₀ hf) hLab).const_smul (l⁻¹ : ℝ))

end QG.Scalar.Dynamics.Radiation
