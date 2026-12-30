import QG.Boson.Removal.Spin
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

/-! The quadratic Einstein shear vanishes on a commuting incident direction. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weight_shiftAmp from QG.Boson.Removal.Spin
open private shift_dilate_eq_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option autoImplicit false

private theorem shift_weighted_eq_zero {f : Amp} (hf : Amplitude f) {w : Space3 → ℝ}
    (hw : Amplitude (weightedAmp f w)) (he : ∀ k, w (-k) = w k) (hz : shift f = 0) :
    shift (weightedAmp f w) = 0 := by
  change shift (weightAmp w f) = 0
  have hRep := shift_rep hf
  rw [hz] at hRep
  have hZero := hRep.symm.trans realFrame_rep_zero
  have hWeighted := shift_rep (show Amplitude (weightAmp w f) from hw)
  rw [← weight_shiftAmp w he f] at hWeighted
  apply Subtype.ext
  apply frameRep_ext
  refine hWeighted.trans (EventuallyEq.trans ?_ realFrame_rep_zero.symm)
  filter_upwards [hZero] with k hk
  rw [weightAmp, hk, Pi.zero_apply, smul_zero]

/-- Positive dilation and the real, even Fourier weights preserve the
vanishing shift seen by the strong Einstein shear. -/
theorem newton_commuting_shear_of_shift_zero (c : Constants) {f : Amp}
    (hf : Amplitude f) (hz : shift f = 0) (hy : X 2 (toEnergy c f)) {s : ℝ} (hs : 0 < s) :
    let p := coordinates 2 (dilatedEnergy s (toEnergy c f))
    trialEinsteinStrongShear c p p = 0 := by
  let y := toEnergy c f
  let u := dilatedEnergy s y
  let p := coordinates 2 u
  have hyA := (amplitude_norm_of_X hy).1
  have hEnergy : shift y = 0 :=
    shift_weighted_eq_zero hf hyA (fun k => by rw [norm_neg]) hz
  have hu : X 2 u := (dilatedEnergy_X_of_pos hs hy).1
  have hDilated : shift u = 0 := by
    change shift (dilatedEnergy s y) = 0
    rw [dilatedEnergy_eq_weighted hs]
    change shift (((Real.sqrt s : ℝ) : ℂ) • dilate s y) = 0
    rw [shift_smul _ (dilate_valid hs hyA), shift_dilate_eq_zero hs hyA hEnergy, smul_zero]
  have hWhite : trialStrongWhiteInput p = 0 :=
    (trialStrongWhiteInput_coordinates hu).trans
      (shift_weighted_eq_zero (amplitude_norm_of_X hu).1 hu
        (fun k => by simp only [bracket, norm_neg]) hDilated)
  change trialConfigurationCoordinates
    (trialEinsteinStrongRiesz c (trialStrongWhiteInput p) (trialStrongWhiteInput p)) = 0
  simp [hWhite]

/-- The strong shear vanishes on the dilated energy coordinates of an
ordinary commuting label. -/
theorem newton_commuting_shear (c : Constants) {z : Label} (hz : commutingShift z = 0)
    {s : ℝ} (hs : 0 < s) :
    let p := coordinates 2 (dilatedEnergy s (energyData c z))
    trialEinsteinStrongShear c p p = 0 :=
  newton_commuting_shear_of_shift_zero c (amplitude_valid c.quantum z)
    (shift_zero_of_commuting c.quantum hz) (Canonical.CarrierLabels.smoothLabels c z 2) hs

end QG.Scalar.Fields
