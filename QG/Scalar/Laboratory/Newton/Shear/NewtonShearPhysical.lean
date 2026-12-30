import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight
import QG.Scalar.Measurements.Area.Modular.AreaInverse
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearLift
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearStable

/-! Identification of the dilated physical shear on the second
energy domain, including both signs of the input. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (x_add)
open private trialEnergyConfiguration_weight from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The weighted energy of the actual displaced label is the
two-input cutoff Riesz shear. The equality is on representatives,
so that it can be used inside every weighted norm. -/
theorem newton_shear_physical {c : Constants} (A : Shear c) {L : ℝ}
    (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    let x := toEnergy c f
    let y := toEnergy c (responseLargeKickCenterLabel A hL f)
    X 2 x ∧ X 2 y ∧ y =ᵐ[volume] newtonMaskedCentre c A.cut L x := by
  intro x y
  have hx : X 2 x := (newton_energy_label c 2 hf (hw 3)).1
  obtain ⟨hF,_,hFw,_⟩ := newtonFittedCenter_amplitudes A hL hf hw
  have hy : X 2 y := (newton_energy_label c 2 hF (hFw 3)).1
  let v := shift (xWeight 2 x)
  let u := newtonShearRiesz c A.cut L v v
  let z := newtonMaskedCentre c A.cut L x
  have hz : z = x + trialEnergyConfiguration u := by
    unfold z newtonMaskedCentre
    rw [trialStrongWhiteInput_coordinates hx]
  have hzW : xWeight 2 z = xWeight 2 x + configuration u := by
    rw [hz, ← trialEnergyConfiguration_weight u]
    funext k
    simp only [xWeight, weightedAmp, Pi.add_apply, smul_add]
  have hzX : X 2 z := hz.symm ▸ x_add hx (trialEnergyConfiguration_X u)
  have hSame : xWeight 2 y =ᵐ[volume] xWeight 2 z := by
    apply amplitude_eq_of_annular_im hy hzX
    intro g hg
    have hp := newton_shear_pair A hL hf hg
    have hLift := newton_shear_lift A hL hf hx hg
    have h : 2 * (pairAmp (xWeight 2 y) g).im - 2 * (pairAmp (xWeight 2 x) g).im =
        2 * (pairAmp (configuration u) g).im :=
      hp.trans (hLift.trans (Boson.shift_inner u hg.1))
    rw [← pair_conj, ← pair_conj (xWeight 2 z), Complex.conj_im, Complex.conj_im,
      hzW, pair_add_left hx (config_valid u) hg.1, Complex.add_im]
    linarith only [h]
  refine ⟨hx,hy,?_⟩
  filter_upwards [hSame] with k hk
  have hpos : 0 < bracket k := by unfold bracket; positivity
  exact smul_right_injective _ (pow_ne_zero 2 hpos.ne') hk

end QG.Scalar.Laboratory
