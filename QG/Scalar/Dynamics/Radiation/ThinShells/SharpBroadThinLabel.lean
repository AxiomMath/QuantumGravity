import QG.Boson.FreeFlight
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery

/-! Recover valid physical labels from the first weighted increment. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open QG.Scalar.Fields (toAmp_toEnergy)
open QG.Scalar.Laboratory (newtonFirstWeight newton_label_recovery)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private first_weight_toAmp from QG.Scalar.Laboratory.Newton.Shear.NewtonLabelRecovery

set_option autoImplicit false

/-- The weighted incident free flight and the first weighted increment
supply the infrared label bound for the smooth energy amplitude. -/
theorem broad_thin_label {c : Constants} {x y : Amp} {t : ℝ} (hx : Amplitude (weightAmp (labelWeight 1) x))
    (hy : SmoothEnergy y)
    (hd : Amplitude (weightAmp (labelWeight 1) (toAmp c (y - freeFlight t (toEnergy c x))))) :
    Amplitude (toAmp c y) ∧ ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c y)) := by
  let z := freeFlight t (toEnergy c x)
  have hEq : weightAmp (labelWeight 1) (toAmp c z) =ᵐ[volume]
      freeFlight t (weightAmp (labelWeight 1) x) := by
    filter_upwards [toAmp_toEnergy c x] with k hk
    calc
      weightAmp (labelWeight 1) (toAmp c z) k =
          freeFlight t (weightAmp (labelWeight 1) (toAmp c (toEnergy c x))) k := by
        funext i
        simp only [z, weightAmp, toAmp, weightedAmp, Pi.smul_apply, freeFlight,
          Complex.real_smul, smul_eq_mul]
        ring
      _ = _ := by
        funext i
        simp only [freeFlight, weightAmp, hk]
  have hFlight : Amplitude (weightAmp (newtonFirstWeight c) z) := by
    rw [← first_weight_toAmp]
    exact (amplitude_congr hEq).mpr (freeFlight_valid t hx)
  change Amplitude (weightAmp (labelWeight 1) (toAmp c (y - z))) at hd
  rw [first_weight_toAmp, weightAmp_sub] at hd
  refine newton_label_recovery c hy ?_
  simpa only [sub_add_cancel] using amplitude_add hd hFlight

end QG.Scalar.Dynamics.Radiation
