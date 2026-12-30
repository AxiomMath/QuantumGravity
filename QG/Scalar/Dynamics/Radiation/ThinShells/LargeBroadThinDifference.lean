import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergyJoin
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! Convert the first weighted energy-coordinate increment into the zeroth
weighted physical-label difference. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private softEnergy_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergyJoin
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

theorem broad_thin_difference {c : Constants} {x y : Amp} {t : ℝ} {K : ℝ}
    (hx : Amplitude (weightAmp (labelWeight 0) x))
    (hy : Amplitude (weightAmp (labelWeight 0) (toAmp c y)))
    (h : let d := toAmp c (y - freeFlight t (toEnergy c x))
         Amplitude (weightAmp (labelWeight 1) d) ∧ normAmp (weightAmp (labelWeight 1) d) ≤ K) :
    normAmp (weightAmp (labelWeight 0) (toAmp c y - freeFlight t x)) ≤ K := by
  let d := toAmp c (y - freeFlight t (toEnergy c x))
  let f := toAmp c y - freeFlight t x
  have hFlight : toAmp c (freeFlight t (toEnergy c x)) =ᵐ[volume] freeFlight t x := by
    change weightedAmp (freeFlight t (toEnergy c x))
      (fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹) =ᵐ[volume] freeFlight t x
    rw [softEnergy_weight_flight]
    exact flight_congr t (toAmp_toEnergy c x)
  have hSub : d = toAmp c y - toAmp c (freeFlight t (toEnergy c x)) := by
    funext k
    exact smul_sub _ _ _
  have hDiff : weightAmp (labelWeight 0) d =ᵐ[volume] weightAmp (labelWeight 0) f := by
    rw [hSub]
    filter_upwards [hFlight] with k hk
    simp only [f, weightAmp, Pi.sub_apply, hk]
  have hf₀ : Amplitude (weightAmp (labelWeight 0) f) := by
    rw [show f = toAmp c y - freeFlight t x from rfl, weightAmp_sub, softBall_weight_flight]
    exact amplitude_sub hy (freeFlight_valid t hx)
  have hd₀ := (amplitude_congr hDiff).mpr hf₀
  have hWeight (k : Space3) : labelWeight 0 k ≤ labelWeight 1 k := by
    simp only [labelWeight, pow_zero, one_mul, pow_one]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  have hNorm := normAmp_le_of_component_le hd₀ h.1 (fun k i => by
    simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (labelWeight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (hWeight k) (norm_nonneg _))
  rw [← normAmp_congr hDiff]
  exact hNorm.trans h.2

end QG.Scalar.Dynamics.Radiation
