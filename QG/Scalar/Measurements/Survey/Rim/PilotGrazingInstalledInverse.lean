import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledBank
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual

/-! The inverse-momentum cost of analysis and synthesis on the installed bank. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory
open QG.ScalarModel QG.Boson QG.Boson.Labels QG.Canonical QG.Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission
open private grazingSynthesisLabel grazingSynthesis_energy grazingSynthesis_amplitude
  from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private dualSynthesis_eq from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false

/-- The installed analysis and synthesis each pay one inverse square-root
power of the frequency scale, using the same low-pointwise constant. -/
theorem PilotGrazingInstalledBank.inverse_momentum
    {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {W : PilotGrazingInstalledCosts} {N : ℕ} {C L K d cap ε err : ℝ} {z κ : Space3}
    {rawBand band : Annulus} {T : ι → TT} {E : BumpFrame w}
    (bank : PilotGrazingInstalledBank W N C L K d cap ε err z κ rawBand band T E)
    (hL : 0 < L) (hK : 0 < K) {f : Amp} (hf : Amplitude f) :
    let B := 2 * ‖fieldScale c.hbar‖ * (1 + Real.sqrt (((1/8:ℝ)⁻¹)^2 +
      ((Fintype.card Component : ℝ)*grazingInverseSquareMass)*(1/8)*(W.lowPointwise 0)^2))
    let v := PilotSettings.coordinates (E.q K) (E.p K) (toAmp c f)
    let a := grazingEnergySynthesis E K v
    Amplitude (toAmp c a) ∧ Amplitude (toAmp c (toAmp c a)) ∧
    normAmp (toAmp c (toAmp c a)) ≤ B^2 / K * normAmp f ∧
    toAmp c a =ᵐ[volume] PilotSettings.synthesis (E.q K) (E.p K) v := by
  intro B v a
  let R := Real.sqrt (((1/8:ℝ)⁻¹)^2 +
    ((Fintype.card Component : ℝ)*grazingInverseSquareMass)*(1/8)*(W.lowPointwise 0)^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hInverse := grazingFullInverse_of_lowPointwise E hL hK
    (show 0 < (1/8 : ℝ) by norm_num) bank.dilation (D := W.lowPointwise 0)
    (by simpa only [pow_zero, div_one] using (bank.frequency_orders 0).2.2.2.1)
  have hAnalysis : ‖grazingQuadratureVector v‖ ≤ B / Real.sqrt K * normAmp f :=
    grazingEnergyCoordinates_bound E hL hK hR bank.dilation hInverse hf
  have hSynthesis := grazingDualSynthesis_of_fullInverse E hL hK hR bank.dilation hInverse v
  have hOrdinary : toAmp c a =ᵐ[volume] PilotSettings.synthesis (E.q K) (E.p K) v := by
    dsimp only [a]
    rw [grazingSynthesis_energy, grazingSynthesis_amplitude]
    exact Fields.energy_toAmp_ae c (grazingSynthesisLabel E K v)
  have hDual : toAmp c (toAmp c a) =ᵐ[volume] dualSynthesis E K v := by
    rw [dualSynthesis_eq]
    filter_upwards [hOrdinary] with k hk
    exact congrArg (fun u => (Real.sqrt (c.hbar * ‖k‖))⁻¹ • u) hk
  have hSynthesisAmplitude : Amplitude (PilotSettings.synthesis (E.q K) (E.p K) v) := by
    rw [grazingSynthesis_amplitude]
    exact amplitude_valid c.quantum _
  refine ⟨amplitude_congr hOrdinary.symm hSynthesisAmplitude,
    amplitude_congr hDual.symm hSynthesis.1, ?_, hOrdinary⟩
  rw [normAmp_congr hDual]
  have hB : 0 ≤ B / Real.sqrt K := by
    change 0 ≤ (2 * ‖fieldScale c.hbar‖ * (1 + R)) / Real.sqrt K
    positivity
  calc
    _ ≤ (B / Real.sqrt K) * ‖grazingQuadratureVector v‖ := hSynthesis.2
    _ ≤ (B / Real.sqrt K) * ((B / Real.sqrt K) * normAmp f) :=
      mul_le_mul_of_nonneg_left hAnalysis hB
    _ = _ := by rw [← mul_assoc, ← pow_two, div_pow, Real.sq_sqrt hK.le]

end QG.Scalar.Measurements.Stations
