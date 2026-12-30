import QG.Scalar.Fields.Newton.Readings.HighFlightDerivative
import QG.Scalar.Fields.Newton.Readings.HighFlightDifferential
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Measurements.Area.Multipoles.AreaSignedCauchyForm
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedGenerator
import QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

/-! Recover the ordinary energy equation from a signed label in the moving frame. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry (AmpCore)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open QG.Scalar.Laboratory (newtonSignedLabel)
open private flight_moving_of_smooth from QG.Scalar.Fields.Newton.Readings.HighFlightDerivative
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private toAmp_flight from QG.Scalar.Measurements.Area.Multipoles.AreaSignedCauchyForm
open private signed_label_to_energy from QG.Scalar.Laboratory.Newton.Shear.NewtonSignedGenerator
open private freeFlight_real_smul from QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent
open private toEnergy_add toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Free rotation preserves the energy core and commutes with its physical amplitude. -/
theorem high_flight_core (c : Constants) (p : ℝ) {z : Amp} (hz : AmpCore c z) :
    AmpCore c (freeFlight p z) ∧ toAmp c (freeFlight p z) = freeFlight p (toAmp c z) ∧
      normAmp (freeFlight p z) = normAmp z := by
  refine ⟨⟨fun m => freeFlight_X p (hz.1 m), ?_⟩, toAmp_flight c p z, normAmp_flight p z⟩
  rw [toAmp_flight]
  exact freeFlight_valid p hz.2

private theorem high_energy_smul (c : Constants) (a : ℝ) (f : Amp) :
    toEnergy c (a • f) = a • toEnergy c f := by
  funext k
  exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) a (f k)

private theorem high_energy_congr (c : Constants) {f g : Amp} (h : f =ᵐ[volume] g) :
    toEnergy c f =ᵐ[volume] toEnergy c g := by
  filter_upwards [h] with k hk
  simp only [toEnergy, weightedAmp, hk]

/-- The free clock and response terms combine to give the ordinary energy derivative. -/
theorem high_energy_rotate (c : Constants) {p : ℝ → ℝ} {s rate : ℝ} {z : ℝ → Amp}
    {g w : Amp} {R : ValidAmp → Amp} (hp : HasDerivAt p rate s)
    (hz : ∀ u, AmpCore c (z u)) (hg : Amplitude (toEnergy c g)) (hw : SmoothEnergy w)
    (hd : HasDerivAt (fun u => ampLp (z u)) (ampLp (toEnergy c g)) s)
    (hEq : g =ᵐ[volume] (-1 / c.hbar : ℝ) •
      highFlightDirection (p s) R ⟨toAmp c (z s), (hz s).2⟩)
    (hR : newtonSignedLabel c w =ᵐ[volume]
      rate • newtonSignedLabel c (freeFlight (p s) (z s)) +
        R ⟨freeFlight (p s) (toAmp c (z s)), freeFlight_valid _ (hz s).2⟩) :
    HasDerivAt (fun u => ampLp (freeFlight (p u) (z u))) (ampLp (vectorField w)) s := by
  let a : ℝ := -1 / c.hbar
  let j := freeFlight (p s) (z s)
  let b := R ⟨freeFlight (p s) (toAmp c (z s)), freeFlight_valid _ (hz s).2⟩
  have hEq' : g =ᵐ[volume] a • freeFlight (-p s) b := hEq
  have hPull : freeFlight (p s) (toEnergy c g) =ᵐ[volume] a • toEnergy c b := by
    have h := flight_congr (p s) hEq'
    rw [freeFlight_real_smul, ← freeFlight_add_time, neg_add_cancel, freeFlight_zero] at h
    simpa only [toEnergy_flight, high_energy_smul] using high_energy_congr c h
  have hSigned := high_energy_congr c hR
  simp only [toEnergy_add, high_energy_smul, signed_label_to_energy] at hSigned
  change (-c.hbar) • vectorField w =ᵐ[volume]
    rate • (-c.hbar) • vectorField j + toEnergy c b at hSigned
  have hCancel : a * (-c.hbar) = 1 := by
    dsimp only [a]
    field_simp [c.quantum.ne']
  have hSum : a • (rate • (-c.hbar) • vectorField j + toEnergy c b) =
      rate • vectorField j + a • toEnergy c b := by
    rw [smul_add, smul_comm a rate, smul_smul a (-c.hbar), hCancel, one_smul]
  have hSigned' := hSigned.const_smul a
  rw [smul_smul, hCancel, one_smul, hSum] at hSigned'
  have hVelocity : rate • vectorField j + freeFlight (p s) (toEnergy c g) =ᵐ[volume]
      vectorField w := by
    filter_upwards [hSigned', hPull] with k hk hf
    simpa only [Pi.add_apply, hf] using hk.symm
  have hj : SmoothEnergy j := (high_flight_core c (p s) (hz s)).1.1
  have hJ : Amplitude (vectorField j) := (amplitude_norm_of_order (QG.Scalar.Laboratory.newton_vector_smooth hj 0)).1
  have hW : Amplitude (vectorField w) := (amplitude_norm_of_order (QG.Scalar.Laboratory.newton_vector_smooth hw 0)).1
  have hValid := amplitude_add (line_valid hJ rate) (freeFlight_valid (p s) hg)
  have hDiff := flight_moving_of_smooth hp (fun u => (amplitude_norm_of_order ((hz u).1 0)).1)
    (hz s).1 hg hd
  rwa [ampLp_congr hValid hW hVelocity] at hDiff

end QG.Scalar.Fields
