import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadRange
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadPrimitive
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealDual
import QG.Scalar.Fields.Returns.Laws.ClosingPulse
import QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity

/-! The flight difference of the fitted primitive gives the pulse coefficient. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (ramp profile_spec profile_edges)
open private cancelFlight_annular from QG.Scalar.Fields.Returns.Laws.ClosingPulse
open private annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private pulseDual_scale_exit from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealDual

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The common finite range for the incoming and freely evolved labels yields
the complete coefficient in energy coordinates. -/
theorem broad_flight_coefficient {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (A : Shear c) (T : ℝ) {f : Amp} (hf : Annular f) :
    ∀ᶠ l : ℝ in atTop, ∀ (hl : 1 ≤ l) (I : Finset ℕ),
      (∀ i, i ∈ I ↔ l^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ l^32) →
      let F := fun {x : Amp} (hx : Amplitude x) =>
        (responseLargeKickCenterLabel A (zero_lt_one.trans_le hl) x - x) +
          l⁻¹ • Einstein.middleSpeed C w I hl hx
      toEnergy c (freeFlight T (F hf.1) - F (freeFlight_valid T hf.1)) =ᵐ[volume]
        pulseCoefficient w completedSectors (newtonCubicContact C w) A T f l := by
  have hfT : Annular (freeFlight T f) := by
    simpa only [neg_neg] using annularNeg (cancelFlight_annular T hf)
  have hCoefficient := idealPulsePrimitive_coefficient C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors (newtonCubicContact C w)
    (newton_cubic_contacts C w) A T hf
  filter_upwards [broad_middle_range C w hf, broad_middle_range C w hfT, hCoefficient]
    with l hRange hRangeT hCoeff
  intro hl I hI F
  obtain ⟨M, hM, hMT, hMC⟩ := ((hRange hl I hI).and ((hRangeT hl I hI).and hCoeff)).exists
  let u := idealPulsePrimitive w completedSectors (newtonCubicContact C w) A l M
  let X := freeFlight (l*T) (u f) - u (freeFlight T f)
  have hF : l⁻¹ • dilate l⁻¹ (u f) =ᵐ[volume] F hf.1 :=
    (broad_primitive C w A hl M hf.1).trans (EventuallyEq.rfl.add (hM.const_smul (l⁻¹ : ℝ)))
  have hFT : l⁻¹ • dilate l⁻¹ (u (freeFlight T f)) =ᵐ[volume] F (freeFlight_valid T hf.1) :=
    (broad_primitive C w A hl M (freeFlight_valid T hf.1)).trans
      (EventuallyEq.rfl.add (hMT.const_smul (l⁻¹ : ℝ)))
  have hEnergy : pulseEnergy c l X =ᵐ[volume] toEnergy c
      (freeFlight T (F hf.1) - F (freeFlight_valid T hf.1)) := by
    rw [pulseEnergy, show X = freeFlight (l*T) (u f) - u (freeFlight T f) from rfl,
      pulseDual_scale_exit (zero_lt_one.trans_le hl)]
    exact ((flight_congr T hF).sub hFT).mono fun k hk => by simp only [toEnergy, weightedAmp, hk]
  exact hEnergy.symm.trans hMC.2.2.2.symm

end QG.Scalar.Dynamics.Radiation
