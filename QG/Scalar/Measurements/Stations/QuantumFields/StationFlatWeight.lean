import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatMultiplier
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatSum

/-! The squared norm of the radially weighted marked flat sum. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Measurements.Area.Cone

open private stationFlatSum_amplitudeSum stationFlatSum_normScaled stationFlatSum_normOrthogonal
  from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatSum

set_option autoImplicit false

private theorem stationFlatWeight_distribute
    (c : Constants) (I : Band) (s : Finset ModeIndex) (F : Profile) (W : ℝ → ℝ) :
    weightAmp (fun k => W ‖k‖) (stationFlatSum c I s F) =
      Real.sqrt c.hbar • ∑ j ∈ s, weightAmp (fun k => W ‖k‖) (modeAmp c I j (F j)) := by
  funext k
  simp only [stationFlatSum, weightAmp, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    smul_comm (W ‖k‖ : ℂ) (Real.sqrt c.hbar) (modeAmp c I j (F j) k)

/-- Radial multiplication preserves the orthogonality of the finite mode
list, so the normalized synthesis has the sum of the exact radial costs. -/
theorem stationFlatSum_multiplier
    (c : Constants) (I : Band) (s : Finset ModeIndex) (W : ℝ → ℝ) (hW : Measurable W)
    {F : Profile} (hF : ∀ j ∈ s, GramData (F j))
    (hInt : ∀ j ∈ s, IntegrableOn (fun p : ℝ => (W p)^2 * (8*p/c.hbar) *
      ‖transform1 (lowerAll j.degree (F j)) (2*p)‖^2) (Ioi 0)) :
    Amplitude (weightAmp (fun k => W ‖k‖) (stationFlatSum c I s F)) ∧
      normAmp (weightAmp (fun k => W ‖k‖) (stationFlatSum c I s F))^2 =
        c.hbar * ∑ j ∈ s, ∫ p in Ioi (0 : ℝ), (W p)^2 * (8*p/c.hbar) *
          ‖transform1 (lowerAll j.degree (F j)) (2*p)‖^2 := by
  let u (j : ModeIndex) := weightAmp (fun k => W ‖k‖) (modeAmp c I j (F j))
  have hu (j : ModeIndex) (hj : j ∈ s) : Amplitude (u j) :=
    (stationFlatMode_multiplier c I j W hW (hF j hj) (hInt j hj)).1
  have hSum : Amplitude (∑ j ∈ s, u j) := stationFlatSum_amplitudeSum s u hu
  rw [stationFlatWeight_distribute]
  change Amplitude (Real.sqrt c.hbar • ∑ j ∈ s, u j) ∧ _
  refine ⟨amplitude_smul (Real.sqrt c.hbar : ℂ) hSum, ?_⟩
  change normAmp (Real.sqrt c.hbar • ∑ j ∈ s, u j)^2 = _
  rw [stationFlatSum_normScaled c hSum, stationFlatSum_normOrthogonal s u hu]
  · exact congrArg (c.hbar * ·) (Finset.sum_congr rfl fun j hj =>
      (stationFlatMode_multiplier c I j W hW (hF j hj) (hInt j hj)).2)
  · intro i hi j hj hij
    exact stationFlatMode_multiplierOrthogonal c I hij W hW
      (hF i hi) (hF j hj) (hInt i hi) (hInt j hj)

end QG.Scalar.Measurements.Stations
