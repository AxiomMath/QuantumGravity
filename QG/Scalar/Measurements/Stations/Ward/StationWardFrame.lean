import QG.Scalar.Measurements.Stations.Ward.StationWardHalfBound
import QG.Scalar.Measurements.Stations.Ward.StationWardRaised
import QG.Scalar.Measurements.Stations.Ward.StationWardResolvent

/-! Transport both physical tests using the amplitude and first integer graphs. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

open QG.Scalar.Geometry (tangentInv)
open Geometry.DifferenceProof (mapValid)

/-- The ordinary probe retains the inhomogeneous term. The raised
probe has a homogeneous estimate by the inverse symplectic graph. -/
theorem stationWardFrame (c : Constants) {b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    ∃ L > (0:ℝ), ∀ F : Tangent, StationWaveFrame b R F →
      StationWaveFrame b R (tangentInv F) → ∀ f, Annular f →
      StationWardDomain (ampLp (F.direct f)) ∧
      ‖stationWardUp (ampLp (F.direct f))‖ ≤ L * (normAmp f + normAmp (toEnergy c f)) ∧
      ‖stationWardDown (ampLp (F.direct (toEnergy c f)))‖ ≤ L * normAmp f := by
  obtain ⟨M,hM,resolvent⟩ := stationWardResolvent hb hR
  have graph (F : Tangent) (hF : StationWaveFrame b R F)
      (hInv : StationWaveFrame b R (tangentInv F)) (f : Amp) (hf : Annular f) :
      StationWardDomain (ampLp f) ∧ StationWardDomain (ampLp (F.direct f)) ∧
      ‖stationWardUp (ampLp (F.direct f))‖ ≤ M * ‖stationWardUp (ampLp f)‖ := by
    obtain ⟨h,h',bound⟩ := resolvent F hF hInv f hf
    exact ⟨h,h',stationWardHalfBound hf.1 (mapValid F.continuous.1 hf.1) h h' hM bound⟩
  let P := M * (1+(Real.sqrt c.hbar)⁻¹)
  let Q := M * Real.sqrt c.hbar
  have hQ : 0 < Q := mul_pos hM (Real.sqrt_pos.mpr c.quantum)
  refine ⟨max P Q,hQ.trans_le (le_max_right ..),?_⟩
  intro F hF hInv f hf
  obtain ⟨h,h',price⟩ := graph F hF hInv f hf
  have hn : 0 ≤ normAmp f := Real.sqrt_nonneg _
  refine ⟨h',?_,(stationWardRaised c (F := F) hM (graph (tangentInv F) hInv hF) hf).trans
    (mul_le_mul_of_nonneg_right (le_max_right P Q) hn)⟩
  refine (price.trans (mul_le_mul_of_nonneg_left (stationWardUpEnergy c hf h) hM.le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left P Q) (add_nonneg hn (Real.sqrt_nonneg _))

end QG.Scalar.Measurements.Stations
