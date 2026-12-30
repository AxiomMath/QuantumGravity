import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceSecondDecay
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntrancePrices

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Initial graph membership supplies the physical rate integrability and
stationarity supplies the required auxiliary smoothness on the same phase. -/
theorem CarrierEntranceSlice.sharp_second_spatial_decay_of_graph
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {z : AuxiliaryModeGraph Q}
    (hu : CarrierInput S Q B u) (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    (E : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (z j))))
    (t : ℝ) :
    let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (x : Space3), R ≤ ‖x‖ → ∀ j k l,
      ‖partialD (partialD (auxiliarySlot a j) k) l x‖ ≤ C / ‖x‖ ^ 3 := by
  apply E.sharp_second_spatial_decay hu t
  · intro j
    exact contDiff_infty.mpr ((E.stationary t).regular _ (auxiliarySlot_mem _ j)).1
  · intro i
    exact (initialCarrier_rate_eLpNorm_le (by decide) le_rfl hu hz t (E.slice t).smooth (E.data t) i).1

end QG.Scalar.Geometry.AuxiliaryPrice
