import QG.Scalar.Measurements.Stations.Rays.StationJoinedPlateau
import QG.Scalar.Measurements.Stations.Rays.StationCutProduct
import QG.Scalar.Measurements.Stations.Rays.StationCutCollar
import QG.Scalar.Measurements.Stations.Rays.StationCutList

/-! Joined cuts are complete, and smooth plateau tests determine the dual bound. -/

noncomputable section

open Set QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private stationInsideRim from QG.Scalar.Measurements.Stations.Rays.StationCutCollar

set_option autoImplicit false

theorem stationJoinedComplete {b : ℝ} (hb : 0 < b) (a : Bool)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    CompleteSpace (StationCutJoined hb a S P) := by
  let : CompleteSpace (StationCutInside hb a S P) :=
    (stationCutProduct_closed hb a S P).completeSpace_coe
  let : CompleteSpace (StationCutInside (b := 1) zero_lt_one false S P) :=
    (stationCutProduct_closed zero_lt_one false S P).completeSpace_coe
  have hClosed : IsClosed (stationCutCollar hb a S P :
      Set (StationCutInside hb a S P × StationCutInside (b := 1) zero_lt_one false S P)) := by
    rw [stationCutCollar, Submodule.coe_iInf]
    exact isClosed_iInter fun i =>
      ((stationInsideRim hb a i).comp (ContinuousLinearMap.fst ℝ _ _) -
        (stationInsideRim (b := 1) zero_lt_one false i).comp
          (ContinuousLinearMap.snd ℝ _ _)).isClosed_ker
  exact hClosed.completeSpace_coe

set_option maxHeartbeats 800000 in
theorem stationJoinedContinuous {b : ℝ} {hb : 0 < b} {a : Bool}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (X : StationCutJoined hb a S P) : Continuous (stationJoinedForm X) := by
  have hInterior : Continuous (fun z : StationCutJoined hb a S P => z.val.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hExterior : Continuous (fun z : StationCutJoined hb a S P => z.val.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact
    ((StationCutList.continuous_form b S P).comp (continuous_const.prodMk hInterior)).add
      ((StationCutList.continuous_form 1 S P).comp (continuous_const.prodMk hExterior))

set_option maxHeartbeats 800000 in
theorem stationJoinedDual {b : ℝ} {hb : 0 < b} {a : Bool}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    {X : StationCutJoined hb a S P} {M N : ℝ}
    (h : ∀ z : StationCutJoined hb a S P, StationJoinedPlateau z →
        |stationJoinedForm X z| ≤ 2*M * ‖z‖ * N) :
    ∀ z : StationCutJoined hb a S P, |stationJoinedForm X z| ≤ 2*M * ‖z‖ * N := by
  have hForm := stationJoinedContinuous X
  have hBound : Continuous (fun z : StationCutJoined hb a S P => 2*M * ‖z‖ * N) :=
    (continuous_const.mul continuous_norm).mul continuous_const
  have hClosed : IsClosed {z : StationCutJoined hb a S P |
      |stationJoinedForm X z| ≤ 2*M * ‖z‖ * N} := isClosed_le hForm.abs hBound
  have hSubset : {w : StationCutJoined hb a S P | StationJoinedPlateau w} ⊆
      {w : StationCutJoined hb a S P | |stationJoinedForm X w| ≤ 2*M * ‖w‖ * N} :=
    fun w hw => h w hw
  intro z
  exact closure_minimal hSubset hClosed (stationJoinedPlateau_dense hb a S P z)

end QG.Scalar.Measurements.Stations
