import QG.Scalar.Measurements.Stations.Rays.StationCutList
import QG.Scalar.Measurements.Stations.Rays.StationCapScale
import QG.Scalar.Measurements.Stations.Rays.StationCutRegularity

/-! The finite equatorial cut of the flat reference fields. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations
namespace StationFlatCap

set_option autoImplicit false

variable {b : ℝ} {G W : Profile}

def cut (Y : StationFlatCap b W) (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    StationCutList b S P :=
  let D (j : ModeIndex) := stationCutMode b j.degree (fun r => Y.field j (0,r))
    (fun r => stationWaveTime (Y.field j) 1 (0,r))
  stationCutJoin S P D (fun m i => D (seedMasterHighPair m.1.property m.2 i))

private theorem cut_regular (hb : 0 < b) (Y : StationFlatCap b W) (j : ModeIndex) :
    StationCutRegular b (fun r => Y.field j (0,r)) (fun r => stationWaveTime (Y.field j) 1 (0,r)) :=
  (Y.wave j).equator hb

variable (hb : 0 < b) (Y : StationFlatCap b W) (T : StationFlatCap b G)
  (S : Finset ModeIndex) (P : Finset StationPolarIndex)

include hb

theorem cut_bound : Y.energy S P ≤ ‖Y.cut S P‖^2 ∧ ‖Y.cut S P‖^2 ≤ 5 * Y.energy S P := by
  let E (j : ModeIndex) := stationCapData b j.degree (fun r => Y.field j (0,r))
    (fun r => stationWaveTime (Y.field j) 1 (0,r))
  let D (j : ModeIndex) := stationCutMode b j.degree (fun r => Y.field j (0,r))
    (fun r => stationWaveTime (Y.field j) 1 (0,r))
  have one (j : ModeIndex) : E j ≤ ‖D j‖^2 ∧ ‖D j‖^2 ≤ 5 * E j :=
    stationCutMode_bound hb j.degree (cut_regular hb Y j)
  exact stationCutJoin_bound S P D (fun m i => D (seedMasterHighPair m.1.property m.2 i))
    E (fun m i => E (seedMasterHighPair m.1.property m.2 i))
    (fun j _ => one j) (fun m _ i => one (seedMasterHighPair m.1.property m.2 i))

theorem cut_form : (Y.cut S P).form (T.cut S P) = Y.form T S P := by
  have one (j : ModeIndex) :
      (stationCutMode b j.degree (fun r => Y.field j (0,r))
        (fun r => stationWaveTime (Y.field j) 1 (0,r))).form
      (stationCutMode b j.degree (fun r => T.field j (0,r))
        (fun r => stationWaveTime (T.field j) 1 (0,r))) =
      stationWaveAdvancedForm 0 b (Y.field j) (T.field j) := by
    simpa only [stationWaveAdvancedForm, sub_zero] using
      stationCutMode_form hb j.degree (cut_regular hb Y j) (cut_regular hb T j)
  simp only [cut, stationCutJoin_form, form, one]

theorem cut_sub : (Y.diff T).cut S P = Y.cut S P - T.cut S P := by
  have one (j : ModeIndex) :
      stationCutMode b j.degree (fun r => (Y.diff T).field j (0,r))
        (fun r => stationWaveTime ((Y.diff T).field j) 1 (0,r)) =
      stationCutMode b j.degree (fun r => Y.field j (0,r))
        (fun r => stationWaveTime (Y.field j) 1 (0,r)) -
      stationCutMode b j.degree (fun r => T.field j (0,r))
        (fun r => stationWaveTime (T.field j) 1 (0,r)) :=
    stationCutMode_sub hb j.degree (cut_regular hb Y j) (cut_regular hb T j)
      (cut_regular hb (Y.diff T) j)
      (fun r hr => ⟨rfl, (Y.wave j).equator_sub (T.wave j) r hr⟩)
  apply PiLp.ext
  rintro (j | ⟨m, i⟩)
  · exact one j.val
  · exact one (seedMasterHighPair m.val.1.property m.val.2 i)

theorem cut_scale (r : ℝ) : (Y.scale r).cut S P = r • Y.cut S P := by
  have one (j : ModeIndex) :
      stationCutMode b j.degree (fun x => (Y.scale r).field j (0,x))
        (fun x => stationWaveTime ((Y.scale r).field j) 1 (0,x)) =
      r • stationCutMode b j.degree (fun x => Y.field j (0,x))
        (fun x => stationWaveTime (Y.field j) 1 (0,x)) :=
    stationCutMode_scale hb j.degree r (cut_regular hb Y j) (cut_regular hb (Y.scale r) j)
      (fun x hx => ⟨rfl, (Y.wave j).equator_scale r x hx⟩)
  apply PiLp.ext
  rintro (j | ⟨m, i⟩)
  · exact one j.val
  · exact one (seedMasterHighPair m.val.1.property m.val.2 i)

end StationFlatCap
end QG.Scalar.Measurements.Stations
