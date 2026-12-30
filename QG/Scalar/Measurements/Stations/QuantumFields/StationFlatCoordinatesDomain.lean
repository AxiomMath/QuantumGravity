import QG.Scalar.Measurements.Area.Exterior.AreaExteriorRepresentativeMoments
import QG.Scalar.Measurements.Area.VacuumArea
import QG.Scalar.Measurements.Stations.QuantumFields.StationPatchScale

/-! The real-linear domain of smooth vacuum profiles with finite angular support. -/

open Set QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open private smoothList_zero from QG.Scalar.Measurements.Area.VacuumArea
open private smoothList_add from QG.Scalar.Measurements.Area.Exterior.AreaExteriorRepresentativeMoments
open private smoothList_real_smul from QG.Scalar.Measurements.Stations.QuantumFields.StationPatchScale

set_option autoImplicit false

/-- Smooth profiles supported inside the open radial interval and in
finitely many angular modes. -/
def stationFlatDomain (B : ℝ) : Submodule ℝ Profile where
  carrier := {F | smoothList F (Ioo 0 B) ∧ (Function.support F).Finite}
  zero_mem' := ⟨smoothList_zero _, by simp⟩
  add_mem' := fun hF hG =>
    ⟨smoothList_add hF.1 hG.1, (hF.2.union hG.2).subset (Function.support_add _ _)⟩
  smul_mem' := fun t _ hF =>
    ⟨smoothList_real_smul hF.1 t, hF.2.subset (Function.support_const_smul_subset t _)⟩

theorem stationFlatDomain_mem_iff {B : ℝ} {F : Profile} :
    F ∈ stationFlatDomain B ↔ smoothList F (Ioo 0 B) ∧ (Function.support F).Finite :=
  Iff.rfl

end QG.Scalar.Measurements.Stations
