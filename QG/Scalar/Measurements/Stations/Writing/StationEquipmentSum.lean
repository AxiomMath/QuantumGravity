import QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart

/-! Symmetry and finite sums for the equipment commutation test. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Witness
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

open Records (split_commute swapLegs)
open private stationEquipmentEntry_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

variable {H K Y : Hilbert} {R : Split H K Y}

theorem StationEquipmentApart.symm {A B : Op Y} (h : StationEquipmentApart R A B)
    (o : H.E) (ho : ‖o‖ = 1) : StationEquipmentApart R B A := by
  have hId : Total (fun z : H.E => z) := (totalSpan _).mpr (by simp)
  apply stationEquipmentApart R o ho hId hId
  intro u v w z
  let E := stationEquipmentEntry R B u v
  have hAE : Commute A (R.right.pull E) := by
    apply h (R.right.pull E)
    · intro X
      exact (split_commute R X E).symm
    · intro F hF
      have hEF : Commute E F := stationEquipmentEntry_commute R hF u v
      let S := swapLegs R
      change S.left.pull E * S.left.pull F = S.left.pull F * S.left.pull E
      rw [stationLeft_mul, stationLeft_mul, hEF.eq]
  exact (stationEquipmentEntry_commute R hAE w z).symm

theorem StationEquipmentApart.sum {α β : Type} [Fintype α] [Fintype β]
    (o : H.E) (ho : ‖o‖ = 1) {A : α → Op Y} {B : β → Op Y}
    (h : ∀ i j, StationEquipmentApart R (A i) (B j)) :
    StationEquipmentApart R (∑ i, A i) (∑ j, B j) := by
  have sum_left {γ : Type} [Fintype γ] {U : γ → Op Y} {V : Op Y}
      (hUV : ∀ i, StationEquipmentApart R (U i) V) :
      StationEquipmentApart R (∑ i, U i) V := by
    intro T hT hTest
    exact Commute.sum_left _ _ _ (fun i _ => hUV i T hT hTest)
  have hRight (i : α) : StationEquipmentApart R (A i) (∑ j, B j) :=
    (sum_left (fun j => (h i j).symm o ho)).symm o ho
  exact sum_left hRight

end QG.Scalar.Measurements.Stations
