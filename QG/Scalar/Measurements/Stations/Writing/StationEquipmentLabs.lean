import QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Records (left_of_commute split_commute swapLegs)
open private slice slice_left slice_right eq_of_slices from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private stationEquipmentEntry_commute stationEquipmentCommute_iff
  from QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart

private theorem stationEquipmentLab_commute {H K L I Y : Hilbert}
    (o : H.E) (ho : ‖o‖ = 1) (R : Split H K L) (J : Split L I Y)
    (A : Op L) {C : Op Y}
    (hField : ∀ X, Commute C (J.left.pull (R.left.pull X)))
    (hEquip : ∀ E, Commute C (J.left.pull (R.right.pull E))) :
    Commute (J.left.pull A) C := by
  change J.left.pull A * C = C * J.left.pull A
  apply eq_of_slices J
  intro u v
  rw [slice_left, slice_right]
  let D := slice J C u v
  have hSlice {Z : Op L} (hZ : Commute C (J.left.pull Z)) : Commute D Z := by
    change slice J C u v * Z = Z * slice J C u v
    rw [← slice_right, ← slice_left, hZ.eq]
  let E := stationEquipmentEntry R D o o
  have hD : R.right.pull E = D :=
    left_of_commute (swapLegs R) o ho D (fun X => hSlice (hField X))
  have hTotal : Total (fun z : H.E => z) := (totalSpan _).mpr (by simp)
  have hA : Commute A (R.right.pull E) := by
    apply (stationEquipmentCommute_iff R hTotal A E).mpr
    intro v w
    exact (stationEquipmentEntry_commute R (hSlice (hEquip _)) o o).symm
  rw [hD] at hA
  exact hA.eq

variable {H K Y Y₁ Y₂ K₁ K₂ I₁ I₂ : Hilbert}

/-- Commuting equipment lifts separate both laboratories' operators on the common split. -/
theorem stationEquipmentLabs (o : H.E) (ho : ‖o‖ = 1)
    (R : Split H K Y) (R₁ : Split H K₁ Y₁) (R₂ : Split H K₂ Y₂)
    (J₁ : Split Y₁ I₁ Y) (J₂ : Split Y₂ I₂ Y)
    (h₁ : ∀ X, R.left.pull X = J₁.left.pull (R₁.left.pull X))
    (h₂ : ∀ X, R.left.pull X = J₂.left.pull (R₂.left.pull X))
    (hs : ∀ A B, Commute (J₁.left.pull (R₁.right.pull A)) (J₂.left.pull (R₂.right.pull B)))
    (A : Op Y₁) (B : Op Y₂) :
    StationEquipmentApart R (J₁.left.pull A) (J₂.left.pull B) := by
  intro T hField hTest
  let C (E : Op K₁) := J₁.left.pull (R₁.right.pull E)
  have hC (E : Op K₁) (X : Op H) : Commute (C E) (R.left.pull X) := by
    rw [h₁ X]
    exact stationPrefixIdle_commute J₁ (split_commute R₁ X E).symm
  have hEquip (E : Op K₁) : Commute T (C E) := by
    have hB : Commute (J₂.left.pull B) (C E) :=
      stationEquipmentLab_commute o ho R₂ J₂ B (fun X => by rw [← h₂ X]; exact hC E X) (hs E)
    let F := stationEquipmentEntry R (C E) o o
    have hF : R.right.pull F = C E :=
      left_of_commute (swapLegs R) o ho (C E) (hC E)
    rw [← hF] at hB ⊢
    exact hTest F hB
  exact stationEquipmentLab_commute o ho R₁ J₁ A
    (fun X => by rw [← h₁ X]; exact hField X) hEquip

end QG.Scalar.Measurements.Stations
