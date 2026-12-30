import QG.Scalar.Measurements.Stations.Writing.StationCopySeparate

/-! Equipment commutation tested by field entries, with an arbitrary idle leg. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Records (left_of_commute split_commute swapLegs)
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private slice slice_left slice_right eq_of_slices from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

variable {H K Y : Hilbert}

def stationEquipmentEntry (R : Split H K Y) (A : Op Y) (u v : H.E) : Op K :=
  (pairWith (Records.swapLegs R) u).adjoint.comp
    (A.comp (pairWith (Records.swapLegs R) v))

def StationEquipmentApart (R : Split H K Y) (A B : Op Y) : Prop :=
  ∀ T : Op Y, (∀ X, Commute T (R.left.pull X)) →
    (∀ E, Commute B (R.right.pull E) → Commute T (R.right.pull E)) → Commute A T

private theorem stationEquipmentEntry_commute (R : Split H K Y) {A : Op Y} {E : Op K}
    (h : Commute A (R.right.pull E)) (u v : H.E) :
    Commute (stationEquipmentEntry R A u v) E := by
  let S := swapLegs R
  change Commute A (S.left.pull E) at h
  change slice S A u v * E = E * slice S A u v
  rw [← slice_right, ← slice_left, h.eq]

private theorem stationEquipmentCommute_iff {α : Type} (R : Split H K Y)
    {u : α → H.E} (hu : Total u) (A : Op Y) (E : Op K) :
    Commute A (R.right.pull E) ↔ ∀ i j, Commute (stationEquipmentEntry R A (u i) (u j)) E := by
  constructor
  · exact fun h i j => stationEquipmentEntry_commute R h (u i) (u j)
  · intro h
    let S := swapLegs R
    change A * S.left.pull E = S.left.pull E * A
    have hId : Total (fun z : K.E => z) := (totalSpan _).mpr (by simp)
    have hTotal := pair_total_of_total S hId hu
    apply onTotal hTotal
    rintro ⟨z,j⟩
    apply eqByTotal hTotal
    rintro ⟨w,i⟩
    have hSlice :
        slice S (A * S.left.pull E) (u i) (u j) = slice S (S.left.pull E * A) (u i) (u j) := by
      rw [slice_right, slice_left]
      exact (h i j).eq
    calc
      _ = ⟪w, slice S (A * S.left.pull E) (u i) (u j) z⟫_ℂ :=
        ((pairWith S (u i)).adjoint_inner_right w _).symm
      _ = ⟪w, slice S (S.left.pull E * A) (u i) (u j) z⟫_ℂ := by rw [hSlice]
      _ = _ := (pairWith S (u i)).adjoint_inner_right w _

theorem stationEquipmentApart {α β : Type} (R : Split H K Y) (o : H.E) (ho : ‖o‖ = 1)
    {u : α → H.E} {v : β → H.E} (hu : Total u) (hv : Total v)
    {A B : Op Y}
    (h : ∀ i j k l, Commute (stationEquipmentEntry R A (u i) (u j))
      (stationEquipmentEntry R B (v k) (v l))) :
    StationEquipmentApart R A B := by
  intro T hT hTest
  let E := stationEquipmentEntry R T o o
  have hEq : R.right.pull E = T := left_of_commute (swapLegs R) o ho T hT
  rw [← hEq]
  apply (stationEquipmentCommute_iff R hu A E).mpr
  intro i j
  have hB : Commute B (R.right.pull (stationEquipmentEntry R A (u i) (u j))) :=
    (stationEquipmentCommute_iff R hv B _).mpr (fun k l => (h i j k l).symm)
  exact (stationEquipmentEntry_commute R (hTest _ hB) o o).symm

theorem StationEquipmentApart.idle {R : Split H K Y} {A B : Op Y}
    (h : StationEquipmentApart R A B) (o : H.E) (ho : ‖o‖ = 1)
    {K' I Y' : Hilbert} (J : Split Y I Y') (Q : Split H K' Y')
    (hQ : ∀ X, Q.left.pull X = J.left.pull (R.left.pull X)) :
    StationEquipmentApart Q (J.left.pull A) (J.left.pull B) := by
  intro T hT hTest
  have hLift {D E : Op Y} (hDE : Commute D E) :
      Commute (J.left.pull D) (J.left.pull E) := by
    change J.left.pull D * J.left.pull E = J.left.pull E * J.left.pull D
    rw [stationLeft_mul, stationLeft_mul, hDE.eq]
  change J.left.pull A * T = T * J.left.pull A
  apply eq_of_slices J
  intro u v
  rw [slice_left, slice_right]
  have hSlice {E : Op Y} (hE : Commute T (J.left.pull E)) :
      Commute (slice J T u v) E := by
    change slice J T u v * E = E * slice J T u v
    rw [← slice_right, ← slice_left, hE.eq]
  apply (h (slice J T u v) ?_ ?_).eq
  · intro X
    apply hSlice
    rw [← hQ]
    exact hT X
  · intro E hE
    let F := J.left.pull (R.right.pull E)
    have hField (X : Op H) : Commute F (Q.left.pull X) := by
      rw [hQ]
      exact hLift (split_commute R X E).symm
    let D := stationEquipmentEntry Q F o o
    have hD : Q.right.pull D = F := left_of_commute (swapLegs Q) o ho F hField
    have hBD : Commute (J.left.pull B) (Q.right.pull D) := by
      rw [hD]
      exact hLift hE
    apply hSlice
    change Commute T F
    rw [← hD]
    exact hTest D hBD

end QG.Scalar.Measurements.Stations
