import QG.Scalar.Measurements.Stations.Writing.StationCopyLab
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
import QG.Scalar.BlackHoles.Records.Memory.Algebra

/-! Vacuum compression of one installed field, retaining the entire equipment. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Records (left_of_commute)
open private slice_left slice_right from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {K Y : Hilbert}

def stationVacuum (x : Realized c) (R : Split x.H K Y) (A : Op Y) : Op K :=
  sandwich (pairWith (Records.swapLegs R) x.o) A

theorem StationCopy.slice (C : StationCopy x) (R : Split x.H K Y) (B : Op Y)
    (hB : ∀ X, Commute B (R.left.pull (C.J.left.pull X))) :
    sandwich (pairWith (C.install R) C.z) B = R.right.pull (stationVacuum x R B) := by
  let J := C.install R
  have hComm (X : Op x.H) :
      Commute (sandwich (pairWith J C.z) B) (R.left.pull X) := by
    exact (slice_right J B (R.left.pull X) C.z C.z).symm.trans
      (Eq.trans (by rw [C.field R X, (hB X).eq]) (slice_left J B (R.left.pull X) C.z C.z))
  have hVac : stationVacuum x R (sandwich (pairWith J C.z) B) = stationVacuum x R B := by
    apply operatorDiag
    intro b
    simp only [stationVacuum, sandwichEntry]
    change ⟪(C.install R).pair (R.pair x.o b) C.z, B ((C.install R).pair (R.pair x.o b) C.z)⟫_ℂ =
      ⟪R.pair x.o b, B (R.pair x.o b)⟫_ℂ
    rw [C.initial]
  have hRecover := left_of_commute (Records.swapLegs R) x.o (Cutoffs.vacuumNorm x.D)
    (sandwich (pairWith J C.z) B) hComm
  change R.right.pull (stationVacuum x R (sandwich (pairWith J C.z) B)) =
    sandwich (pairWith J C.z) B at hRecover
  rw [hVac] at hRecover
  exact hRecover.symm

theorem StationCopy.step (C : StationCopy x) (R : Split x.H K Y) (A B : Op Y)
    (hB : ∀ X, Commute B (R.left.pull (C.J.left.pull X))) :
    stationVacuum x R (sandwich ((C.install R).left.pull A) B) =
      stationVacuum x R (sandwich A (R.right.pull (stationVacuum x R B))) := by
  rw [← C.slice R B hB]
  apply operatorDiag
  intro b
  simp only [stationVacuum, sandwichEntry]
  have hColumn : (C.install R).left.pull A (R.pair x.o b) =
      (C.install R).pair (A (R.pair x.o b)) C.z := by
    calc
      _ = (C.install R).left.pull A ((C.install R).pair (R.pair x.o b) C.z) :=
        congrArg ((C.install R).left.pull A) (C.initial R b).symm
      _ = _ := (C.install R).first A (R.pair x.o b) C.z
  change ⟪(C.install R).left.pull A (R.pair x.o b), B ((C.install R).left.pull A (R.pair x.o b))⟫_ℂ =
    ⟪(C.install R).pair (A (R.pair x.o b)) C.z, B ((C.install R).pair (A (R.pair x.o b)) C.z)⟫_ℂ
  rw [hColumn]

end QG.Scalar.Measurements.Stations
