import QG.Scalar.Measurements.Stations.Writing.StationCopyLab

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Records (left_of_commute swapLegs split_commute)
open private slice slice_left slice_right eq_of_slices from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

variable {c : Constants} {x : Realized c} {ι : Type}
    {V : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (V i)] {K Y : Hilbert}

/-- An installed laboratory commutes with the field of each distinct copy. -/
theorem StationCopies.separate (C : StationCopies x V) (R : Split x.H K Y)
    {i j : ι} (hij : i ≠ j) (B : Op Y) (X : Op x.H) :
    Commute (((C.own j).install R).left.pull B) (R.left.pull ((C.own i).J.left.pull X)) := by
  let P := C.own j
  let T := (C.own i).J.left.pull X
  let U := sandwich (pairWith (swapLegs P.J) x.o) T
  have hU : P.J.right.pull U = T :=
    left_of_commute (swapLegs P.J) x.o (Cutoffs.vacuumNorm x.D) T (C.commute i j hij X)
  have hT : (P.install R).right.pull U = R.left.pull T :=
    (P.complement R U).trans (congrArg R.left.pull hU)
  change Commute ((P.install R).left.pull B) (R.left.pull T)
  rw [← hT]
  exact split_commute _ _ _

/-- Field and equipment commutation tests pass to slices of a distinct installed drive. -/
theorem StationCopies.independent (C : StationCopies x V) (R : Split x.H K Y)
    {i j : ι} (hij : i ≠ j) (A B : Op Y)
    (h : ∀ T : Op Y, (∀ X, Commute T (R.left.pull X)) →
      (∀ E, Commute B (R.right.pull E) → Commute T (R.right.pull E)) → Commute A T) :
    Commute (((C.own i).install R).left.pull A) (((C.own j).install R).left.pull B) := by
  let P := (C.own i).install R
  let Q := (C.own j).install R
  change P.left.pull A * Q.left.pull B = Q.left.pull B * P.left.pull A
  apply eq_of_slices P
  intro u v
  rw [slice_left, slice_right]
  apply (h (slice P (Q.left.pull B) u v) ?_ ?_).eq
  · intro X
    have hX : Commute (Q.left.pull B) (P.left.pull (R.left.pull X)) := by
      change Commute (Q.left.pull B) (((C.own i).install R).left.pull (R.left.pull X))
      rw [(C.own i).field R X]
      exact C.separate R hij B X
    show slice P (Q.left.pull B) u v * R.left.pull X =
      R.left.pull X * slice P (Q.left.pull B) u v
    simpa only [slice_left, slice_right] using
      congrArg (fun T => slice P T u v) hX.eq
  · intro E hE
    have hQ : Q.left.pull (R.right.pull E) = R.right.pull E := (C.own j).equipment R E
    have hP : P.left.pull (R.right.pull E) = R.right.pull E := (C.own i).equipment R E
    have hLift : Commute (Q.left.pull B) (P.left.pull (R.right.pull E)) := by
      rw [hP, ← hQ]
      change Q.left.pull B * Q.left.pull (R.right.pull E) =
        Q.left.pull (R.right.pull E) * Q.left.pull B
      rw [stationLeft_mul, stationLeft_mul, hE.eq]
    show slice P (Q.left.pull B) u v * R.right.pull E =
      R.right.pull E * slice P (Q.left.pull B) u v
    simpa only [slice_left, slice_right] using
      congrArg (fun T => slice P T u v) hLift.eq

end QG.Scalar.Measurements.Stations
