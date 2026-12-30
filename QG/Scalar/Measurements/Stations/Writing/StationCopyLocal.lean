import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

/-! Identify operators that agree locally in two installations. -/

noncomputable section

open QG.ScalarModel QG.Witness QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private pairWith_left_adjoint from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

set_option autoImplicit false

/-- Cross-slices between the two installations commute with their common
operators, so they also commute with every operator satisfying the
stated commutant test. -/
theorem stationCopyLocal {H K K' Y : Hilbert}
    (P : Split H K Y) (Q : Split H K' Y) (A : Op H)
    (hA : ∀ T : Op H, (∀ B : Op H, P.left.pull B = Q.left.pull B → Commute T B) →
      Commute T A) :
    P.left.pull A = Q.left.pull A := by
  let C (u : K.E) (v : K'.E) : Op H := (pairWith P u).adjoint.comp (pairWith Q v)
  have hCross (u : K.E) (v : K'.E) : Commute (C u v) A := by
    apply hA
    intro B hB
    apply ContinuousLinearMap.ext
    intro a
    change (pairWith P u).adjoint (Q.pair (B a) v) = B ((pairWith P u).adjoint (Q.pair a v))
    rw [← Q.first B a v, ← hB, pairWith_left_adjoint]
  apply onTotal (pairTotal Q)
  rintro ⟨a, v⟩
  apply eqByTotal (pairTotal P)
  rintro ⟨b, u⟩
  rw [Q.first]
  change ⟪pairWith P u b, P.left.pull A (Q.pair a v)⟫_ℂ = ⟪pairWith P u b, Q.pair (A a) v⟫_ℂ
  simp only [← (pairWith P u).adjoint_inner_right, pairWith_left_adjoint]
  exact congrArg (fun z => ⟪b, z⟫_ℂ) (DFunLike.congr_fun (hCross u v).eq a).symm

end QG.Scalar.Measurements.Stations
