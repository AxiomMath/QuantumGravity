import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity
import QG.Scalar.Laboratory.Paths.PathCoordinateJoin
import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

/-! The left lift of an apparatus is determined by its two component legs. -/

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Witness QG.Recognition
open QG.Scalar.Measurements.Stations
open private MarkedDensity.rankOne_pair from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

theorem flight_lift_eq {H K Z I I' Y : Hilbert}
    (R : Split H K Z) (J : Split Z I Y) (J' : Split Z I' Y)
    (hl : ∀ B, J.left.pull (R.left.pull B) = J'.left.pull (R.left.pull B))
    (hr : ∀ B, J.left.pull (R.right.pull B) = J'.left.pull (R.right.pull B)) :
    ∀ A, J.left.pull A = J'.left.pull A := by
  have hPairRank (u x : H.E) (v z : K.E) :
      J.left.pull (rankOne ℂ (R.pair u v) (R.pair x z)) =
        J'.left.pull (rankOne ℂ (R.pair u v) (R.pair x z)) := by
    rw [MarkedDensity.rankOne_pair R u x v z, ← stationLeft_mul J, ← stationLeft_mul J', hl, hr]
  have hRank (u : Z.E) (x : H.E) (z : K.E) :
      J.left.pull (rankOne ℂ u (R.pair x z)) = J'.left.pull (rankOne ℂ u (R.pair x z)) := by
    apply ContinuousLinearMap.ext
    intro y
    let rank : Z.E →L[ℂ] Op Z := (rankOne ℂ).flip (R.pair x z)
    let eval := ContinuousLinearMap.apply ℂ Y.E y
    have hEval : eval.comp (J.left.pull.comp rank) = eval.comp (J'.left.pull.comp rank) := by
      apply onTotal (pairTotal R)
      rintro ⟨a,b⟩
      exact DFunLike.congr_fun (hPairRank a x b z) y
    exact DFunLike.congr_fun hEval u
  intro A
  have hIdle : Total (fun y : I.E => y) := by
    rw [totalSpan]
    simp
  apply onTotal (pair_total_of_total J (pairTotal R) hIdle)
  rintro ⟨⟨x,z⟩,y⟩
  let e := R.pair x z
  change J.left.pull A (J.pair e y) = J'.left.pull A (J.pair e y)
  by_cases he : e = 0
  · have hZero : J.pair e y = 0 := he ▸ (pairWith J y).map_zero
    simp only [hZero, map_zero]
  have hScalar : ⟪e,e⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr he
  have hAct : J.left.pull (rankOne ℂ e e) (J.pair e y) = ⟪e,e⟫_ℂ • J.pair e y := by
    rw [J.first, rankOne_apply]
    exact (pairWith J y).map_smul _ _
  have hMul : A * rankOne ℂ e e = rankOne ℂ (A e) e := comp_rankOne e e A
  have hComp : J.left.pull A * J.left.pull (rankOne ℂ e e) =
      J'.left.pull A * J.left.pull (rankOne ℂ e e) := by
    calc
      _ = J.left.pull (rankOne ℂ (A e) e) := by rw [stationLeft_mul, hMul]
      _ = J'.left.pull (rankOne ℂ (A e) e) := hRank (A e) x z
      _ = _ := by
        rw [← hMul, ← stationLeft_mul, ← hRank e x z]
  have h := DFunLike.congr_fun hComp (J.pair e y)
  simp only [mul_apply_eq_comp, hAct, map_smul] at h
  exact smul_right_injective Y.E hScalar h

end QG.Scalar.Fields
