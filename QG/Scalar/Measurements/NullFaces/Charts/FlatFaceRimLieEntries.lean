import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
import QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments

/-! Cartesian formulas for the remaining pure Lie entries at the vacuum cut. -/

noncomputable section

open Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed lie polarFrame radialMap)
open QG.Canonical.Null (tangentBlock tangentMix)
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea
open private flatFaceRimLie_pair from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatFaceClockVector flatFaceRadialVector flatFaceUnitAngular
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarMetricMoments

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The original unit clock, unit angular screen and radial frame give
the five independent scalar and vector entries used at a pure Lie rim. -/
theorem SeedDiamondRawInputs.vacuum_rimLie_entries
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) (ξ : Four → Four) :
    let D := P.realize hχ hz
    ∀ (a : ℝ × ℝ), a ∈ D.patch → ∀ n : Space3,
      let p := radialMap D.q a n
      let Y (y : Space3) := ξ (radialMap D.q a y)
      let A := fderiv ℝ ξ p flatFaceClockVector
      let B := fderiv ℝ ξ p (flatFaceRadialVector n)
      let W (i : Axis) := fderiv ℝ Y n (screenAxis n i)
      let h := lie (fun _ => vacuumTensor) ξ
      DifferentiableAt ℝ ξ p →
      metricPair (h p) flatFaceClockVector flatFaceClockVector = 2 * A.1 ∧
      metricPair (h p) flatFaceClockVector (flatFaceRadialVector n) =
        A.1 + ⟪n,A.2⟫_ℝ + B.1 ∧
      metricPair (h p) (polarFrame D.q a n (0,1) 0) (polarFrame D.q a n (0,1) 0) =
        2 * (B.1 + ⟪n,B.2⟫_ℝ) ∧
      (∀ i : Axis, a.2 * metricPair (h p) flatFaceClockVector (flatFaceUnitAngular n i) =
        a.2 * ⟪A.2,screenAxis n i⟫_ℝ + (W i).1) ∧
      ∀ i : Axis, tangentMix D h a n (0,1) i =
        a.2 * ⟪B.2,screenAxis n i⟫_ℝ + (W i).1 + ⟪n,(W i).2⟫_ℝ := by
  intro D a ha n p Y A B W h hξ
  have hq := congrArg (fun q : ℝ × ℝ => q.2) (P.vacuum_patch_ray_segment hχ hz a ha).1
  change (D.q a).2 = a.2 at hq
  have hR : polarFrame D.q a n (0,1) 0 = flatFaceRadialVector n := by
    rw [P.vacuum_patch_frame hχ hz a ha]
    simp [flatFaceRadialVector]
  have hFrame (i : Axis) : polarFrame D.q a n 0 (axis i) = (0,a.2 • screenAxis n i) := by
    rw [P.vacuum_patch_frame hχ hz a ha]
    simp [screenAxis,axis,EuclideanSpace.inner_single_right]
  have hUnit (i : Axis) : flatFaceUnitAngular n i = (0,screenAxis n i) := by
    simp [flatFaceUnitAngular,screenAxis,axis,EuclideanSpace.inner_single_right]
  have hMap : HasFDerivAt (fun y : Space3 => radialMap D.q a y)
      ((0 : Space3 →L[ℝ] ℝ).prod ((D.q a).2 • ContinuousLinearMap.id ℝ Space3)) n :=
    (hasFDerivAt_const (D.q a).1 n).prodMk ((hasFDerivAt_id n).const_smul (D.q a).2)
  have hJet (i : Axis) : fderiv ℝ ξ p (0,a.2 • screenAxis n i) = W i := by
    have he := (hξ.hasFDerivAt.comp n hMap).fderiv
    change fderiv ℝ Y n = (fderiv ℝ ξ p).comp
      ((0 : Space3 →L[ℝ] ℝ).prod ((D.q a).2 • ContinuousLinearMap.id ℝ Space3)) at he
    change (fderiv ℝ ξ p) (0,a.2 • screenAxis n i) = fderiv ℝ Y n (screenAxis n i)
    rw [he]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, _root_.zero_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, hq]
  refine ⟨?_,?_,?_,fun i => ?_,fun i => ?_⟩
  · rw [flatFaceRimLie_pair hξ]
    change minkowski A flatFaceClockVector + minkowski flatFaceClockVector A = _
    simp [minkowski,flatFaceClockVector,two_mul]
  · rw [flatFaceRimLie_pair hξ]
    change minkowski A (flatFaceRadialVector n) + minkowski flatFaceClockVector B = _
    simp [minkowski,flatFaceClockVector,flatFaceRadialVector,real_inner_comm A.2 n]
  · rw [hR, flatFaceRimLie_pair hξ]
    change minkowski B (flatFaceRadialVector n) + minkowski (flatFaceRadialVector n) B = _
    simp [minkowski,flatFaceRadialVector,real_inner_comm B.2 n,two_mul]
  · rw [flatFaceRimLie_pair hξ, hUnit]
    have he : (W i).1 = a.2 * ((fderiv ℝ ξ p) (0,screenAxis n i)).1 := by
      have hs : ((0,a.2 • screenAxis n i) : Four) = a.2 • ((0,screenAxis n i) : Four) := by
        simp [Prod.smul_mk]
      rw [← hJet i, hs, map_smul, Prod.smul_mk, smul_eq_mul]
    change a.2 * (minkowski A (0,screenAxis n i) +
      minkowski flatFaceClockVector ((fderiv ℝ ξ p) (0,screenAxis n i))) = _
    simp only [minkowski, flatFaceClockVector, mul_zero, zero_add, neg_neg, one_mul, inner_zero_left]
    rw [he]
    ring
  · change metricPair (h p) (polarFrame D.q a n (0,1) 0) (polarFrame D.q a n 0 (axis i)) = _
    rw [hR, hFrame, flatFaceRimLie_pair hξ, hJet]
    change minkowski B (0,a.2 • screenAxis n i) + minkowski (flatFaceRadialVector n) (W i) = _
    simp [minkowski,flatFaceRadialVector,real_inner_smul_right,add_assoc]

end QG.Scalar.Laboratory
