import QG.Scalar.Measurements.Stations.Variation.StationChangeRotation
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjection

/-! The angular Dirichlet norm of a finite odd curl test. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Laboratory
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open private SeedMasterAmplitude.projection_gradient SeedMasterAmplitude.projection_curl_pair
  SeedMasterAmplitude.projection_mode_eq from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjection
open private stationChange_curl_rotation from QG.Scalar.Measurements.Stations.Variation.StationChangeRotation
open private rotationDeriv_smooth solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

set_option autoImplicit false

theorem stationChange_dirichlet (H : Harmonics) (S : Finset ModeIndex)
    (hS : ∀ m ∈ S, m.type = .odd) (a : ModeIndex → ℝ) :
    (∫ n : Angle, ∑ i : Axis, ∑ k : Axis,
      (∑ m ∈ S, a m * flatFaceSpherePartial
        (fun x => oddCurl (H.atMode m) x i) k n.val)^2 ∂solid) =
      ∑ m ∈ S, (angular m)^2 * (a m)^2 := by
  let C (m : ModeIndex) (i : Axis) (x : Space3) : ℝ := oddCurl (H.atMode m) x i
  let T (m : ModeIndex) (i k : Axis) := flatFaceSpherePartial (C m i) k
  let P (j m : ModeIndex) (x : Space3) :=
    (a j * a m) * ∑ i : Axis, ∑ k : Axis, T j i k x * T m i k x
  have hCurl (m : ModeIndex) (i : Axis) : ContDiff ℝ 1 (C m i) := by
    change ContDiff ℝ 1 (fun x => oddCurl (H.atMode m) x i)
    rw [stationChange_curl_rotation]
    exact (rotationDeriv_smooth (m := 1) (H.smooth m.degree m.component 2) _ _).neg
  have hDeriv (m : ModeIndex) (i k : Axis) : Continuous (T m i k) := by
    have hPartial (l : Axis) : Continuous (partialD (C m i) l) :=
      (partialD_smooth (m := 0) (hCurl m i) l).continuous
    have hCoord (l : Axis) : Continuous (fun x : Space3 => x l) :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
    exact (hPartial k).sub ((hCoord k).mul
      (continuous_finsetSum Finset.univ fun l _ => (hCoord l).mul (hPartial l)))
  have hRowInt (j m : ModeIndex) (i : Axis) :
      Integrable (fun n : Angle => ∑ k : Axis, T j i k n.val * T m i k n.val) solid :=
    solid_continuous_integrable
      (continuous_finsetSum Finset.univ fun k _ => (hDeriv j i k).mul (hDeriv m i k))
  have hCurlInt (j m : ModeIndex) (i : Axis) :
      Integrable (fun n : Angle => C j i n.val * C m i n.val) solid :=
    solid_continuous_integrable ((hCurl j i).continuous.mul (hCurl m i).continuous)
  have hInt (j m : ModeIndex) : Integrable (fun n : Angle => P j m n.val) solid := by
    have hRows : Integrable (fun n : Angle => ∑ i : Axis, ∑ k : Axis, T j i k n.val * T m i k n.val) solid :=
      integrable_finsetSum Finset.univ fun i _ => hRowInt j m i
    exact hRows.const_mul _
  have hPair (j : ModeIndex) (hj : j ∈ S) (m : ModeIndex) (hm : m ∈ S) :
      (∫ n : Angle, P j m n.val ∂solid) = if j = m then (angular j)^2 * (a j)^2 else 0 := by
    have hRotation :
        (∫ n : Angle, ∑ i : Axis, ∑ k : Axis, T j i k n.val * T m i k n.val ∂solid) =
          angular m * ∫ n : Angle, ∑ i : Axis, C j i n.val * C m i n.val ∂solid := by
      rw [integral_finsetSum Finset.univ (fun i _ => hRowInt j m i),
        integral_finsetSum Finset.univ (fun i _ => hCurlInt j m i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => stationChange_rotation H j m (hS m hm) i
    have hMatch : (j.degree = m.degree ∧ j.component.val = m.component.val) ↔ j = m := by
      simpa only [hS j hj, hS m hm, true_and] using (SeedMasterAmplitude.projection_mode_eq (j := j) (k := m))
    simp only [P, integral_const_mul, hRotation, C, SeedMasterAmplitude.projection_curl_pair,
      SeedMasterAmplitude.projection_gradient, hMatch]
    by_cases hEq : j = m
    · subst m
      simp only [ite_true, mul_one]
      ring
    · simp only [ite_eq_right hEq, mul_zero]
  have hExpand (n : Angle) :
      (∑ i : Axis, ∑ k : Axis, (∑ m ∈ S, a m * T m i k n.val)^2) =
        ∑ j ∈ S, ∑ m ∈ S, P j m n.val := by
    let F (i k : Axis) (j m : ModeIndex) := (a j * a m) * (T j i k n.val * T m i k n.val)
    have hSquare (i k : Axis) :
        (∑ m ∈ S, a m * T m i k n.val)^2 = ∑ j ∈ S, ∑ m ∈ S, F i k j m := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, F]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    calc
      _ = ∑ i : Axis, ∑ j ∈ S, ∑ m ∈ S, ∑ k : Axis, F i k j m := by
        simp only [hSquare]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp only [F, P, Finset.mul_sum]
  change (∫ n : Angle, ∑ i : Axis, ∑ k : Axis, (∑ m ∈ S, a m * T m i k n.val)^2 ∂solid) = _
  rw [integral_congr_ae (Filter.Eventually.of_forall hExpand),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun m _ => hInt j m)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ (fun m _ => hInt j m)]
  calc
    _ = ∑ m ∈ S, if j = m then (angular j)^2 * (a j)^2 else 0 :=
      Finset.sum_congr rfl (hPair j hj)
    _ = _ := by simp [hj]

end QG.Scalar.Measurements.Stations
