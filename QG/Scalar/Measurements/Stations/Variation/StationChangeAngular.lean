import QG.Scalar.Measurements.Stations.Variation.StationChangeCurl
import QG.Scalar.Measurements.Stations.Variation.StationChangeDirichlet
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic

/-! The solid-angle norms of the Cartesian mixed test for a change of lift. -/

noncomputable section

open MeasureTheory Metric QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Laboratory
open QG.Scalar.Barriers (dot3_eq_trace)
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationChange_curl_rotation from QG.Scalar.Measurements.Stations.Variation.StationChangeRotation
open private coordinate_smooth rotationDeriv_smooth solid_continuous_integrable
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private flatFaceSpherePartial_mul from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
open private flatFaceSpherePartial_coordinate from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereHarmonic
open private project_as_rank_one project_transpose project_mul_self project_trace
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false

/-- The unsymmetrized Cartesian tensor for testing the mixed momentum slot. -/
def stationChangeAngular (H : Harmonics) (S : Finset ModeIndex)
    (a : ModeIndex → ℝ) (i j : Axis) (x : Space3) : ℝ :=
  x i * ∑ m ∈ S, a m * oddCurl (H.atMode m) x j

private theorem stationChange_coordinate_energy (n : Angle) :
    (∑ i : Axis, ∑ k : Axis, (flatFaceSpherePartial (fun x : Space3 => x i) k n.val)^2) = 2 := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hEntry (i k : Axis) :
      flatFaceSpherePartial (fun x : Space3 => x i) k n.val = Project n.val i k := by
    rw [flatFaceSpherePartial_coordinate, project_as_rank_one n.val hn]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, kr, mul_comm]
  calc
    _ = dot3 (Project n.val) (Project n.val) := by simp only [hEntry, dot3, pow_two]
    _ = 2 := by
      rw [dot3_eq_trace, project_transpose n.val hn, project_mul_self n.val hn, project_trace n.val hn]

theorem stationChange_angular (H : Harmonics) (S : Finset ModeIndex)
    (hS : ∀ m ∈ S, m.type = .odd) (a : ModeIndex → ℝ) :
    let F := stationChangeAngular H S a
    (∫ n : Angle, ∑ i : Axis, ∑ j : Axis, (F i j n.val)^2 ∂solid) =
        ∑ m ∈ S, angular m * (a m)^2 ∧
    (∫ n : Angle, ∑ i : Axis, ∑ j : Axis, ∑ k : Axis,
      (flatFaceSpherePartial (F i j) k n.val)^2 ∂solid) ≤
      10 * ∑ m ∈ S, (angular m)^2 * (a m)^2 := by
  let C (m : ModeIndex) (j : Axis) (x : Space3) := oddCurl (H.atMode m) x j
  let U (j : Axis) (x : Space3) := ∑ m ∈ S, a m * C m j x
  let D (j k : Axis) := flatFaceSpherePartial (U j) k
  let P (i k : Axis) := flatFaceSpherePartial (fun x : Space3 => x i) k
  let M (x : Space3) := ∑ j : Axis, (U j x)^2
  let E (x : Space3) := ∑ j : Axis, ∑ k : Axis, (D j k x)^2
  have hUnit (n : Angle) : (∑ i : Axis, (n.val i)^2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp n.property, one_pow]
  have hMass : (∫ n : Angle, M n.val ∂solid) = ∑ m ∈ S, angular m * (a m)^2 :=
    stationChange_curl H S hS a
  dsimp only
  constructor
  · have hNorm (n : Angle) :
        (∑ i : Axis, ∑ j : Axis, (stationChangeAngular H S a i j n.val)^2) = M n.val := by
      change (∑ i : Axis, ∑ j : Axis, (n.val i * U j n.val)^2) = M n.val
      simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hUnit n, one_mul, M]
    rw [integral_congr_ae (Filter.Eventually.of_forall hNorm), hMass]
  have hCurl (m : ModeIndex) (j : Axis) : ContDiff ℝ 1 (C m j) := by
    change ContDiff ℝ 1 (fun x => oddCurl (H.atMode m) x j)
    rw [stationChange_curl_rotation]
    exact (rotationDeriv_smooth (m := 1) (H.smooth m.degree m.component 2) _ _).neg
  have hU (j : Axis) : ContDiff ℝ 1 (U j) :=
    ContDiff.sum fun m _ => contDiff_const.mul (hCurl m j)
  have hLinear (j k : Axis) (x : Space3) :
      D j k x = ∑ m ∈ S, a m * flatFaceSpherePartial (C m j) k x := by
    have hPartial (l : Axis) :
        partialD (U j) l x = ∑ m ∈ S, a m * partialD (C m j) l x := by
      change partialD (fun y => ∑ m ∈ S, a m * C m j y) l x = _
      rw [partialD_sum S (f := fun m y => a m * C m j y)
        (fun m _ => ((hCurl m j).differentiable one_ne_zero x).const_mul (a m))]
      simp only [partialD_scale]
    have hRadial :
        (∑ l : Axis, x l * ∑ m ∈ S, a m * partialD (C m j) l x) =
          ∑ m ∈ S, a m * ∑ l : Axis, x l * partialD (C m j) l x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
    change flatFaceSpherePartial (U j) k x = _
    simp only [flatFaceSpherePartial, hPartial]
    rw [hRadial, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hEnergy : (∫ n : Angle, E n.val ∂solid) = ∑ m ∈ S, (angular m)^2 * (a m)^2 := by
    simpa only [E, hLinear, C] using stationChange_dirichlet H S hS a
  have hProduct (i j k : Axis) (x : Space3) :
      flatFaceSpherePartial (stationChangeAngular H S a i j) k x =
        x i * D j k x + U j x * P i k x :=
    flatFaceSpherePartial_mul ((coordinate_smooth i 1).differentiable one_ne_zero x)
      ((hU j).differentiable one_ne_zero x) k
  have hPointwise (n : Angle) :
      (∑ i : Axis, ∑ j : Axis, ∑ k : Axis,
        (flatFaceSpherePartial (stationChangeAngular H S a i j) k n.val)^2) ≤
        4 * M n.val + 2 * E n.val := by
    have hFirst :
        (∑ i : Axis, ∑ j : Axis, ∑ k : Axis, (n.val i * D j k n.val)^2) = E n.val := by
      simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hUnit n, one_mul, E]
    have hSecond :
        (∑ i : Axis, ∑ j : Axis, ∑ k : Axis, (U j n.val * P i k n.val)^2) = 2 * M n.val := by
      rw [Finset.sum_comm]
      simp only [mul_pow, ← Finset.mul_sum]
      change (∑ j : Axis, (U j n.val)^2 * ∑ i : Axis, ∑ k : Axis, (P i k n.val)^2) = _
      rw [show (∑ i : Axis, ∑ k : Axis, (P i k n.val)^2) = 2 from stationChange_coordinate_energy n]
      change (∑ j : Axis, (U j n.val)^2 * 2) = 2 * ∑ j : Axis, (U j n.val)^2
      rw [mul_comm 2, Finset.sum_mul]
    calc
      _ ≤ ∑ i : Axis, ∑ j : Axis, ∑ k : Axis,
          2 * ((n.val i * D j k n.val)^2 + (U j n.val * P i k n.val)^2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        rw [hProduct]
        nlinarith [sq_nonneg (n.val i * D j k n.val - U j n.val * P i k n.val)]
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, hFirst, hSecond]
        ring
  have hAngularContinuous {f : Function3} (hf : ContDiff ℝ 1 f) (k : Axis) :
      Continuous (flatFaceSpherePartial f k) := by
    have hPartial (l : Axis) := (partialD_smooth (m := 0) hf l).continuous
    have hCoord (l : Axis) := (coordinate_smooth l 0).continuous
    exact (hPartial k).sub ((hCoord k).mul
      (continuous_finsetSum Finset.univ fun l _ => (hCoord l).mul (hPartial l)))
  have hMassIntegrable : Integrable (fun n : Angle => M n.val) solid :=
    solid_continuous_integrable (continuous_finsetSum Finset.univ fun j _ => (hU j).continuous.pow 2)
  have hEnergyIntegrable : Integrable (fun n : Angle => E n.val) solid :=
    solid_continuous_integrable (continuous_finsetSum Finset.univ fun j _ =>
      continuous_finsetSum Finset.univ fun k _ => (hAngularContinuous (hU j) k).pow 2)
  have hTensorIntegrable : Integrable (fun n : Angle => ∑ i : Axis, ∑ j : Axis, ∑ k : Axis,
      (flatFaceSpherePartial (stationChangeAngular H S a i j) k n.val)^2) solid :=
    solid_continuous_integrable (continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => continuous_finsetSum Finset.univ fun k _ =>
        (hAngularContinuous ((coordinate_smooth i 1).mul (hU j)) k).pow 2)
  have hWeightBound : (∑ m ∈ S, angular m * (a m)^2) ≤ ∑ m ∈ S, (angular m)^2 * (a m)^2 := by
    refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (sq_nonneg (a m))
    have hDegree : (2 : ℝ) ≤ m.degree := by exact_mod_cast m.high (by simp [hS m hm])
    have hWeight : 1 ≤ angular m := by
      unfold QG.ScalarModel.Null.angular
      nlinarith [sq_nonneg ((m.degree : ℝ) - 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hWeight) (show 0 ≤ angular m by linarith)]
  calc
    _ ≤ ∫ n : Angle, (4 * M n.val + 2 * E n.val) ∂solid :=
      integral_mono hTensorIntegrable ((hMassIntegrable.const_mul 4).add (hEnergyIntegrable.const_mul 2))
        hPointwise
    _ = 4 * (∑ m ∈ S, angular m * (a m)^2) + 2 * ∑ m ∈ S, (angular m)^2 * (a m)^2 := by
      rw [integral_add (hMassIntegrable.const_mul 4) (hEnergyIntegrable.const_mul 2),
        integral_const_mul, integral_const_mul, hMass, hEnergy]
    _ ≤ _ := by
      have hNonneg : 0 ≤ ∑ m ∈ S, (angular m)^2 * (a m)^2 :=
        Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg (angular m)) (sq_nonneg (a m))
      linarith

end QG.Scalar.Measurements.Stations
