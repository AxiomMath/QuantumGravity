import QG.Scalar.Fields.Slices.SliceChartVariation
import QG.Scalar.Fields.Slices.SliceSourcedSpacetime
import QG.Scalar.Geometry.Dirichlet.CandidateRay

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry.Hamiltonian QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Canonical.BH.RegularFlow

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

open private assembled_slice_chart_value coordinates_slice_line hasDerivAt_slice_line
  from QG.Scalar.Fields.Slices.SliceSourcedSpacetime

theorem flight_frame_ward_components_chart (c : Constants)
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    (a d : Auxiliary 2) (r : Space3) :
    let M := sliceChartMetricTangent c (coordinates 2 y,a) (coordinates 2 v,d) r
    let K := spatialMetric c y (realizeAux a) r
    let V := (realizeAux a).2.2
    let B := (realizeAux d).2.2
    let h := fun i j => (realizeAux d).1.1 r * kr i j + c.kappa * position v (tt i j) r
    (∀ i j : Axis, M i.succ j.succ = h i j) ∧
    (∀ j : Axis, M 0 j.succ = ∑ i : Axis, (h j i * V i r + K j i * B i r)) ∧
    (∀ i : Axis, M i.succ 0 = M 0 i.succ) ∧
    M 0 0 = -2 * (1 + (realizeAux a).2.1 r) * (realizeAux d).2.1 r +
      ∑ i : Axis, (M 0 i.succ * V i r + liftMetric c y (realizeAux a) r 0 i.succ * B i r) := by
  intro M K V B h
  let p : FieldInput := (coordinates 2 y,a)
  let u : FieldInput := (coordinates 2 v,d)
  have hLine (s : ℝ) : p + s • u = (coordinates 2 (y + s • v),a + s • d) :=
    Prod.ext (coordinates_slice_line (hy 2) (hv 2) s).symm rfl
  have hEntry (i j : Index) :
      HasDerivAt (fun s : ℝ => liftMetric c (y + s • v) (realizeAux (a + s • d)) r i j)
        (M i j) 0 := by
    have hChart := (sliceChartMetric_hasFDerivAt c p r i j).comp_hasDerivAt_of_eq 0
      (hasDerivAt_slice_line p u) (by simp)
    apply hChart.congr_of_eventuallyEq
    refine Eventually.of_forall fun s => ?_
    change liftMetric c (y + s • v) (realizeAux (a + s • d)) r i j =
      assembledSlice c (p + s • u) i j r
    rw [hLine, assembled_slice_chart_value c (fun m => x_add (hy m) (x_smul s (hv m)))]
  have hSpatialAffine (s : ℝ) (i j : Axis) :
      spatialMetric c (y + s • v) (realizeAux (a + s • d)) r i j = K i j + s * h i j := by
    have hAffine := candidateRay_metric_affine (c := c) (hy 2) (hv 2) a d s r
    exact congrArg (fun g : Mat3 => g i j) hAffine
  have hShiftAffine (s : ℝ) (i : Axis) : (realizeAux (a + s • d)).2.2 i r = V i r + s * B i r := by
    rw [realizeAux_affine]
    rfl
  have hSpatial (i j : Axis) :
      HasDerivAt (fun s : ℝ => spatialMetric c (y + s • v) (realizeAux (a + s • d)) r i j)
        (h i j) 0 := by
    simp_rw [hSpatialAffine]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (h i j)).const_add (K i j))
  have hShift (i : Axis) : HasDerivAt (fun s : ℝ => (realizeAux (a + s • d)).2.2 i r) (B i r) 0 := by
    simp_rw [hShiftAffine]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (B i r)).const_add (V i r))
  refine ⟨fun i j => (hEntry i.succ j.succ).unique (hSpatial i j), ?_, ?_, ?_⟩
  · intro j
    apply (hEntry 0 j.succ).unique
    change HasDerivAt (fun s : ℝ => ∑ i : Axis,
      spatialMetric c (y + s • v) (realizeAux (a + s • d)) r j i *
        (realizeAux (a + s • d)).2.2 i r) _ 0
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa only [hSpatialAffine, hShiftAffine, zero_mul, add_zero] using
      (hSpatial j i).fun_mul (hShift i)
  · exact fun i => (hEntry i.succ 0).unique (hEntry 0 i.succ)
  let N (s : ℝ) := 1 + (realizeAux (a + s • d)).2.1 r
  have hN : HasDerivAt N ((realizeAux d).2.1 r) 0 := by
    have he : N = fun s => 1 + ((realizeAux a).2.1 r + s * (realizeAux d).2.1 r) := by
      funext s
      dsimp only [N]
      rw [realizeAux_affine]
      rfl
    rw [he]
    simpa only [one_mul] using ((((hasDerivAt_id' (0:ℝ)).mul_const
      ((realizeAux d).2.1 r)).const_add ((realizeAux a).2.1 r)).const_add 1)
  let g (s : ℝ) := liftMetric c (y + s • v) (realizeAux (a + s • d)) r
  have hG : HasDerivAt (fun s => ∑ i : Axis, g s 0 i.succ *
      (realizeAux (a + s • d)).2.2 i r)
      (∑ i : Axis, (M 0 i.succ * V i r + liftMetric c y (realizeAux a) r 0 i.succ * B i r)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa only [g,zero_smul,add_zero,V] using (hEntry 0 i.succ).fun_mul (hShift i)
  have hL : HasDerivAt (fun s => -(N s)^2) (-2 * (1 + (realizeAux a).2.1 r) *
      (realizeAux d).2.1 r) 0 := by
    simpa only [N,Pi.neg_def,Pi.pow_def,zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,neg_mul]
      using (hN.pow 2).neg
  exact (hEntry 0 0).unique (hL.add hG)

theorem flight_frame_time_components (c : Constants)
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v)
    (a d : Auxiliary 2) (r : Space3) :
    let M := sliceChartMetricTangent c (coordinates 2 y,a) (coordinates 2 v,d) r
    let K := spatialMetric c y (realizeAux a) r
    let V := (realizeAux a).2.2
    let B := (realizeAux d).2.2
    let h := fun i j => (realizeAux d).1.1 r * kr i j + c.kappa * position v (tt i j) r
    (∀ i j : Axis, M i.succ j.succ = h i j) ∧
    ∀ j : Axis, M 0 j.succ = ∑ i : Axis, (h j i * V i r + K j i * B i r) := by
  obtain ⟨spatial,mixed,_⟩ := flight_frame_ward_components_chart c hy hv a d r
  exact ⟨spatial,mixed⟩

end QG.Scalar.Fields
