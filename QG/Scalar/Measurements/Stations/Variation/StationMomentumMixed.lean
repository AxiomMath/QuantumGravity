import QG.Scalar.Measurements.Stations.Variation.StationChangeSlice
import QG.Scalar.Measurements.Stations.Variation.StationChangeOneForm
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl

/-! The mixed odd read in the original time and radial directions. -/

noncomputable section

open Matrix MeasureTheory Metric QG.ScalarModel
open QG.ScalarModel.Null hiding tangentMix
open QG.Canonical.Null (tangentMix)
open QG.Scalar.Barriers QG.Scalar.Laboratory
open scoped Classical ContDiff InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open private slice_mixed_pair slice_curl_pair from QG.Scalar.Measurements.Stations.Variation.StationChangeSlice
open private matchedPolar_radial matchedRadialLinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private screenAxis_entry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen
open private project_transpose project_mul_crossMatrix from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private metricPair_add_left from QG.Scalar.Fields.Reconstruction.CausalNormal
open private continuousAt_finsetSum from QG.Scalar.Fields.Reconstruction.StressVariation
open private metricPair_scale_left from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private QG.Scalar.Laboratory.oddEnergy_weight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

set_option autoImplicit false

def stationMomentumTemporal (H : Harmonics) (m : ModeIndex) (h : Metric4) (p : QuotientPoint) : ℝ :=
  (∫ n : Angle, ∑ j : Axis, h (p.1,p.2 • n.val) 0 j.succ *
    oddCurl (H.atMode m) n.val j ∂solid) / angular m

def stationMomentumRadial (H : Harmonics) (m : ModeIndex) (h : Metric4) (p : QuotientPoint) : ℝ :=
  stationChangeMixed H m (fun x => spatialBlock (h (p.1,x))) p.2

private theorem temporal_pair (A : Tensor) {n : Space3} (hn : ‖n‖ = 1) (r : ℝ) (i : Axis) :
    metricPair A (1,0) (0,r • screenAxis n i) =
      r * ((fun j : Axis => A 0 j.succ) ᵥ* Project n) i := by
  simp only [metricPair, at4, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, screenAxis_entry n hn]
  change (∑ j : Axis, A 0 j.succ * (r * Project n i j)) =
    r * ∑ j : Axis, A 0 j.succ * Project n j i
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : Project n i j = Project n j i := congrFun (congrFun (project_transpose n hn) j) i
  rw [hp]
  ring

private theorem temporal_curl_pair (Y : Function3) (A : Tensor) {n : Space3}
    (hn : ‖n‖ = 1) (r : ℝ) :
    (∑ j : Axis, metricPair A (1,0) (0,r • screenAxis n j) * oddCurl Y n j) =
      r * ∑ j : Axis, A 0 j.succ * oddCurl Y n j := by
  have hC : Project n *ᵥ (oddCurl Y n).ofLp = (oddCurl Y n).ofLp := by
    change Project n *ᵥ ((-crossMatrix n) *ᵥ (sphereGradient Y n).ofLp) = _
    rw [mulVec_mulVec, Matrix.mul_neg, project_mul_crossMatrix n hn]
    rfl
  simp only [temporal_pair _ hn, mul_assoc, ← Finset.mul_sum]
  change r * (((fun j : Axis => A 0 j.succ) ᵥ* Project n) ⬝ᵥ (oddCurl Y n).ofLp) =
    r * ((fun j : Axis => A 0 j.succ) ⬝ᵥ (oddCurl Y n).ofLp)
  rw [← dotProduct_mulVec, hC]

private theorem radial_curl_pair (Y : Function3) (A : Tensor) {n : Space3}
    (hn : ‖n‖ = 1) (r : ℝ) :
    (∑ j : Axis, metricPair A (0,n) (0,r • screenAxis n j) * oddCurl Y n j) =
      r * ∑ j : Axis, (∑ i : Axis, spatialBlock A i j * n i) * oddCurl Y n j := by
  simp only [slice_mixed_pair _ hn, mul_assoc, ← Finset.mul_sum]
  congr 1
  simpa only [zero_smul, zero_add, dotProduct, Matrix.vecMul, mul_comm] using
    slice_curl_pair Y hn (spatialBlock A) 0

theorem stationMomentum_mixed {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    (H : Harmonics) (m : ModeIndex) (hm : m.type = .odd) (h : Metric4)
    {a : QuotientPoint} (ha : a ∈ D.patch)
    (hc : ∀ n : Angle, ContinuousAt h ((D.q a).1,(D.q a).2 • n.val)) (v : QuotientPoint) :
    let p := D.q a
    let d := fderiv ℝ D.q a v
    stationProbeMixed D H m h v a =
      d.1 * (p.2 / a.2^2 * stationMomentumTemporal H m h p) +
      d.2 * (p.2 / a.2^2 * stationMomentumRadial H m h p) := by
  intro p d
  let M (n : Space3) := h (p.1,p.2 • n)
  let C (n : Space3) := oddCurl (H.atMode m) n
  let T (n : Space3) := ∑ j : Axis, M n 0 j.succ * C n j
  let R (n : Space3) := ∑ j : Axis, (∑ i : Axis, spatialBlock (M n) i j * n i) * C n j
  have hd : DifferentiableAt ℝ D.q a :=
    ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt (by norm_num)
  have hFrame (n : Space3) : polarFrame D.q a n v 0 =
      d.1 • ((1,0) : Four) + d.2 • ((0,n) : Four) := by
    rw [matchedPolar_radial hd]
    change (d.1,d.2 • n) = _
    apply Prod.ext <;> simp
  have hScreen (n : Space3) (i : Axis) :
      polarFrame D.q a n 0 (axis i) = (0,p.2 • screenAxis n i) := by
    simp [p, polarFrame, screenAxis, axis, EuclideanSpace.inner_single_right]
  have hSite : Continuous (fun y : Space3 => (p.1,p.2 • y)) :=
    continuous_const.prodMk (continuous_const_smul p.2)
  have hM (n : Angle) (i j : Index) : ContinuousAt (fun y => M y i j) n.val := by
    have hAt : ContinuousAt M n.val :=
      (hc n).comp (f := fun y : Space3 => (p.1,p.2 • y)) hSite.continuousAt
    exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hAt)
  have hT : Integrable (fun n : Angle => T n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      continuousAt_finsetSum _ fun j _ =>
        (hM n 0 j.succ).mul ((QG.Scalar.Laboratory.oddEnergy_weight_smooth H hm n j).continuousAt)
  have hR : Integrable (fun n : Angle => R n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      continuousAt_finsetSum _ fun j _ =>
        (continuousAt_finsetSum _ fun i _ =>
          (hM n i.succ j.succ).mul
            (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).continuousAt).mul
          ((QG.Scalar.Laboratory.oddEnergy_weight_smooth H hm n j).continuousAt)
  have hRead (n : Angle) :
      (∑ i, tangentMix D h a n.val v i * oddCurl (H.atMode m) n.val i) =
        (d.1 * p.2) * T n.val + (d.2 * p.2) * R n.val := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    simp only [tangentMix, hFrame, hScreen, metricPair_add_left, metricPair_scale_left,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    change d.1 * (∑ j : Axis, metricPair (M n.val) (1,0) (0,p.2 • screenAxis n.val j) * C n.val j) +
      d.2 * (∑ j : Axis, metricPair (M n.val) (0,n.val) (0,p.2 • screenAxis n.val j) * C n.val j) = _
    rw [temporal_curl_pair _ _ hn, radial_curl_pair _ _ hn]
  change (∫ n : Angle, ∑ i, tangentMix D h a n.val v i * oddCurl (H.atMode m) n.val i ∂solid) /
      (a.2^2 * angular m) =
    d.1 * (p.2 / a.2^2 * ((∫ n : Angle, T n.val ∂solid) / angular m)) +
    d.2 * (p.2 / a.2^2 * ((∫ n : Angle, R n.val ∂solid) / angular m))
  rw [integral_congr_ae (.of_forall hRead),
    integral_add (hT.const_mul (d.1 * p.2)) (hR.const_mul (d.2 * p.2)),
    integral_const_mul, integral_const_mul]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end QG.Scalar.Measurements.Stations
