import QG.Scalar.Measurements.Stations.Variation.StationChangeShear
import QG.Scalar.Measurements.Stations.Variation.StationChangeMixed
import QG.Scalar.Measurements.Stations.Variation.StationChangeMetric
import QG.Scalar.Measurements.Stations.Variation.StationEquatorLabel
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl

/-! Spatial odd reads of the literal label variation on the initial slice. -/

noncomputable section

open Matrix MeasureTheory Metric QG.ScalarModel
open QG.ScalarModel.Null hiding tangentMix tangentBlock
open QG.Canonical.Null (tangentMix tangentBlock)
open QG.Scalar.Barriers
open scoped Classical ContDiff InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Scalar.Geometry.Dirichlet
open private matchedPolar_radial matchedRadialLinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private screenAxis_entry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen
open private project_transpose project_mul_crossMatrix crossMatrix_mul_normal
  trace_mul_crossMatrix_eq_zero from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false

private theorem slice_spatial_pair (A : Tensor) (u v : Space3) :
    metricPair A (0,u) (0,v) = ∑ i : Axis, ∑ j : Axis, spatialBlock A i j * u i * v j := by
  simp [metricPair, at4, spatialBlock, Fin.sum_univ_succ]

private theorem slice_mixed_pair (A : Tensor) {n : Space3} (hn : ‖n‖ = 1)
    (r : ℝ) (i : Axis) :
    metricPair A (0,n) (0,r • screenAxis n i) =
      r * ((n.ofLp ᵥ* spatialBlock A) ᵥ* Project n) i := by
  rw [slice_spatial_pair]
  simp only [PiLp.smul_apply, smul_eq_mul, screenAxis_entry n hn]
  change (∑ j : Axis, ∑ k : Axis, spatialBlock A j k * n j * (r * Project n i k)) =
    r * ∑ k : Axis, (∑ j : Axis, n j * spatialBlock A j k) * Project n k i
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : Project n i k = Project n k i := congrFun (congrFun (project_transpose n hn) k) i
  rw [hp]
  ring

private theorem slice_screen_pair (A : Tensor) {n : Space3} (hn : ‖n‖ = 1)
    (r : ℝ) (i j : Axis) :
    metricPair A (0,r • screenAxis n i) (0,r • screenAxis n j) =
      r^2 * (Project n * spatialBlock A * Project n) i j := by
  rw [slice_spatial_pair]
  simp only [PiLp.smul_apply, smul_eq_mul, screenAxis_entry n hn]
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hp : Project n j k = Project n k j := congrFun (congrFun (project_transpose n hn) k) j
  rw [hp]
  ring

private theorem slice_curl_pair (Y : Function3) {n : Space3} (hn : ‖n‖ = 1)
    (G : Mat3) (s : ℝ) :
    ((n.ofLp ᵥ* (s • (1 : Mat3) + G)) ᵥ* Project n) ⬝ᵥ (oddCurl Y n).ofLp =
      (n.ofLp ᵥ* G) ⬝ᵥ (oddCurl Y n).ofLp := by
  let C := (oddCurl Y n).ofLp
  have hC : Project n *ᵥ C = C := by
    change Project n *ᵥ ((-crossMatrix n) *ᵥ (sphereGradient Y n).ofLp) = _
    rw [mulVec_mulVec, Matrix.mul_neg, project_mul_crossMatrix n hn]
    rfl
  have hN : n.ofLp ⬝ᵥ C = 0 := by
    change n.ofLp ⬝ᵥ ((-crossMatrix n) *ᵥ (sphereGradient Y n).ofLp) = 0
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_neg,
      crossMatrix_transpose, neg_neg, crossMatrix_mul_normal, zero_dotProduct]
  change _ ⬝ᵥ C = _ ⬝ᵥ C
  rw [← dotProduct_mulVec, hC, vecMul_add, vecMul_smul, vecMul_one,
    add_dotProduct, smul_dotProduct, hN, smul_zero, zero_add]

private theorem slice_shear_pair (H : Harmonics) (m : ModeIndex) {n : Space3}
    (hn : ‖n‖ = 1) (G : Mat3) (s : ℝ) :
    dot3 (Project n * (s • (1 : Mat3) + G) * Project n) (oddHarmonic (H.atMode m) n) =
      dot3 G (oddHarmonic (H.atMode m) n) := by
  let A := cartesianHessian (H.atMode m) n
  let T := TTproject n A
  let E := -crossMatrix n * T
  have hA : Aᵀ = A := cartesianHessian_symm (H.smooth m.degree m.component 2) n
  have hT : Tᵀ = T := ttproject_transpose n hn A hA
  have hE : Eᵀ = E := by
    simp only [E, neg_mul, transpose_neg, crossMatrix_ttproject_symm n hn A hA, T]
  have hPE : Project n * E = E := by
    simp only [E, ← Matrix.mul_assoc, Matrix.mul_neg, project_mul_crossMatrix n hn]
  have hTrace : E.trace = 0 := by
    rw [show E = -crossMatrix n * T from rfl, neg_mul, trace_neg, trace_mul_comm,
      trace_mul_crossMatrix_eq_zero n T hT, neg_zero]
  let S := oddHarmonic (H.atMode m) n
  have hS : S = E + E := by
    change E + Eᵀ = E + E
    rw [hE]
  have hPS : Project n * S = S := by rw [hS, mul_add, hPE]
  have hSP : S * Project n = S := by
    simpa only [transpose_mul, project_transpose n hn, hS, transpose_add, hE]
      using congrArg Matrix.transpose hPS
  have hS0 : S.trace = 0 := by simp only [hS, trace_add, hTrace, add_zero]
  change dot3 (Project n * (s • (1 : Mat3) + G) * Project n) S = dot3 G S
  simp only [dot3_eq_trace, transpose_mul, project_transpose n hn]
  simp only [Matrix.mul_assoc, hPS]
  rw [trace_mul_comm (Project n), Matrix.mul_assoc, hSP]
  simp only [transpose_add, transpose_smul, transpose_one, add_mul,
    Matrix.smul_mul, one_mul, trace_add, trace_smul, hS0, smul_zero, zero_add]

-- The slice identities hold for every mode, including the required odd modes.
theorem stationChange_slice {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z)
    (B : StationaryEnergy c) (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    (w : Label) (H : Harmonics) (m : ModeIndex)
    {a v : QuotientPoint} {r : ℝ} (ha : a ∈ D.patch)
    (hq : D.q a = (0,r)) (hv : fderiv ℝ D.q a v = (0,1)) :
    let h := (faceWardVariation D w).1
    let g := stationChangeMetric c w
    stationProbeMixed D H m h v a = r * stationChangeMixed H m g r / a.2^2 ∧
      seedProjectedOddShear D H m h a = r^2 * stationChangeShear H m g r := by
  intro h g
  have hd : DifferentiableAt ℝ D.q a :=
    ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt (by norm_num)
  have hRadial (n : Space3) : radialMap D.q a n = (0,r • n) := by simp [radialMap, hq]
  have hFrame (n : Space3) : polarFrame D.q a n v 0 = (0,n) := by
    rw [matchedPolar_radial hd, hv]
    simp [matchedRadialLinear]
  have hScreen (n : Space3) (i : Axis) :
      polarFrame D.q a n 0 (axis i) = (0,r • screenAxis n i) := by
    simp [polarFrame, hq, screenAxis, axis, EuclideanSpace.inner_single_right]
  have hSpatial (n : Space3) : ∃ s : ℝ,
      spatialBlock (h (radialMap D.q a n)) = s • (1 : Mat3) + g (r • n) := by
    rw [hRadial]
    have he := congrArg QG.Geometry.Hamiltonian.Direction.metric
      (stationEquator_label D B hLift hRadius w (r • n))
    let u := (stationarySliceChartDirection B (energyData c z) (energyData c w)).2
    refine ⟨(realizeAux u).1.1 (r • n), he.trans ?_⟩
    change candidateRayMetricRate c (energyData c w) u (r • n) = _
    ext i j
    simp [candidateRayMetricRate, stationChangeMetric, g, kr, Matrix.one_apply]
  constructor
  · unfold stationProbeMixed stationChangeMixed
    have hRead (n : Angle) :
        (∑ i, tangentMix D h a n.val v i * oddCurl (H.atMode m) n.val i) =
          r * ∑ j : Axis, (∑ i : Axis, g (r • n.val) i j * n.val i) *
            oddCurl (H.atMode m) n.val j := by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      obtain ⟨s, hs⟩ := hSpatial n.val
      simp only [tangentMix, hFrame, hScreen, slice_mixed_pair _ hn, hs, mul_assoc, ← Finset.mul_sum]
      congr 1
      simpa only [dotProduct, Matrix.vecMul, mul_comm] using
        slice_curl_pair (H.atMode m) hn (g (r • n.val)) s
    rw [integral_congr_ae (.of_forall hRead), integral_const_mul]
    ring
  · unfold seedProjectedOddShear stationChangeShear
    have hRead (n : Angle) :
        dot3 (tangentBlock D h a n.val) (oddHarmonic (H.atMode m) n.val) =
          r^2 * dot3 (g (r • n.val)) (oddHarmonic (H.atMode m) n.val) := by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      obtain ⟨s, hs⟩ := hSpatial n.val
      have hBlock : tangentBlock D h a n.val =
          r^2 • (Project n.val * (s • (1 : Mat3) + g (r • n.val)) * Project n.val) := by
        ext i j
        simp only [tangentBlock, Matrix.of_apply, hScreen, slice_screen_pair _ hn, hs,
          Matrix.smul_apply, smul_eq_mul]
      rw [hBlock, show oddHarmonic (H.atMode m) n.val = (1 : ℝ) • oddHarmonic (H.atMode m) n.val
        from (one_smul _ _).symm, dot3_scale, one_smul, mul_one, slice_shear_pair H m hn]
    rw [integral_congr_ae (.of_forall hRead), integral_const_mul]
    ring

end QG.Scalar.Measurements.Stations
