import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngularProjection

/-! Odd angular adjoints in the Cartesian representation of a spherical screen. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open QG.Geometry (partialD_mul partialD_sum)
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private coordinate_partial coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private crossMatrix_mul_Project from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
open private project_mul_crossMatrix trace_mul_crossMatrix_eq_zero project_transpose
  project_as_rank_one normal_dot_normal
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private crossMatrix_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private faceSpatialCurrent_cutoff from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarCut
open private flatFaceSpherePartial_smoothOn flatFace_integrableSphere_of_continuousAt
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private flatFaceAxisExpansion from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem seedOddCurl_apply (Y : Function3) (n : Space3) (i : Axis) :
    oddCurl Y n i = ∑ k : Axis, -(crossMatrix n i k) * partialD Y k n := by
  change ((-crossMatrix n) *ᵥ (Project n *ᵥ fun k => partialD Y k n)) i = _
  rw [Matrix.mulVec_mulVec, neg_mul, crossMatrix_mul_Project]
  rfl

theorem seedOddCurl_contDiffAt (H : Harmonics) (j : ModeIndex) (i : Axis) (n : Space3) :
    ContDiffAt ℝ 3 (fun x => oddCurl (H.atMode j) x i) n := by
  simp only [seedOddCurl_apply]
  exact ContDiffAt.sum fun k _ => (crossMatrix_smooth i k).contDiffAt.neg.mul
    (((H.smooth j.degree j.component 4).fderiv_right (m := 3) (by decide)).clm_apply contDiff_const).contDiffAt

private theorem seedOddCurl_tangent (Y : Function3) {n : Space3} (hn : ‖n‖ = 1) :
    (∑ i : Axis, n i * oddCurl Y n i) = 0 := by
  let v : Axis → ℝ := fun i => n i
  have hP : v ᵥ* Project n = 0 := by
    rw [← Matrix.mulVec_transpose, project_transpose n hn, project_as_rank_one n hn,
      Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, normal_dot_normal n hn]
    simp [v]
  let A := -crossMatrix n
  have hA : Project n * A = A := by rw [Matrix.mul_neg, project_mul_crossMatrix n hn]
  have hN : v ᵥ* A = 0 := by rw [← hA, ← Matrix.vecMul_vecMul, hP, Matrix.zero_vecMul]
  change v ⬝ᵥ (A *ᵥ (Project n *ᵥ fun i => partialD Y i n)) = 0
  rw [dotProduct_mulVec, hN, zero_dotProduct]

/-- The odd curl is orthogonal to a projected gradient on the original
solid-angle measure, using only a neighborhood of the sphere. -/
theorem seedSphere_gradient_oddCurl {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) {Y f : Function3}
    (hY : ContDiff ℝ 2 Y) (hf : ContDiffOn ℝ 1 f U) :
    (∫ n : Angle, ∑ i : Axis, flatFaceSpherePartial f i n.val * oddCurl Y n.val i ∂solid) = 0 := by
  obtain ⟨χ,hχ,_,hF⟩ := faceSpatialCurrent_cutoff (v := fun _ => f)
    isClosed_sphere hU hSphere (fun _ => hf)
  let F (x : Space3) := χ x * f x
  have hPoint (n : Angle) : (∑ i : Axis, flatFaceSpherePartial f i n.val * oddCurl Y n.val i) =
      fderiv ℝ F n.val (oddCurl Y n.val) := by
    have hEq : F =ᶠ[𝓝 n.val] f := hF 0 n.val n.property
    rw [hEq.fderiv_eq]
    simp only [flatFaceSpherePartial, sub_mul, Finset.sum_sub_distrib,
      show ∀ i : Axis, n.val i * (∑ j : Axis, n.val j * partialD f j n.val) * oddCurl Y n.val i =
        (∑ j : Axis, n.val j * partialD f j n.val) * (n.val i * oddCurl Y n.val i) from fun i => by ring,
      ← Finset.mul_sum, seedOddCurl_tangent Y (mem_sphere_zero_iff_norm.mp n.property), mul_zero, sub_zero]
    conv_rhs => rw [← flatFaceAxisExpansion (oddCurl Y n.val), map_sum]
    simp only [map_smul, smul_eq_mul, partialD, mul_comm]
  rw [integral_congr_ae (.of_forall hPoint)]
  exact oddCurl_gradient_solid_integral hY (hχ 0)

private theorem seedOddCurl_partial (Y : Function3) (hY : ContDiff ℝ 2 Y)
    (n : Space3) (i j : Axis) :
    partialD (fun x => oddCurl Y x j) i n =
      ∑ k : Axis, -(crossMatrix (axis i) j k) * partialD Y k n +
      (-(crossMatrix n) * (Matrix.of fun k l => partialD (partialD Y k) l n)) j i := by
  have hC (j k : Axis) : DifferentiableAt ℝ (fun x => -(crossMatrix x j k)) n :=
    (crossMatrix_smooth j k).contDiffAt.differentiableAt (by decide) |>.neg
  have hP (k : Axis) : DifferentiableAt ℝ (partialD Y k) n :=
    ((hY.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable one_ne_zero n
  have hCD (k : Axis) : partialD (fun x => -(crossMatrix x j k)) i n = -(crossMatrix (axis i) j k) := by
    have hNeg (f : Function3) : partialD (fun x => -f x) i n = -partialD f i n := by
      simp only [partialD, fderiv_fun_neg, _root_.neg_apply]
    have hZero : partialD (fun _ : Space3 => 0) i n = 0 := by simp [partialD]
    fin_cases j <;> fin_cases k <;>
      simp [crossMatrix, axis, PiLp.single_apply, hNeg, hZero, coordinate_partial, eq_comm]
  simp only [seedOddCurl_apply]
  rw [partialD_sum Finset.univ (f := fun k x => -(crossMatrix x j k) * partialD Y k x)
    (fun k _ => (hC j k).mul (hP k))]
  have hMul (k : Axis) := partialD_mul (hC j k) (hP k) i
  simp only [hMul, hCD, Finset.sum_add_distrib, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply]
  have he (k : Axis) : partialD Y k n * -(crossMatrix (axis i) j k) =
      -(crossMatrix (axis i) j k) * partialD Y k n := mul_comm _ _
  simp only [he, add_comm]

private theorem seedOddCurl_tensor_pair
    {Y : Function3} (hY : ContDiff ℝ 2 Y) {n : Space3} (hn : ‖n‖ = 1)
    (B : Mat3) (hSym : Bᵀ = B) (hTF : TTproject n B = B) :
    (∑ i : Axis, ∑ j : Axis, B i j * flatFaceSpherePartial (fun x => oddCurl Y x j) i n) =
      dot3 B (oddHarmonic Y n) / 2 := by
  let X (j : Axis) := fun x => oddCurl Y x j
  let A : Mat3 := Matrix.of fun k l => partialD (partialD Y k) l n
  let M := -crossMatrix n
  let P := Project n
  have hBv : B *ᵥ (fun i => n i) = 0 := by rw [← hTF]; exact ttproject_mul_normal n hn B
  have hCol (j : Axis) : (∑ i : Axis, B i j * n i) = 0 := by
    have he : (∑ i : Axis, B j i * n i) = 0 := congrFun hBv j
    rw [← he]
    exact Finset.sum_congr rfl fun i _ => by rw [show B i j = B j i from congrFun (congrFun hSym j) i]
  have hReduce : (∑ i : Axis, ∑ j : Axis, B i j * flatFaceSpherePartial (X j) i n) =
      ∑ i : Axis, ∑ j : Axis, B i j * partialD (X j) i n := by
    rw [Finset.sum_comm (f := fun i j => B i j * flatFaceSpherePartial (X j) i n),
      Finset.sum_comm (f := fun i j => B i j * partialD (X j) i n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [flatFaceSpherePartial, mul_sub, Finset.sum_sub_distrib,
      ← mul_assoc, ← Finset.sum_mul, hCol, zero_mul, sub_zero]
  have hSkew : (∑ i : Axis, ∑ j : Axis,
      B i j * ∑ k : Axis, -(crossMatrix (axis i) j k) * partialD Y k n) = 0 := by
    have h10 : B 1 0 = B 0 1 := congrFun (congrFun hSym 0) 1
    have h20 : B 2 0 = B 0 2 := congrFun (congrFun hSym 0) 2
    have h21 : B 2 1 = B 1 2 := congrFun (congrFun hSym 1) 2
    norm_num [Fin.sum_univ_three, crossMatrix, axis, PiLp.single_apply, h10,h20,h21]
    ring
  rw [show (∑ i : Axis, ∑ j : Axis, B i j * flatFaceSpherePartial (fun x => oddCurl Y x j) i n) =
    (∑ i : Axis, ∑ j : Axis, B i j * flatFaceSpherePartial (X j) i n) from rfl, hReduce]
  simp only [X, seedOddCurl_partial Y hY, mul_add, Finset.sum_add_distrib, hSkew, zero_add]
  change dot3 B (M*A)ᵀ = _
  have hTrans (T : Mat3) : dot3 B Tᵀ = dot3 B T := by
    rw [dot3_eq_trace, dot3_eq_trace, hSym, ← trace_transpose (B * T), transpose_mul, hSym,
      trace_mul_comm]
  have hPB : P * B = B := by rw [← hTF]; exact project_mul_ttproject n hn B
  have hMP : M * P = M := by rw [show M = -crossMatrix n from rfl, neg_mul, crossMatrix_mul_Project]
  have hTrace : (B * M).trace = 0 := by
    rw [show M = -crossMatrix n from rfl, Matrix.mul_neg, trace_neg, trace_mul_crossMatrix_eq_zero n B hSym, neg_zero]
  have hProj : dot3 B (M * sphereHess Y n) = dot3 B (M * A) := by
    change dot3 B (M * (P*A*P - ((P*A).trace/2) • P)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc M (P*A) P,
      ← Matrix.mul_assoc M P A, hMP]
    rw [dot3_eq_trace, dot3_eq_trace, hSym, Matrix.mul_sub, trace_sub, Matrix.mul_smul,
      trace_smul, hTrace, smul_zero, sub_zero, ← Matrix.mul_assoc B (M*A) P,
      trace_mul_comm (B*(M*A)) P, ← Matrix.mul_assoc P B (M*A), hPB]
  have hOdd : dot3 B (oddHarmonic Y n) = 2 * dot3 B (M * A) := by
    change dot3 B (M * sphereHess Y n + (M * sphereHess Y n)ᵀ) = _
    have hAdd (S T : Mat3) : dot3 B (S + T) = dot3 B S + dot3 B T := by
      simp only [dot3, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hAdd]
    rw [hTrans, hProj]
    ring
  rw [hTrans, hOdd]
  ring

/-- The odd tensor harmonic is the unhalved symmetric angular gradient of
the curl, after pairing with a symmetric trace-free screen tensor. -/
theorem flatFaceSphereTensorDiv_oddCurl_adjoint {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U)
    (H : Harmonics) (m : ModeIndex) {B : Space3 → Mat3}
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun n => B n i j) U)
    (hTF : ∀ n : Angle, (B n.val)ᵀ = B n.val ∧ TTproject n.val (B n.val) = B n.val) :
    (∫ n : Angle, ∑ j : Axis, flatFaceSphereTensorDiv B j n.val *
        oddCurl (H.atMode m) n.val j ∂solid) =
      -(∫ n : Angle, dot3 (B n.val) (oddHarmonic (H.atMode m) n.val) ∂solid) / 2 := by
  let X (j : Axis) (n : Space3) := oddCurl (H.atMode m) n j
  let D (j : Axis) := flatFaceSphereTensorDiv B j
  let F (j : Axis) (n : Space3) := ∑ i : Axis, B n i j * flatFaceSpherePartial (X j) i n
  have hX (j : Axis) : ContDiffOn ℝ 1 (X j) U := fun n _ =>
    ((seedOddCurl_contDiffAt H m j n).of_le (by decide)).contDiffWithinAt
  have hD (j : Axis) : ContDiffOn ℝ 0 (D j) U :=
    flatFaceSphereDiv_smoothOn hU (k := 0) (fun i => hB i j)
  have hI (j : Axis) : Integrable (fun n : Angle => D j n.val * X j n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      ((hD j).mul ((hX j).of_le (by decide)) |>.contDiffAt (hU.mem_nhds (hSphere n.property))).continuousAt
  have hF (j : Axis) : Integrable (fun n : Angle => F j n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) =>
        ((hB i j).of_le (by decide : (0 : ℕ∞ω) ≤ 1)).mul
          (flatFaceSpherePartial_smoothOn hU (m := 0) (hX j) i))).contDiffAt
          (hU.mem_nhds (hSphere n.property)) |>.continuousAt
  have hAdj (j : Axis) : (∫ n : Angle, D j n.val * X j n.val ∂solid) =
      -(∫ n : Angle, F j n.val ∂solid) :=
    flatFaceSphereDiv_adjoint hU hSphere (fun i => hB i j) (hX j)
  have he (n : Angle) : (∑ j : Axis, F j n.val) =
      dot3 (B n.val) (oddHarmonic (H.atMode m) n.val) / 2 := by
    simp only [F]
    rw [Finset.sum_comm]
    exact seedOddCurl_tensor_pair (H.smooth m.degree m.component 2)
      (mem_sphere_zero_iff_norm.mp n.property) (B n.val) (hTF n).1 (hTF n).2
  change (∫ n : Angle, ∑ j : Axis, D j n.val * X j n.val ∂solid) = _
  calc
    _ = -∫ n : Angle, ∑ j : Axis, F j n.val ∂solid := by
      rw [integral_finsetSum _ (fun j _ => hI j), integral_finsetSum _ (fun j _ => hF j)]
      simp only [hAdj, Finset.sum_neg_distrib]
    _ = _ := by rw [integral_congr_ae (.of_forall he), integral_div, neg_div]

end QG.Scalar.Laboratory
