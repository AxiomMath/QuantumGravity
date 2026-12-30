import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereVector
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciAngularChart

/-! Mixed angular Hessian and symmetric shift derivative at a rotated pole. -/

noncomputable section

open Matrix QG.Scalar.Barriers
open QG.ScalarModel hiding angularPair
open QG.ScalarModel.Null (Harmonics ModeIndex sphereHess)
open QG.Scalar.Geometry.ADM (d4_comm_at d4_smooth_at)
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stereo stereoTangent stereo_smooth stereoTangent_orth stereoTangent_inner angularPair
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private seedMasterSphere_norm seedMasterSphere_scalar_smooth
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereScalar
open private seedMasterSphere_evenBlock seedMasterSphere_evenTensor seedMasterSphere_evenTensor_trace
  seedMasterSphere_oddVector_pair seedMasterSphere_oddTensor_pair
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereRotation
open private seedMasterSphere_evenVector seedMasterSphere_scale_d4
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereVector
open private project_as_rank_one project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private flatRicci_rotatedTangent_derivative flatRicci_rotatedTangent_differentiable
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorDivergence
open private flatRicci_tensorChart_pair from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorChart
open private flatFaceAxisExpansion from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private frameMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance

set_option autoImplicit false
set_option maxHeartbeats 1350000

private theorem seedMasterSphere_cartesianHess_pair {f : Function3} (hf : ContDiff ℝ 2 f)
    (n t w : Space3) :
    (∑ k : Axis, ∑ l : Axis, t k * cartesianHessian f n k l * w l) =
      (fderiv ℝ (fderiv ℝ f) n t) w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) n :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero n
  have hEntry (k l : Axis) :
      cartesianHessian f n k l = (fderiv ℝ (fderiv ℝ f) n (axis k)) (axis l) := by
    change partialD (partialD f k) l n = _
    rw [QG.Geometry.partialD_comm hf k l]
    change (fderiv ℝ (fun q => fderiv ℝ f q (axis l)) n) (axis k) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  conv_rhs =>
    rw [← flatFaceAxisExpansion t, ← flatFaceAxisExpansion w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hEntry, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem seedMasterSphere_poleHess (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) (i b : Index) :
    let p := facePastArealPole u r
    let f := H.atMode j
    let n := O (stereo p)
    let Y := seedMasterSphereScalar H j O
    d4 (d4 Y b) i p = flatRicciTensorChart O (cartesianHessian f) i b p +
      if (i = 2 ∧ b = 2) ∨ (i = 3 ∧ b = 3)
      then fderiv ℝ f n (O ((-4 : ℝ) • axis 0)) else 0 := by
  intro p f n Y
  let L := O.toLinearIsometry.toContinuousLinearMap
  let N (q : Four) := O (stereo q)
  let T (b : Index) (q : Four) := O (stereoTangent b q)
  have hN (q : Four) : HasFDerivAt N (L.comp (fderiv ℝ stereo q)) q :=
    L.hasFDerivAt.comp q (stereo_smooth.differentiable (by norm_num) q).hasFDerivAt
  have hf : ContDiff ℝ 2 f := H.smooth j.degree j.component 2
  have hD : d4 Y b = (fun q => fderiv ℝ f (N q) (T b q)) := by
    funext q
    change fderiv ℝ (f ∘ N) q (unit4 b) = _
    rw [((hf.differentiable two_ne_zero (N q)).hasFDerivAt.comp q (hN q)).fderiv]
    rfl
  have hG : DifferentiableAt ℝ (fderiv ℝ f ∘ N) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).comp p (hN p).differentiableAt
  have hT : DifferentiableAt ℝ (T b) p := flatRicci_rotatedTangent_differentiable O b p
  rw [hD,d4]
  change (fderiv ℝ (fun q => ((fderiv ℝ f) ∘ N) q (T b q)) p) (unit4 i) = _
  rw [fderiv_clm_apply hG hT]
  have hGN := (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (N p)).hasFDerivAt.comp
    p (hN p)).fderiv
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hGN]
  rw [add_comm]
  change (fderiv ℝ (fderiv ℝ f) n (T i p)) (T b p) +
      fderiv ℝ f n (fderiv ℝ (T b) p (unit4 i)) = _
  rw [← seedMasterSphere_cartesianHess_pair hf, flatRicciTensorChart]
  dsimp only [T]
  rw [flatRicci_rotatedTangent_derivative, flatRicci_stereoTangent_derivative_atPole]
  split_ifs <;> simp [n]

private theorem seedMasterSphere_tensor_project (O : Space3 ≃ₗᵢ[ℝ] Space3) (B : Space3 → Mat3)
    (i j : Index) (p : Four) :
    let n := O (stereo p)
    flatRicciTensorChart O (fun x => TTproject x (B x)) i j p =
      flatRicciTensorChart O B i j p - ((Project n * B n).trace / 2) * angularPair p i j := by
  intro n
  let u := O (stereoTangent i p)
  let w := O (stereoTangent j p)
  have hP (t : Index) : Project n *ᵥ (O (stereoTangent t p)).ofLp = (O (stereoTangent t p)).ofLp := by
    let v := O (stereoTangent t p)
    have hv : (fun k => n k) ⬝ᵥ v.ofLp = 0 := by
      have h : ⟪n,v⟫_ℝ = 0 := by
        rw [show ⟪n,v⟫_ℝ = _ from O.inner_map_map _ _,stereoTangent_orth]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa only [star_trivial,dotProduct_comm] using h
    rw [project_as_rank_one n (seedMasterSphere_norm O p),Matrix.sub_mulVec,
      Matrix.one_mulVec,vecMulVec_mulVec,hv]
    simp
  have hInner : u.ofLp ⬝ᵥ w.ofLp = angularPair p i j := by
    have h := O.inner_map_map (stereoTangent i p) (stereoTangent j p)
    rw [stereoTangent_inner] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa only [star_trivial,dotProduct_comm] using h
  rw [flatRicci_tensorChart_pair,flatRicci_tensorChart_pair]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change u.ofLp ⬝ᵥ (TTproject n (B n) *ᵥ w.ofLp) =
    u.ofLp ⬝ᵥ (B n *ᵥ w.ofLp) - ((Project n * B n).trace / 2) * angularPair p i j
  rw [TTproject,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    ← Matrix.mulVec_mulVec, hP j, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
    ← Matrix.mulVec_transpose,project_transpose n (seedMasterSphere_norm O p), hP i,hInner]
  rfl

private theorem seedMasterSphere_evenTensor_eval (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (i b : Index) (p : Four) :
    let n := O (stereo p)
    seedMasterSphere_evenTensor H j O i b p =
      2 * (flatRicciTensorChart O (cartesianHessian (H.atMode j)) i b p -
        ((Project n * cartesianHessian (H.atMode j) n).trace / 2) * angularPair p i b) := by
  intro n
  change flatRicciTensorChart O (fun x => (2 : ℝ) • TTproject x (cartesianHessian (H.atMode j) x))
    i b p = _
  rw [← seedMasterSphere_tensor_project O (cartesianHessian (H.atMode j)) i b p]
  simp only [flatRicciTensorChart, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem seedMasterSphere_scalarHess_atPole (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let Y := seedMasterSphereScalar H j O
    let C := seedMasterSphere_evenTensor H j O 2 2
    let S := seedMasterSphere_evenTensor H j O 2 3
    d4 (d4 Y 3) 2 p = S p / 2 ∧ d4 (d4 Y 2) 2 p - d4 (d4 Y 3) 3 p = C p := by
  intro p Y C S
  have h₂₃ := seedMasterSphere_poleHess H j O u r 2 3
  have h₂₂ := seedMasterSphere_poleHess H j O u r 2 2
  have h₃₃ := seedMasterSphere_poleHess H j O u r 3 3
  have hT₂₃ := seedMasterSphere_evenTensor_eval H j O 2 3 p
  have hT₂₂ := seedMasterSphere_evenTensor_eval H j O 2 2 p
  have hT₃₃ := seedMasterSphere_evenTensor_eval H j O 3 3 p
  have hTr := congrFun (seedMasterSphere_evenTensor_trace H j O) p
  dsimp only at h₂₃ h₂₂ h₃₃ hT₂₃ hT₂₂ hT₃₃ hTr
  norm_num [angularPair] at h₂₃ h₂₂ h₃₃ hT₂₃ hT₂₂ hT₃₃
  refine ⟨?_,?_⟩
  · change _ = seedMasterSphere_evenTensor H j O 2 3 p / 2
    simp only [p] at hT₂₃ ⊢
    rw [h₂₃,hT₂₃]
    ring
  · change _ = seedMasterSphere_evenTensor H j O 2 2 p
    simp only [p] at hT₂₂ hT₃₃ hTr ⊢
    rw [h₂₂,h₃₃,hT₂₂]
    rw [hT₂₂,hT₃₃] at hTr
    linear_combination -hTr / 2

private theorem seedMasterSphere_evenTensor_eq (H : Harmonics) {j : ModeIndex}
    (h : j.type ≠ .odd) (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    seedMasterSphereTensor H j O = seedMasterSphere_evenTensor H j O := by
  unfold seedMasterSphereTensor seedMasterSphere_evenTensor seedMasterSphere_evenBlock
  congr 1
  funext n
  simp [seedMasterSphereBlock,h]

/-- At a pole the mixed derivative of the scalar is half the even screen. -/
theorem seedMasterSphere_scalar_mixed_atPole (H : Harmonics) {j : ModeIndex}
    (hj : j.type ≠ .odd) (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let Y := seedMasterSphereScalar H j O
    d4 (d4 Y 2) 3 p = seedMasterSphereTensor H j O 2 3 p / 2 := by
  intro p Y
  have hS : ContDiffAt ℝ 2 Y p := (seedMasterSphere_scalar_smooth H j O).contDiffAt.of_le (by norm_num)
  rw [d4_comm_at hS,seedMasterSphere_evenTensor_eq H hj O]
  exact (seedMasterSphere_scalarHess_atPole H j O u r).1

/-- The symmetrized mixed derivative of the physical shift is the 23
component of the physical screen, in either parity. -/
theorem seedMasterSphere_vector_symm_atPole (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let F := seedMasterSphereVector H j O
    d4 (F 3) 2 p + d4 (F 2) 3 p = seedMasterSphereTensor H j O 2 3 p := by
  intro p F
  have hS : ContDiffAt ℝ 2 (seedMasterSphereScalar H j O) p :=
    (seedMasterSphere_scalar_smooth H j O).contDiffAt.of_le (by norm_num)
  by_cases h : j.type = .odd
  · obtain ⟨h₂,h₃⟩ := seedMasterSphere_oddVector_pair H h O
    have hT := (seedMasterSphere_oddTensor_pair H h O).2
    dsimp only [F]
    rw [h₂,h₃,hT]
    simp only [seedMasterSphere_scale_d4 _ (d4_smooth_at hS _).differentiableAt_one]
    linear_combination -(frameMatrix O).det * (seedMasterSphere_scalarHess_atPole H j O u r).2
  · have h := seedMasterSphere_scalar_mixed_atPole H h O u r
    dsimp only [F]
    rw [seedMasterSphere_evenVector H ‹j.type ≠ .odd› O,seedMasterSphere_evenVector H ‹j.type ≠ .odd› O,
      d4_comm_at hS 3 2]
    linear_combination 2 * h

/-- The difference of the two pure derivatives of the shift is the 22
component of the trace-free screen at the pole. -/
theorem seedMasterSphere_vector_diag_atPole (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (u r : ℝ) :
    let p := facePastArealPole u r
    let F := seedMasterSphereVector H j O
    d4 (F 2) 2 p - d4 (F 3) 3 p = seedMasterSphereTensor H j O 2 2 p := by
  intro p F
  have hS : ContDiffAt ℝ 2 (seedMasterSphereScalar H j O) p :=
    (seedMasterSphere_scalar_smooth H j O).contDiffAt.of_le (by norm_num)
  by_cases h : j.type = .odd
  · obtain ⟨h₂,h₃⟩ := seedMasterSphere_oddVector_pair H h O
    have hT := (seedMasterSphere_oddTensor_pair H h O).1
    dsimp only [F]
    rw [h₂,h₃,hT]
    simp only [seedMasterSphere_scale_d4 _ (d4_smooth_at hS _).differentiableAt_one]
    rw [d4_comm_at hS 2 3]
    linear_combination (2 * (frameMatrix O).det) * (seedMasterSphere_scalarHess_atPole H j O u r).1
  · dsimp only [F]
    rw [seedMasterSphere_evenVector H h O,seedMasterSphere_evenVector H h O,
      seedMasterSphere_evenTensor_eq H h O]
    exact (seedMasterSphere_scalarHess_atPole H j O u r).2

end QG.Scalar.Laboratory
