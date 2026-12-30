import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereScalar
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape

/-! Rotation of the two covector and trace-free tensor components. -/

noncomputable section

open Matrix QG.ScalarModel QG.Scalar.Barriers
open QG.ScalarModel.Null (Harmonics ModeIndex sphereGradient sphereHess crossMatrix oddCurl oddHarmonic)
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private stereo stereoTangent stereo_apply stereoTangent_apply stereoNum stereoNumD
  stereographicDenominator den_pos from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private seedMasterSphere_norm from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphereScalar
open private frameMatrix frameMatrix_mulVec frameMatrix_mul_transpose pullScreen pullScreen_cross
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCovariance
open private seedMaster_test from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
open private flatRicci_tensorChart_pair flatRicci_tensorChart_symm
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorChart

set_option autoImplicit false
set_option maxHeartbeats 1200000

private def seedMasterSphere_evenBlock (H : Harmonics) (j : ModeIndex) (n : Space3) : Mat3 :=
  (2 : ℝ) • sphereHess (H.atMode j) n

private def seedMasterSphere_evenTensor (H : Harmonics) (j : ModeIndex) (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    Index → Index → Four → ℝ :=
  flatRicciTensorChart O (seedMasterSphere_evenBlock H j)

private theorem seedMasterSphere_evenBlock_properties (H : Harmonics) (j : ModeIndex)
    {n : Space3} (hn : ‖n‖ = 1) :
    let B := seedMasterSphere_evenBlock H j n
    Bᵀ = B ∧ TTproject n B = B := by
  obtain ⟨hS,hT⟩ := (seedMaster_test H j hn).1
  constructor
  · simp [seedMasterSphere_evenBlock, hS]
  · change TTproject n ((2 : ℝ) • sphereHess (H.atMode j) n) = _
    simp only [TTproject, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hC (A : Mat3) (r : ℝ) : (2 : ℝ) • A - (2 * r / 2) • Project n =
        (2 : ℝ) • (A - (r / 2) • Project n) := by
      rw [smul_sub, smul_smul]
      congr 2
      ring
    rw [hC]
    exact congrArg ((2 : ℝ) • ·) hT

private theorem seedMasterSphere_evenTensor_trace (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    seedMasterSphere_evenTensor H j O 3 3 = fun p => -seedMasterSphere_evenTensor H j O 2 2 p := by
  funext p
  have h := flatRicci_tensorChart_trace p O
    (seedMasterSphere_evenBlock_properties H j (seedMasterSphere_norm O p)).2
  exact eq_neg_of_add_eq_zero_right h

private theorem seedMasterSphere_evenTensor_symm (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    seedMasterSphere_evenTensor H j O 3 2 = seedMasterSphere_evenTensor H j O 2 3 := by
  funext p
  exact flatRicci_tensorChart_symm p O
    (seedMasterSphere_evenBlock_properties H j (seedMasterSphere_norm O p)).1 3 2

private theorem seedMaster_cross_stereo (p : Four) :
    (crossMatrix (stereo p)).toEuclideanLin (stereoTangent 2 p) = stereoTangent 3 p ∧
    (crossMatrix (stereo p)).toEuclideanLin (stereoTangent 3 p) = -stereoTangent 2 p := by
  constructor <;> apply WithLp.ofLp_injective 2
  all_goals
    first
    | change crossMatrix (stereo p) *ᵥ (stereoTangent 2 p).ofLp = (stereoTangent 3 p).ofLp
    | change crossMatrix (stereo p) *ᵥ (stereoTangent 3 p).ofLp = (-stereoTangent 2 p).ofLp
    funext i
    fin_cases i
  all_goals
    norm_num [Matrix.mulVec, dotProduct, crossMatrix, Fin.sum_univ_three, stereo_apply, stereoNum,
      stereoTangent_apply, stereoNumD, PiLp.neg_apply]
    field_simp [(den_pos p).ne']
    unfold stereographicDenominator
    simp only [QG.Scalar.Geometry.Gauge.coordinate_apply]
    ring

private theorem seedMaster_cross_rotate (O : Space3 ≃ₗᵢ[ℝ] Space3) (n t : Space3) :
    (crossMatrix (O n)).toEuclideanLin (O t) =
      (frameMatrix O).det • O ((crossMatrix n).toEuclideanLin t) := by
  let R := frameMatrix O
  have h : crossMatrix (O n) * R = R * (R.det • crossMatrix n) := by
    rw [← pullScreen_cross O n]
    unfold pullScreen
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, frameMatrix_mul_transpose, one_mul]
  apply WithLp.ofLp_injective 2
  change crossMatrix (O n) *ᵥ (O t).ofLp =
    R.det • (O ((crossMatrix n).toEuclideanLin t)).ofLp
  rw [← frameMatrix_mulVec O t, mulVec_mulVec, h, ← mulVec_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, frameMatrix_mulVec]
  rfl

private theorem seedMaster_negCross_pair (n t w : Space3) :
    ⟪t,(-crossMatrix n).toEuclideanLin w⟫_ℝ =
      ⟪(crossMatrix n).toEuclideanLin t,w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change ((-crossMatrix n) *ᵥ w.ofLp) ⬝ᵥ t.ofLp =
    w.ofLp ⬝ᵥ (crossMatrix n *ᵥ t.ofLp)
  rw [dotProduct_comm ((-crossMatrix n) *ᵥ w.ofLp), dotProduct_mulVec, ← mulVec_transpose,
    transpose_neg, crossMatrix_transpose, neg_neg, dotProduct_comm]

private theorem seedMasterSphere_oddVector_pair (H : Harmonics) {j : ModeIndex}
    (hj : j.type = .odd) (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    seedMasterSphereVector H j O 2 = (fun q => (frameMatrix O).det * d4 (seedMasterSphereScalar H j O) 3 q) ∧
    seedMasterSphereVector H j O 3 = (fun q => -(frameMatrix O).det * d4 (seedMasterSphereScalar H j O) 2 q) := by
  constructor
  · funext p
    rw [seedMasterSphereVector, ite_eq_left hj]
    change ⟪O (stereoTangent 2 p),(-crossMatrix (O (stereo p))).toEuclideanLin
      (sphereGradient (H.atMode j) (O (stereo p)))⟫_ℝ = _
    rw [seedMaster_negCross_pair, seedMaster_cross_rotate, (seedMaster_cross_stereo p).1,
      real_inner_smul_left, seedMasterSphere_gradient]
  · funext p
    rw [seedMasterSphereVector, ite_eq_left hj]
    change ⟪O (stereoTangent 3 p),(-crossMatrix (O (stereo p))).toEuclideanLin
      (sphereGradient (H.atMode j) (O (stereo p)))⟫_ℝ = _
    rw [seedMaster_negCross_pair, seedMaster_cross_rotate, (seedMaster_cross_stereo p).2,
      map_neg, real_inner_smul_left, inner_neg_left, seedMasterSphere_gradient, mul_neg, neg_mul]

private theorem seedMasterSphere_oddBlock (H : Harmonics) (j : ModeIndex)
    {n : Space3} (hn : ‖n‖ = 1) :
    oddHarmonic (H.atMode j) n = -crossMatrix n * seedMasterSphere_evenBlock H j n := by
  have hA := cartesianHessian_symm (H.smooth j.degree j.component 2) n
  have h := crossMatrix_ttproject_symm n hn _ hA
  change (crossMatrix n * sphereHess (H.atMode j) n)ᵀ = crossMatrix n * sphereHess (H.atMode j) n at h
  rw [oddHarmonic, neg_mul, transpose_neg, h, ← two_smul ℝ, seedMasterSphere_evenBlock, neg_mul,
    Matrix.mul_smul, smul_neg]

private theorem seedMasterSphere_oddTensor_pair (H : Harmonics) {j : ModeIndex}
    (hj : j.type = .odd) (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    let C := seedMasterSphere_evenTensor H j O 2 2
    let S := seedMasterSphere_evenTensor H j O 2 3
    seedMasterSphereTensor H j O 2 2 = (fun q => (frameMatrix O).det * S q) ∧
    seedMasterSphereTensor H j O 2 3 = (fun q => -(frameMatrix O).det * C q) := by
  intro C S
  have hPair (i b : Index) (p : Four) :
      seedMasterSphereTensor H j O i b p =
        ⟪(crossMatrix (O (stereo p))).toEuclideanLin (O (stereoTangent i p)),
          (seedMasterSphere_evenBlock H j (O (stereo p))).toEuclideanLin
            (O (stereoTangent b p))⟫_ℝ := by
    rw [seedMasterSphereTensor, flatRicci_tensorChart_pair, seedMasterSphereBlock, ite_eq_left hj,
      seedMasterSphere_oddBlock H _ (seedMasterSphere_norm O p), real_inner_comm]
    have hMul (A B : Mat3) (x : Space3) : (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
      apply WithLp.ofLp_injective 2
      change (A * B) *ᵥ x.ofLp = A *ᵥ (B *ᵥ x.ofLp)
      rw [Matrix.mulVec_mulVec]
    rw [hMul, seedMaster_negCross_pair]
  constructor
  · funext p
    rw [hPair, seedMaster_cross_rotate, (seedMaster_cross_stereo p).1, real_inner_smul_left,
      real_inner_comm, ← flatRicci_tensorChart_pair]
    exact congrArg ((frameMatrix O).det * ·) (congrFun (seedMasterSphere_evenTensor_symm H j O) p)
  · funext p
    rw [hPair, seedMaster_cross_rotate, (seedMaster_cross_stereo p).1, real_inner_smul_left,
      real_inner_comm, ← flatRicci_tensorChart_pair]
    change (frameMatrix O).det * seedMasterSphere_evenTensor H j O 3 3 p = _
    rw [seedMasterSphere_evenTensor_trace, mul_neg, neg_mul]

end QG.Scalar.Laboratory
