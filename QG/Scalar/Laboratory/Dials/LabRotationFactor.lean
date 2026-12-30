import QG.Scalar.Laboratory.Dials.LabRotationPlanes
import Mathlib.Analysis.Matrix.Normed

/-! Eliminate the three lower entries of a proper frame by fixed plane rotations. -/

noncomputable section
open Matrix Filter
open scoped Topology InnerProductSpace Matrix.Norms.Elementwise
namespace QG.Scalar.Laboratory.LabTriangle.RotationPlanes

open QG.ScalarModel QG.ScalarModel.Lab QG.Boson

private def firstAngle (g : Mat3) : ℝ := Real.arctan (g 1 0 / g 0 0)
private def afterFirst (g : Mat3) : Mat3 := planeMatrix 0 (-firstAngle g) * g
private def secondAngle (g : Mat3) : ℝ := Real.arctan (afterFirst g 2 0 / afterFirst g 0 0)
private def afterSecond (g : Mat3) : Mat3 := planeMatrix 1 (-secondAngle g) * afterFirst g
private def thirdAngle (g : Mat3) : ℝ := Real.arctan (afterSecond g 2 1 / afterSecond g 1 1)
private def afterThird (g : Mat3) : Mat3 := planeMatrix 2 (-thirdAngle g) * afterSecond g

def angles (g : Mat3) : Axis → ℝ := ![firstAngle g, secondAngle g, thirdAngle g]

private theorem elimination {a b : ℝ} (ha : 0 < a) :
    let t := Real.arctan (b / a)
    0 < Real.cos t * a + Real.sin t * b ∧
      -Real.sin t * a + Real.cos t * b = 0 := by
  have hroot : 0 < Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp only [Real.cos_arctan, Real.sin_arctan]
  constructor
  · calc
      0 < (a + b ^ 2 / a) / Real.sqrt (1 + (b / a) ^ 2) := by positivity
      _ = _ := by field_simp [ha.ne', hroot.ne']
  · field_simp [ha.ne', hroot.ne']
    ring

private theorem leftMul_orthogonal {A B : Mat3} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (A * B)ᵀ * (A * B) = 1 := by
  rw [transpose_mul, mul_assoc, ← mul_assoc Aᵀ, hA, one_mul, hB]

private theorem columnPair {g : Mat3} (hg : gᵀ * g = 1) (i j : Axis) :
    g 0 i * g 0 j + g 1 i * g 1 j + g 2 i * g 2 j = (1 : Mat3) i j := by
  have h := congrArg (fun A : Mat3 => A i j) hg
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, add_assoc] using h

private theorem afterFirst_zero {g : Mat3} (h : 0 < g 0 0) :
    0 < afterFirst g 0 0 ∧ afterFirst g 1 0 = 0 := by
  simpa [afterFirst, firstAngle, planeMatrix, Matrix.mul_apply, Fin.sum_univ_three,
    Real.sin_neg, Real.cos_neg, neg_mul] using elimination (b := g 1 0) h

private theorem afterSecond_firstColumn {g : Mat3} (hg : gᵀ * g = 1) (h : 0 < g 0 0) :
    afterSecond g 0 0 = 1 ∧ afterSecond g 1 0 = 0 ∧ afterSecond g 2 0 = 0 := by
  obtain ⟨hn, hz⟩ := afterFirst_zero h
  have he := elimination (b := afterFirst g 2 0) hn
  have h0 : 0 < afterSecond g 0 0 ∧ afterSecond g 2 0 = 0 := by
    simpa [afterSecond, secondAngle, planeMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Real.sin_neg, Real.cos_neg, neg_mul] using he
  have h1 : afterSecond g 1 0 = 0 := by
    simpa [afterSecond, planeMatrix, Matrix.mul_apply, Fin.sum_univ_three] using hz
  have hO : (afterSecond g)ᵀ * afterSecond g = 1 := by
    exact leftMul_orthogonal (planeMatrix_orthogonal 1 _)
      (leftMul_orthogonal (planeMatrix_orthogonal 0 _) hg)
  have h2 := columnPair hO 0 0
  rw [h1, h0.2] at h2
  norm_num at h2
  refine ⟨?_, h1, h0.2⟩
  nlinarith [h0.1]

private theorem afterThird_eq_one {g : Mat3} (hO : gᵀ * g = 1) (hd : g.det = 1)
    (h0 : 0 < g 0 0) (h1 : 0 < afterSecond g 1 1) : afterThird g = 1 := by
  let H := afterSecond g
  let Q := afterThird g
  have hh : Hᵀ * H = 1 := leftMul_orthogonal (planeMatrix_orthogonal 1 _)
    (leftMul_orthogonal (planeMatrix_orthogonal 0 _) hO)
  have hq : Qᵀ * Q = 1 := leftMul_orthogonal (planeMatrix_orthogonal 2 _) hh
  have hdet : Q.det = 1 := by
    simp [Q, afterThird, afterSecond, afterFirst, Matrix.det_mul, planeMatrix_det, hd]
  obtain ⟨hH00, hH10, hH20⟩ := afterSecond_firstColumn hO h0
  have h00 : Q 0 0 = 1 := by
    simpa [Q, afterThird, planeMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hH00
  have h10 : Q 1 0 = 0 := by
    simp [Q, afterThird, planeMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hH10, hH20]
  have h20 : Q 2 0 = 0 := by
    simp [Q, afterThird, planeMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hH10, hH20]
  have h01 : Q 0 1 = 0 := by
    simpa [h00, h10, h20] using columnPair hq 0 1
  have he := elimination (b := afterSecond g 2 1) h1
  have h11pos : 0 < Q 1 1 ∧ Q 2 1 = 0 := by
    simpa [Q, afterThird, thirdAngle, planeMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      Real.sin_neg, Real.cos_neg, neg_mul] using he
  have h21 := h11pos.2
  have h11 : Q 1 1 = 1 := by
    have h := columnPair hq 1 1
    rw [h01, h21] at h
    norm_num at h
    nlinarith [h11pos.1]
  have h02 : Q 0 2 = 0 := by
    simpa [h00, h10, h20] using columnPair hq 0 2
  have h12 : Q 1 2 = 0 := by
    simpa [h01, h11, h21] using columnPair hq 1 2
  have h22 : Q 2 2 = 1 := by
    simpa [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21] using hdet
  change Q = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [h00, h01, h02, h10, h11, h12, h20, h21, h22]

private theorem factor_of_positive {g : Mat3} (hO : gᵀ * g = 1) (hd : g.det = 1)
    (h0 : 0 < g 0 0) (h1 : 0 < afterSecond g 1 1) :
    g = planeMatrix 0 (angles g 0) * (planeMatrix 1 (angles g 1) * planeMatrix 2 (angles g 2)) := by
  change g = planeMatrix 0 (firstAngle g) * (planeMatrix 1 (secondAngle g) *
    planeMatrix 2 (thirdAngle g))
  have h := afterThird_eq_one hO hd h0 h1
  have hA : g = planeMatrix 0 (firstAngle g) * afterFirst g := by
    rw [afterFirst, ← Matrix.mul_assoc, planeMatrix_inverse, one_mul]
  have hB : afterFirst g = planeMatrix 1 (secondAngle g) * afterSecond g := by
    rw [afterSecond, ← Matrix.mul_assoc, planeMatrix_inverse, one_mul]
  have hC : afterSecond g = planeMatrix 2 (thirdAngle g) := by
    conv_rhs => rw [← mul_one (planeMatrix 2 (thirdAngle g)), ← h, afterThird,
      ← Matrix.mul_assoc, planeMatrix_inverse, one_mul]
  calc
    g = planeMatrix 0 (firstAngle g) * afterFirst g := hA
    _ = planeMatrix 0 (firstAngle g) * (planeMatrix 1 (secondAngle g) * afterSecond g) := by
      rw [← hB]
    _ = _ := by rw [← hC]

private theorem firstAngle_one : firstAngle 1 = 0 := by simp [firstAngle]
private theorem afterFirst_one : afterFirst 1 = 1 := by simp [afterFirst, firstAngle_one, planeMatrix_zero]
private theorem secondAngle_one : secondAngle 1 = 0 := by simp [secondAngle, afterFirst_one]
private theorem afterSecond_one : afterSecond 1 = 1 := by simp [afterSecond, secondAngle_one, afterFirst_one, planeMatrix_zero]
private theorem thirdAngle_one : thirdAngle 1 = 0 := by simp [thirdAngle, afterSecond_one]

theorem angles_one : angles 1 = 0 := by
  funext i
  fin_cases i <;> simp [angles, firstAngle_one, secondAngle_one, thirdAngle_one]

private theorem diffMatrix_entry {g : Mat3 → Mat3} {p : Mat3}
    (hg : DifferentiableAt ℝ g p) (i j : Axis) :
    DifferentiableAt ℝ (fun A => g A i j) p := by
  let f : Mat3 → Axis → Axis → ℝ := g
  have hf : DifferentiableAt ℝ f p := hg
  have hi : DifferentiableAt ℝ (fun (A : Mat3) => f A i) p :=
    (differentiableAt_pi (Φ := f)).mp hf i
  exact (differentiableAt_pi (Φ := fun (A : Mat3) => f A i)).mp hi j

private theorem diffMatrix_mul {g h : Mat3 → Mat3} {p : Mat3}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) :
    DifferentiableAt ℝ (fun A => g A * h A) p := by
  let f : Mat3 → Axis → Axis → ℝ := fun A => g A * h A
  change DifferentiableAt ℝ f p
  refine (differentiableAt_pi (Φ := f)).mpr fun i => ?_
  refine (differentiableAt_pi (Φ := fun (A : Mat3) => f A i)).mpr fun j => ?_
  change DifferentiableAt ℝ (fun (A : Mat3) => ∑ k : Axis, g A i k * h A k j) p
  exact DifferentiableAt.fun_sum (fun k _ => (diffMatrix_entry hg i k).mul (diffMatrix_entry hh k j))

private theorem diffRatio {f : Mat3 → Mat3} (hf : DifferentiableAt ℝ f 1)
    (i j k : Axis) (h : f 1 k j ≠ 0) :
    DifferentiableAt ℝ (fun (g : Mat3) => Real.arctan (f g i j / f g k j)) 1 := by
  have hi : DifferentiableAt ℝ (fun (g : Mat3) => f g i j) 1 := diffMatrix_entry hf i j
  have hk : DifferentiableAt ℝ (fun (g : Mat3) => f g k j) 1 := diffMatrix_entry hf k j
  have hq : DifferentiableAt ℝ (fun (g : Mat3) => f g i j / f g k j) 1 := by
    conv => enter [2, g]; rw [div_eq_mul_inv]
    exact hi.fun_mul (hk.fun_inv h)
  exact Real.differentiable_arctan.differentiableAt.comp (1 : Mat3) hq

private theorem diffFirstAngle : DifferentiableAt ℝ firstAngle 1 :=
  diffRatio (f := id) differentiableAt_id 1 0 0 (by simp)

private theorem diffAfterFirst : DifferentiableAt ℝ afterFirst 1 :=
  diffMatrix_mul ((planeMatrix_differentiable 0).differentiableAt.comp (1 : Mat3) diffFirstAngle.neg)
    differentiableAt_id

private theorem diffSecondAngle : DifferentiableAt ℝ secondAngle 1 :=
  diffRatio diffAfterFirst 2 0 0 (by simp [afterFirst_one])

private theorem diffAfterSecond : DifferentiableAt ℝ afterSecond 1 :=
  diffMatrix_mul ((planeMatrix_differentiable 1).differentiableAt.comp (1 : Mat3) diffSecondAngle.neg)
    diffAfterFirst

private theorem diffThirdAngle : DifferentiableAt ℝ thirdAngle 1 :=
  diffRatio diffAfterSecond 2 1 1 (by simp [afterSecond_one])

theorem angles_differentiable : DifferentiableAt ℝ angles 1 := by
  refine (differentiableAt_pi (Φ := angles)).mpr fun i => ?_
  fin_cases i
  · exact diffFirstAngle
  · exact diffSecondAngle
  · exact diffThirdAngle

open private frame_continuousOn from QG.Scalar.Laboratory.Dials.LabTriangleCalibration in
theorem pose_factored_near_centres :
    ∀ᶠ X in 𝓝 centres, let a := angles (frame X)
      triangle.pose X = composeBoost (planePose 0 (a 0))
        (composeBoost (planePose 1 (a 1)) (planePose 2 (a 2))) := by
  have hc : ContinuousAt frame centres :=
    frame_continuousOn.continuousAt (good_open.mem_nhds centres_good)
  have hc0 : ContinuousAt (fun X => frame X 0 0) centres :=
    (diffMatrix_entry differentiableAt_id 0 0).continuousAt.comp_of_eq hc frame_centres
  have hc1 : ContinuousAt (fun X => afterSecond (frame X) 1 1) centres :=
    (diffMatrix_entry diffAfterSecond 1 1).continuousAt.comp_of_eq hc frame_centres
  have h0 : ∀ᶠ X in 𝓝 centres, 0 < frame X 0 0 :=
    hc0.eventually (eventually_gt_nhds (by simp [frame_centres]))
  have h1 : ∀ᶠ X in 𝓝 centres, 0 < afterSecond (frame X) 1 1 :=
    hc1.eventually (eventually_gt_nhds (by simp [frame_centres, afterSecond_one]))
  filter_upwards [good_open.mem_nhds centres_good, h0, h1] with X hX h0 h1
  exact pose_eq_planes hX _ _ _ (factor_of_positive (frame_orthogonal hX) (frame_det hX) h0 h1)

end QG.Scalar.Laboratory.LabTriangle.RotationPlanes
