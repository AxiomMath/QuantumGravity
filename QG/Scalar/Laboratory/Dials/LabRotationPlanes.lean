import QG.Scalar.Laboratory.Dials.LabTriangleCalibration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Three fixed coordinate-plane rotations and their literal Lorentz lifts. -/

noncomputable section
open Matrix
open scoped Topology InnerProductSpace
namespace QG.Scalar.Laboratory.LabTriangle.RotationPlanes

open QG.ScalarModel QG.Boson

/-- In order, the planes are the coordinate pairs (0,1), (0,2) and (1,2). -/
def planeMatrix (i : Axis) (t : ℝ) : Mat3 :=
  ![!![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1],
    !![Real.cos t, 0, -Real.sin t; 0, 1, 0; Real.sin t, 0, Real.cos t],
    !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]] i

theorem planeMatrix_zero (i : Axis) : planeMatrix i 0 = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [planeMatrix, Matrix.one_apply]

theorem planeMatrix_add (i : Axis) (s t : ℝ) :
    planeMatrix i (s + t) = planeMatrix i s * planeMatrix i t := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [planeMatrix, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add,
      Real.sin_add] <;> ring

private theorem planeMatrix_transpose (i : Axis) (s : ℝ) :
    (planeMatrix i s)ᵀ = planeMatrix i (-s) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [planeMatrix, Matrix.transpose_apply, Real.cos_neg, Real.sin_neg]

theorem planeMatrix_inverse (i : Axis) (s : ℝ) :
    planeMatrix i s * planeMatrix i (-s) = 1 := by
  rw [← planeMatrix_add, add_neg_cancel, planeMatrix_zero]

theorem planeMatrix_orthogonal (i : Axis) (s : ℝ) :
    (planeMatrix i s)ᵀ * planeMatrix i s = 1 := by
  rw [planeMatrix_transpose, ← planeMatrix_add, neg_add_cancel, planeMatrix_zero]

theorem planeMatrix_det (i : Axis) (s : ℝ) : (planeMatrix i s).det = 1 := by
  fin_cases i <;> rw [Matrix.det_fin_three] <;>
    norm_num [planeMatrix] <;> nlinarith [Real.sin_sq_add_cos_sq s]

private def spatial (g : Mat3) (hg : gᵀ * g = 1) : Space3 ≃ₗ[ℝ] Space3 :=
  LinearEquiv.ofLinearMap g.toEuclideanLin gᵀ.toEuclideanLin
    (by rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.mpr hg, Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul_same, hg, Matrix.toLpLin_one])

private theorem spatial_inner (g : Mat3) (hg : gᵀ * g = 1) (p q : Space3) :
    ⟪spatial g hg p, spatial g hg q⟫_ℝ = ⟪p,q⟫_ℝ := by
  have he : g.toEuclideanLin.adjoint = gᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  change ⟪g.toEuclideanLin p, g.toEuclideanLin q⟫_ℝ = _
  rw [← LinearMap.adjoint_inner_right, he]
  change ⟪p, (gᵀ.toEuclideanLin.comp g.toEuclideanLin) q⟫_ℝ = _
  rw [← Matrix.toLpLin_mul_same, hg, Matrix.toLpLin_one, LinearMap.id_apply]

private def restLift (g : Mat3) (hO : gᵀ * g = 1) (hd : g.det = 1) : Lorentz where
  L := (LinearEquiv.refl ℝ ℝ).prodCongr (spatial g hO)
  metric p q := by
    change -p.1 * q.1 + ⟪spatial g hO p.2, spatial g hO q.2⟫_ℝ = _
    rw [spatial_inner]
    rfl
  proper := by
    change LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap g.toEuclideanLin) = 1
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hd]
  future := one_pos

def planePose (i : Axis) (t : ℝ) : Lorentz :=
  restLift (planeMatrix i t) (planeMatrix_orthogonal i t) (planeMatrix_det i t)

theorem planePose_apply (i : Axis) (t : ℝ) (p : Four) :
    (planePose i t).L p = (p.1, (planeMatrix i t).toEuclideanLin p.2) := rfl

private theorem lorentz_ext {A B : Lorentz} (h : A.L = B.L) : A = B := by
  rcases A with ⟨L, _, _, _⟩
  rcases B with ⟨M, _, _, _⟩
  cases h
  rfl

theorem planePose_add (i : Axis) (s t : ℝ) :
    planePose i (s + t) = composeBoost (planePose i s) (planePose i t) := by
  apply lorentz_ext
  apply LinearEquiv.ext
  intro p
  change (planePose i (s + t)).L p = (planePose i s).L ((planePose i t).L p)
  simp only [planePose_apply, planeMatrix_add]
  rw [Matrix.toLpLin_mul_same]
  rfl

private theorem planeMatrix_entry_differentiable (i a b : Axis) :
    Differentiable ℝ (fun t => planeMatrix i t a b) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [planeMatrix]

theorem planeMatrix_differentiable (i : Axis) : Differentiable ℝ (planeMatrix i) := by
  exact differentiable_pi.mpr fun a => differentiable_pi.mpr fun b =>
    planeMatrix_entry_differentiable i a b

theorem planePose_continuous (i : Axis) : Continuous (boostMatrix ∘ planePose i) := by
  let spatialBlock : Mat3 →ₗ[ℝ] (Four →L[ℝ] Four) := {
    toFun g := ((0 : ℝ →ₗ[ℝ] ℝ).prodMap g.toEuclideanLin).toContinuousLinearMap
    map_add' g h := by
      apply ContinuousLinearMap.ext
      intro p
      simp [map_add, Prod.mk_add_mk]
    map_smul' a g := by
      apply ContinuousLinearMap.ext
      intro p
      simp [map_smul, Prod.smul_mk] }
  let timeBlock : Four →L[ℝ] Four :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (0 : Space3 →ₗ[ℝ] Space3)).toContinuousLinearMap
  have h : Continuous (fun t => timeBlock + spatialBlock (planeMatrix i t)) :=
    continuous_const.add
      (spatialBlock.continuous_of_finiteDimensional.comp (planeMatrix_differentiable i).continuous)
  convert h using 1
  funext t
  apply ContinuousLinearMap.ext
  intro p
  change (planePose i t).L p = _
  rw [planePose_apply]
  change (p.1, (planeMatrix i t).toEuclideanLin p.2) =
    (p.1 + 0, 0 + (planeMatrix i t).toEuclideanLin p.2)
  rw [add_zero, zero_add]

theorem pose_eq_planes {X : Lab.Forty} (hX : X ∈ good) (a b d : ℝ)
    (h : frame X = planeMatrix 0 a * (planeMatrix 1 b * planeMatrix 2 d)) :
    triangle.pose X = composeBoost (planePose 0 a) (composeBoost (planePose 1 b) (planePose 2 d)) := by
  apply lorentz_ext
  apply LinearEquiv.ext
  intro p
  change (pose X).L p = (planePose 0 a).L ((planePose 1 b).L ((planePose 2 d).L p))
  rw [pose_on_good hX, h]
  simp only [planePose_apply]
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rfl

end QG.Scalar.Laboratory.LabTriangle.RotationPlanes
