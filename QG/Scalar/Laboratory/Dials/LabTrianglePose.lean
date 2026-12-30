import QG.Scalar.Laboratory.Dials.LabTriangleShape
import QG.Boson.Boost.Geometry
import Mathlib.LinearAlgebra.CrossProduct

/-! The right-handed spatial frame and its rest-fixing Lorentz lift. -/

noncomputable section
open Filter Set Matrix
open scoped Topology InnerProductSpace Classical
namespace QG.Scalar.Laboratory.LabTriangle

open QG.ScalarModel QG.ScalarModel.Lab QG.Boson

def third (X : Forty) : Space3 := WithLp.toLp 2 ((first X).ofLp ⨯₃ (second X).ofLp)

/-- Columns carry the images of the three installed spatial coordinate axes. -/
def frameAxis (X : Forty) : Axis → Space3 := ![first X, second X, third X]

def frame (X : Forty) : Mat3 := (of (fun j => (frameAxis X j).ofLp)).transpose

private theorem inner_eq_dot (u v : Space3) : ⟪u,v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem first_dot_self {X : Forty} (h : X ∈ good) :
    (first X).ofLp ⬝ᵥ (first X).ofLp = 1 := by
  rw [← inner_eq_dot, real_inner_self_eq_norm_sq, first_norm h, one_pow]

private theorem second_dot_self {X : Forty} (h : X ∈ good) :
    (second X).ofLp ⬝ᵥ (second X).ofLp = 1 := by
  rw [← inner_eq_dot, real_inner_self_eq_norm_sq, second_norm h, one_pow]

private theorem first_dot_second {X : Forty} (h : X ∈ good) :
    (first X).ofLp ⬝ᵥ (second X).ofLp = 0 := by
  rw [← inner_eq_dot, first_inner_second h]

private theorem second_dot_first {X : Forty} (h : X ∈ good) :
    (second X).ofLp ⬝ᵥ (first X).ofLp = 0 := by
  rw [dotProduct_comm, first_dot_second h]

private theorem third_dot_self {X : Forty} (h : X ∈ good) :
    (third X).ofLp ⬝ᵥ (third X).ofLp = 1 := by
  change _ ⨯₃ _ ⬝ᵥ _ ⨯₃ _ = 1
  rw [cross_dot_cross, first_dot_self h, second_dot_self h,
    first_dot_second h, second_dot_first h]
  norm_num

theorem frame_orthogonal {X : Forty} (h : X ∈ good) : (frame X)ᵀ * frame X = 1 := by
  ext i j
  change (frameAxis X i).ofLp ⬝ᵥ (frameAxis X j).ofLp = (1 : Mat3) i j
  fin_cases i <;> fin_cases j <;>
    simp only [frameAxis, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two,
      one_apply, Fin.reduceFinMk, Fin.zero_eta, Fin.reduceEq, ite_true, ite_false,
      first_dot_self h, second_dot_self h, first_dot_second h, second_dot_first h]
  · exact dot_self_cross _ _
  · exact dot_cross_self _ _
  · rw [dotProduct_comm]; exact dot_self_cross _ _
  · rw [dotProduct_comm]; exact dot_cross_self _ _
  · exact third_dot_self h

theorem frame_det {X : Forty} (h : X ∈ good) : (frame X).det = 1 := by
  rw [frame, det_transpose]
  change (Matrix.det ![(first X).ofLp, (second X).ofLp, (third X).ofLp]) = 1
  rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
  exact third_dot_self h

theorem frame_axis (X : Forty) (j : Axis) :
    (frame X).toEuclideanLin (axis j) = frameAxis X j := by
  apply (WithLp.ofLp_injective 2)
  change (frame X).mulVec (Pi.single j 1) = (frameAxis X j).ofLp
  rw [Matrix.mulVec_single_one]
  rfl

private def spatial (X : Forty) (h : X ∈ good) : Space3 ≃ₗ[ℝ] Space3 :=
  LinearEquiv.ofLinearMap (frame X).toEuclideanLin (frame X)ᵀ.toEuclideanLin
    (by rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.mpr (frame_orthogonal h), Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul_same, frame_orthogonal h, Matrix.toLpLin_one])

private theorem spatial_inner (X : Forty) (h : X ∈ good) (p q : Space3) :
    ⟪spatial X h p, spatial X h q⟫_ℝ = ⟪p,q⟫_ℝ := by
  have he : (frame X).toEuclideanLin.adjoint = (frame X)ᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  change ⟪(frame X).toEuclideanLin p, (frame X).toEuclideanLin q⟫_ℝ = _
  rw [← LinearMap.adjoint_inner_right, he]
  change ⟪p, ((frame X)ᵀ.toEuclideanLin.comp (frame X).toEuclideanLin) q⟫_ℝ = _
  rw [← Matrix.toLpLin_mul_same, frame_orthogonal h, Matrix.toLpLin_one, LinearMap.id_apply]

private def restFrame (X : Forty) (h : X ∈ good) : Lorentz where
  L := (LinearEquiv.refl ℝ ℝ).prodCongr (spatial X h)
  metric p q := by
    change -p.1 * q.1 + ⟪spatial X h p.2, spatial X h q.2⟫_ℝ = _
    rw [spatial_inner]
    rfl
  proper := by
    change LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (frame X).toEuclideanLin) = 1
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, frame_det h]
  future := one_pos

/-- The actual labelled-edge pose wherever the two edges span a plane. -/
def pose (X : Forty) : Lorentz :=
  if h : X ∈ good then restFrame X h else identityBoost

theorem pose_on_good {X : Forty} (h : X ∈ good) (p : Four) :
    (pose X).L p = (p.1, (frame X).toEuclideanLin p.2) := by
  rw [pose, dite_eq_left h]
  rfl

theorem pose_stationary (X : Forty) : (pose X).L (1,0) = (1,0) := by
  by_cases h : X ∈ good
  · rw [pose_on_good h]
    simp
  · rw [pose, dite_eq_right h]
    rfl

theorem pose_axes {X : Forty} (h : X ∈ good) (j : Axis) :
    (pose X).L (0,axis j) = (0,frameAxis X j) := by
  rw [pose_on_good h]
  exact Prod.ext rfl (frame_axis X j)

/-- The installed lab triangle with a smooth cutoff in its Gram data. -/
def triangle : Triangle where
  ζ := cutoff
  smooth := ⟨cutoff_smooth, cutoff_mem⟩
  cutoff := ⟨cutoff_one_near, ⟨1/4, by norm_num, 4, fun _ => cutoff_zero _⟩⟩
  pose := pose
  stationary := pose_stationary
  axes X h := ⟨pose_axes h 0, pose_axes h 1⟩

end QG.Scalar.Laboratory.LabTriangle
