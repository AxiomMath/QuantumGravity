import QG.Geometry.Constraints.FieldSpaces
import QG.Geometry.Constraints.MatrixCalc

/-! Spatial translations, orthogonal changes of axes and positive
dilations at the initial end. The argument transforms by the inverse
linear map, components by the forward orthogonal map. -/

noncomputable section
open Matrix MeasureTheory
open scoped RealInnerProductSpace
namespace QG.Geometry
open ScalarModel

structure SpatialSimilarity where
  rotation : Space3 ≃ₗᵢ[ℝ] Space3
  length : ℝ
  positive : 0 < length
  offset : Space3

namespace SpatialSimilarity
variable (T : SpatialSimilarity)

def linear : Space3 ≃L[ℝ] Space3 where
  toFun x := T.length⁻¹ • T.rotation.symm x
  invFun y := T.rotation (T.length • y)
  left_inv x := by dsimp only; rw [smul_inv_smul₀ T.positive.ne', LinearIsometryEquiv.apply_symm_apply]
  right_inv y := by dsimp only; rw [LinearIsometryEquiv.symm_apply_apply, inv_smul_smul₀ T.positive.ne']
  map_add' _ _ := by rw [map_add, smul_add]
  map_smul' _ _ := by rw [map_smul, smul_comm]; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def point (x : Space3) : Space3 := T.linear x + T.offset

def R : Mat3 := Matrix.of fun i a => T.rotation (axis a) i

def vec (v : Axis → ℝ) : Axis → ℝ := T.R *ᵥ v

def mat (A : Mat3) : Mat3 := T.R * A * T.Rᵀ

def conn (Γ : Axis → Axis → Axis → ℝ) (i j k : Axis) : ℝ :=
  ∑ a, T.R i a * T.mat (Matrix.of (Γ a)) j k

def metric (h : Metric3) : Metric3 := fun x => T.mat (h (T.point x))

def vector (v : Vector3) : Vector3 := fun i x => T.vec (fun a => v a (T.point x)) i

def potentials (p : Potentials) : Potentials := ⟨p.u ∘ T.point, T.vector p.Y⟩

def data (z : Fields) : Fields where
  q i j x := T.mat (Matrix.of fun a b => z.q a b (T.point x)) i j
  phi := z.phi ∘ T.point
  p i j x := T.length⁻¹ * T.mat (Matrix.of fun a b => z.p a b (T.point x)) i j
  pi x := T.length⁻¹ * z.pi (T.point x)

theorem rotation_vec (v : Space3) (i : Axis) : T.rotation v i = T.vec v i := by
  let p : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have he := congrArg (fun w => p (T.rotation w)) (axis_sum v)
  dsimp only at he
  rw [map_sum, map_sum] at he
  change p (T.rotation v) = _
  rw [← he]
  simp only [map_smul, smul_eq_mul, vec, Matrix.mulVec, dotProduct, R, Matrix.of_apply, mul_comm]
  rfl

theorem symm_axis (i j : Axis) : T.rotation.symm (axis i) j = T.R i j := by
  have he := T.rotation.inner_map_map (T.rotation.symm (axis i)) (axis j)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  simpa only [R, Matrix.of_apply, axis, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul] using he.symm

theorem ortho : T.Rᵀ * T.R = 1 := by
  ext i j
  have he := T.rotation.inner_map_map (axis i) (axis j)
  rw [PiLp.inner_apply] at he
  simpa only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Real.inner_apply, axis, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
    PiLp.single_apply, Matrix.one_apply, eq_comm (a := j) (b := i)] using he

theorem ortho' : T.R * T.Rᵀ = 1 := mul_eq_one_comm.mp T.ortho

theorem partial_pull {f : Function3} {x : Space3} (h : DifferentiableAt ℝ f (T.point x))
    (i : Axis) : partialD (f ∘ T.point) i x =
      T.length⁻¹ * T.vec (fun j => partialD f j (T.point x)) i := by
  have hp : HasFDerivAt T.point T.linear.toContinuousLinearMap x :=
    T.linear.hasFDerivAt.add_const _
  have hd := h.hasFDerivAt.comp x hp
  rw [partialD, hd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (T.point x) (T.length⁻¹ • T.rotation.symm (axis i)) = _
  rw [map_smul, smul_eq_mul, ← axis_sum (T.rotation.symm (axis i)), map_sum]
  simp only [map_smul, smul_eq_mul, symm_axis, partialD, vec, Matrix.mulVec, dotProduct]

theorem integral_pull (f : Function3) :
    (∫ x, f (T.point x)) = T.length^3 * ∫ x, f x := by
  let g := fun y : Space3 => f (T.length⁻¹ • y + T.offset)
  have hr := T.rotation.symm.measurePreserving.integral_comp
    T.rotation.symm.toHomeomorph.measurableEmbedding g
  have hd := (volume : Measure Space3).integral_comp_inv_smul_of_nonneg
    (fun y => f (y + T.offset)) T.positive.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul, integral_add_right_eq_self] at hd
  exact hr.trans hd

end SpatialSimilarity
end QG.Geometry
