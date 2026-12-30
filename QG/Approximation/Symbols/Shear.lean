import QG.Approximation.Symbols.Jacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The derivative of a radial dilation with angular speed is a scalar times a shear. The angular derivative makes no contribution to the determinant. -/

noncomputable section
open Set Filter NormedSpace
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel

theorem det_shear (u : Space3) (f : Space3 →L[ℝ] ℝ) (hf : f u = 0) :
    (ContinuousLinearMap.id ℝ Space3 + f.smulRight u).det = 1 := by
  let b := Module.finBasis ℝ Space3
  let x := fun i => b.repr u i
  let y := fun i => f (b i)
  let A := (ContinuousLinearMap.id ℝ Space3 + f.smulRight u).toLinearMap
  have hm : LinearMap.toMatrix b b A =
      1 + Matrix.replicateCol Unit x * Matrix.replicateRow Unit y := by
    ext i j
    simp [A,x,y,LinearMap.toMatrix_apply,Matrix.mul_apply,Matrix.one_apply,
      Finsupp.single_apply,eq_comm,mul_comm]
  have hd : y ⬝ᵥ x = 0 := by
    have hs := congrArg f (b.sum_repr u)
    simp only [map_sum,map_smul,smul_eq_mul,hf] at hs
    rw [dotProduct_comm]
    exact hs
  change LinearMap.det A = 1
  rw [← LinearMap.det_toMatrix b,hm,Matrix.det_one_add_replicateCol_mul_replicateRow,hd,add_zero]

theorem angular_derivative {a : Space3 → ℝ} {x : Space3} (ha : DifferentiableAt ℝ a x)
    (h : ∀ t : ℝ, 0 < t → a (t • x) = a x) :
    fderiv ℝ a x x = 0 := by
  have hr : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hd := ha.hasFDerivAt.comp_hasDerivAt_of_eq 1 hr (one_smul ℝ x).symm
  exact hd.unique ((hasDerivAt_const 1 (a x)).congr_of_eventuallyEq
    ((eventually_gt_nhds zero_lt_one).mono fun t ht => h t ht))

theorem radial_det {a : Space3 → ℝ} {F : Space3 → Space3} {x : Space3}
    (ha : DifferentiableAt ℝ a x) (hp : 0 < a x)
    (h : ∀ t : ℝ, 0 < t → a (t • x) = a x)
    (he : F =ᶠ[𝓝 x] (fun y => a y • y)) :
    (fderiv ℝ F x).det = a x ^ 3 := by
  let f := (a x)⁻¹ • fderiv ℝ a x
  have hf : f x = 0 := by simp only [f,smul_apply,angular_derivative ha h,smul_zero]
  have hd : fderiv ℝ F x = a x • (ContinuousLinearMap.id ℝ Space3 + f.smulRight x) := by
    rw [((ha.hasFDerivAt.smul (hasFDerivAt_id x)).congr_of_eventuallyEq he).fderiv]
    ext y : 1
    simp only [f,add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_add,smul_assoc,smul_inv_smul₀ hp.ne']
    simp
  rw [hd]
  change LinearMap.det (a x • (ContinuousLinearMap.id ℝ Space3 + f.smulRight x).toLinearMap) = _
  rw [LinearMap.det_smul,finrank_euclideanSpace_fin]
  exact (congrArg (a x ^ 3 * ·) (det_shear x f hf)).trans (mul_one _)

end QG.Approximation
