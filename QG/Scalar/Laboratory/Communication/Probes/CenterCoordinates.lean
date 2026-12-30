import QG.ScalarModel.ResolvedStress
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Bounding a centre derivative by its three coordinate slices. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3)

set_option autoImplicit false

/-- The next derivative is bounded by the sum of the current derivative
norms of the three coordinate directions. -/
theorem center_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space3 → E) (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : Space3) :
    ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤
      ∑ i : Fin 3, ‖iteratedFDeriv ℝ m
        (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x‖ := by
  let A := iteratedFDeriv ℝ m (fderiv ℝ f) x
  let B (i : Fin 3) := iteratedFDeriv ℝ m
    (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
  have hSmooth : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hNonneg : 0 ≤ ∑ i : Fin 3, ‖B i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (B i)
  rw [← norm_iteratedFDeriv_fderiv]
  change ‖A‖ ≤ ∑ i : Fin 3, ‖B i‖
  refine ContinuousMultilinearMap.opNorm_le_bound hNonneg fun v => ?_
  refine (A v).opNorm_le_bound (mul_nonneg hNonneg (by positivity)) fun w => ?_
  have hBasis : (∑ i : Fin 3, w i • EuclideanSpace.single i 1) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  have hEval (i : Fin 3) : B i v = A v (EuclideanSpace.single i 1) :=
    iteratedFDeriv_clm_apply_const_apply hSmooth le_rfl
  have hSum : A v w = ∑ i : Fin 3, w i • B i v := by
    conv_lhs => rw [← hBasis, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hEval]
  calc
    ‖A v w‖ = ‖∑ i : Fin 3, w i • B i v‖ := by rw [hSum]
    _ ≤ ∑ i : Fin 3, ‖w i • B i v‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ‖B i‖ * (∏ j, ‖v j‖) * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_comm ‖w i‖]
      exact mul_le_mul ((B i).le_opNorm v) (PiLp.norm_apply_le w i)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp only [← Finset.sum_mul]

end QG.Scalar.Measurements.Laboratory
