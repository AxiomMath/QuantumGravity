import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets

/-! Evaluation of the derivative of a first variation in a fixed direction. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- Fix the test direction of the first variation before differentiating it. -/
theorem newton_variation_hasFDerivAt (hf : ContDiff ℝ ∞ f) (x w : E) :
    HasFDerivAt (fun z => fderiv ℝ f z w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_infty.mp hf 2).fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
    ((h.differentiable (by norm_num) x).hasFDerivAt)

/-- The varying direction is the first slot in the second derivative. -/
theorem newton_variation_fderiv (hf : ContDiff ℝ ∞ f) (x v w : E) :
    fderiv ℝ (fun z => fderiv ℝ f z w) x v = fderiv ℝ (fderiv ℝ f) x v w :=
  DFunLike.congr_fun (newton_variation_hasFDerivAt hf x w).fderiv v

end QG.Scalar.Laboratory
