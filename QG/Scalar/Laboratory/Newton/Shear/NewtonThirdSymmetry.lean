import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelRules
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Symmetry between the strong direction and a fixed Hessian slot. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- The strong direction can be exchanged with the first direction of the
tested Hessian. -/
theorem newton_third_variation_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x u v w : E) :
    fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z v w) x u =
      fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z u w) x v := by
  let g : E → ℝ := fun z => fderiv ℝ f z w
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hg : ContDiff ℝ ∞ g := (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp hd
  have hVariation (a : E) :
      (fun z => fderiv ℝ (fderiv ℝ f) z a w) = fun z => fderiv ℝ g z a :=
    funext fun z => (newton_variation_fderiv hf z a w).symm
  rw [hVariation v, hVariation u, newton_variation_fderiv hg x u v,
    newton_variation_fderiv hg x v u]
  exact (contDiff_infty.mp hg 2).contDiffAt.isSymmSndFDerivAt (by norm_num) u v

end QG.Scalar.Laboratory
