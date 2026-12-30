import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelRules

/-! The product rule for physical gradients and strong jets in the weak slots. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open Geometry.Dirichlet Scattering
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev Phase := ↥freeSpace

/-- The algebraic physical gradient obeys Leibniz on the whole strong space. -/
theorem newton_gradient_mul {f g : Phase → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    newtonGradient (fun z => f z * g z) =
      fun z => f z • newtonGradient g z + g z • newtonGradient f z := by
  funext z
  simp only [newtonGradient, fderiv_fun_mul (hf z) (hg z), map_add, map_smul]

private theorem product_first {f g : Phase → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : Phase) :
    (fun z => fderiv ℝ (fun y => f y * g y) z v) =
      fun z => f z * fderiv ℝ g z v + g z * fderiv ℝ f z v := by
  funext z
  rw [fderiv_fun_mul (hf z) (hg z)]
  rfl

private theorem product_second {f g : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v w : Phase) :
    (fun z => fderiv ℝ (fderiv ℝ (fun y => f y * g y)) z v w) =
      fun z => (f z * fderiv ℝ (fderiv ℝ g) z v w + g z * fderiv ℝ (fderiv ℝ f) z v w) +
        (fderiv ℝ f z v * fderiv ℝ g z w + fderiv ℝ g z v * fderiv ℝ f z w) := by
  have hfd := hf.differentiable (by simp)
  have hgd := hg.differentiable (by simp)
  funext z
  rw [← newton_variation_fderiv (hf.mul hg) z v w, product_first hfd hgd w]
  have hDf := newton_variation_hasFDerivAt hf z w
  have hDg := newton_variation_hasFDerivAt hg z w
  rw [(((hfd z).hasFDerivAt.fun_mul hDg).fun_add ((hgd z).hasFDerivAt.fun_mul hDf)).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

/-- Strong jets of a product, including both weak testing slots. -/
theorem NewtonKernelJets.mul {k : ℕ} {x : Phase} {f g : Phase → ℝ}
    {A B C D E F : ℝ} (hf : NewtonKernelJets k x f A B C) (hg : NewtonKernelJets k x g D E F) :
    NewtonKernelJets k x (fun z => f z * g z)
      ((2:ℝ)^k*A*D) ((2:ℝ)^k*(A*E+D*B)) ((2:ℝ)^k*(A*F+D*C+2*B*E)) := by
  have hfd := hf.value.smooth.differentiable (by simp)
  have hgd := hg.value.smooth.differentiable (by simp)
  refine ⟨?_, hf.value.mul hg.value, ?_, ?_, ?_, ?_⟩
  · rw [newton_gradient_mul hfd hgd]
    simp only [map_add, map_smul]
    exact hf.derivative.fun_mul hg.derivative
  · rw [newton_gradient_mul hfd hgd]
    convert (hf.value.smul hg.gradient).add (hg.value.smul hf.gradient) using 1
    ring
  · intro v
    rw [product_first hfd hgd v]
    convert (hf.value.mul (hg.first v)).add (hg.value.mul (hf.first v)) using 1
    ring
  · intro v w
    rw [product_second hf.value.smooth hg.value.smooth v w]
    convert ((hf.value.mul (hg.second v w)).add (hg.value.mul (hf.second v w))).add
      (((hf.first v).mul (hg.first w)).add ((hg.first v).mul (hf.first w))) using 1
    ring
  · have hA := hf.value.nonneg
    have hB := hf.gradient.nonneg
    have hC := hf.nonneg
    have hD := hg.value.nonneg
    have hE := hg.gradient.nonneg
    have hF := hg.nonneg
    positivity

end QG.Scalar.Laboratory
