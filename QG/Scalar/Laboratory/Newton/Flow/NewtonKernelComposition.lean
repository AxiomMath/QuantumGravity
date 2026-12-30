import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelRules
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The scalar chain rule for physical gradients and strong jets in the weak slots. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open Geometry.Dirichlet Scattering
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev Phase := ↥freeSpace

/-- The algebraic physical gradient obeys the scalar chain rule on the whole
strong space. -/
theorem newton_gradient_comp {p : ℝ → ℝ} {f : Phase → ℝ}
    (hp : Differentiable ℝ p) (hf : Differentiable ℝ f) :
    newtonGradient (p ∘ f) = fun z => deriv p (f z) • newtonGradient f z := by
  funext z
  have h := ((hp (f z)).hasDerivAt.comp_hasFDerivAt z (hf z).hasFDerivAt).fderiv
  simp only [newtonGradient, h, map_smul]

private theorem composition_first {p : ℝ → ℝ} {f : Phase → ℝ}
    (hp : Differentiable ℝ p) (hf : Differentiable ℝ f) (v : Phase) :
    (fun z => fderiv ℝ (p ∘ f) z v) =
      fun z => (deriv p ∘ f) z * fderiv ℝ f z v := by
  funext z
  rw [((hp (f z)).hasDerivAt.comp_hasFDerivAt z (hf z).hasFDerivAt).fderiv]
  rfl

private theorem composition_second {p : ℝ → ℝ} {f : Phase → ℝ}
    (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f) (v w : Phase) :
    (fun z => fderiv ℝ (fderiv ℝ (p ∘ f)) z v w) =
      fun z => (deriv p ∘ f) z * fderiv ℝ (fderiv ℝ f) z v w +
        (deriv (deriv p) ∘ f) z * (fderiv ℝ f z v * fderiv ℝ f z w) := by
  have hpd := hp.differentiable (by simp)
  have hfd := hf.differentiable (by simp)
  have hp₂ := (contDiff_infty.mp hp 2).differentiable_deriv_two
  funext z
  rw [← newton_variation_fderiv (hp.comp hf) z v w, composition_first hpd hfd w]
  have hOuter :=
    ((hp₂ (f z)).hasDerivAt.comp_hasFDerivAt z (hfd z).hasFDerivAt)
  have hInner := newton_variation_hasFDerivAt hf z w
  rw [(hOuter.fun_mul hInner).fderiv]
  simp only [Function.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

/-- Scalar composition preserves kernel jets with the outer jets measured
after composition with the inner function. -/
theorem NewtonKernelJets.comp {k : ℕ} {x : Phase} {f : Phase → ℝ} {A B C D E F : ℝ}
    (hf : NewtonKernelJets k x f A B C) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (h0 : NewtonJets k x (p ∘ f) D) (h1 : NewtonJets k x (deriv p ∘ f) E)
    (h2 : NewtonJets k x (deriv (deriv p) ∘ f) F) :
    NewtonKernelJets k x (p ∘ f) D ((2:ℝ)^k*E*B)
      ((2:ℝ)^k*(E*C+(2:ℝ)^k*F*B*B)) := by
  have hpd := hp.differentiable (by simp)
  have hfd := hf.value.smooth.differentiable (by simp)
  refine ⟨?_, h0, ?_, ?_, ?_, ?_⟩
  · rw [newton_gradient_comp hpd hfd, map_smul]
    exact (hpd (f x)).hasDerivAt.comp_hasFDerivAt x hf.derivative
  · rw [newton_gradient_comp hpd hfd]
    exact h1.smul hf.gradient
  · intro v
    rw [composition_first hpd hfd v]
    convert h1.mul (hf.first v) using 1
    ring
  · intro v w
    rw [composition_second hp hf.value.smooth v w]
    convert (h1.mul (hf.second v w)).add (h2.mul ((hf.first v).mul (hf.first w))) using 1
    ring
  · have hE := h1.nonneg
    have hF := h2.nonneg
    have hB := hf.gradient.nonneg
    have hC := hf.nonneg
    positivity

end QG.Scalar.Laboratory
