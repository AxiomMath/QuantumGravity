import QG.Scalar.Laboratory.Newton.Flow.NewtonGradient
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Algebraic rules for globally representable physical first variations. -/

noncomputable section

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- Every strong derivative is represented by pairing with a physical gradient. -/
def NewtonKernelPair (f : E → ℝ) : Prop :=
  ∀ x, HasFDerivAt f (trialWeakPhasePair (newtonGradient f x)) x

namespace NewtonKernelPair

variable {f g : E → ℝ}

theorem of_exists (h : ∀ x, ∃ v, HasFDerivAt f (trialWeakPhasePair v) x) :
    NewtonKernelPair f := by
  intro x
  obtain ⟨v, hv⟩ := h x
  rwa [newton_gradient_eq hv]

theorem add (hf : NewtonKernelPair f) (hg : NewtonKernelPair g) :
    NewtonKernelPair (fun x => f x + g x) := by
  apply of_exists
  intro x
  refine ⟨newtonGradient f x + newtonGradient g x, ?_⟩
  rw [map_add]
  exact (hf x).fun_add (hg x)

theorem sub (hf : NewtonKernelPair f) (hg : NewtonKernelPair g) :
    NewtonKernelPair (fun x => f x - g x) := by
  apply of_exists
  intro x
  refine ⟨newtonGradient f x - newtonGradient g x, ?_⟩
  rw [map_sub]
  exact (hf x).fun_sub (hg x)

theorem const_mul (hf : NewtonKernelPair f) (a : ℝ) :
    NewtonKernelPair (fun x => a * f x) := by
  apply of_exists
  intro x
  refine ⟨a • newtonGradient f x, ?_⟩
  rw [map_smul]
  exact (hf x).const_mul a

theorem mul (hf : NewtonKernelPair f) (hg : NewtonKernelPair g) :
    NewtonKernelPair (fun x => f x * g x) := by
  apply of_exists
  intro x
  refine ⟨f x • newtonGradient g x + g x • newtonGradient f x, ?_⟩
  rw [map_add, map_smul, map_smul]
  exact (hf x).fun_mul (hg x)

theorem comp (hf : NewtonKernelPair f) {p : ℝ → ℝ} (hp : Differentiable ℝ p) :
    NewtonKernelPair (p ∘ f) := by
  apply of_exists
  intro x
  refine ⟨deriv p (f x) • newtonGradient f x, ?_⟩
  rw [map_smul]
  exact (hp (f x)).hasDerivAt.comp_hasFDerivAt x (hf x)

end NewtonKernelPair

end QG.Scalar.Laboratory
