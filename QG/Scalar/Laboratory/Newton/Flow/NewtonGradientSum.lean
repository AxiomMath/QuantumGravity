import QG.Scalar.Laboratory.Newton.Flow.NewtonGradient
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Physical gradient of a finite sum of scalar Hamiltonians. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- Pointwise physical derivative representations add over any finite sum. -/
theorem newton_gradient_sum {I : Finset ℕ} {f : ℕ → E → ℝ} {x : E}
    (h : ∀ i ∈ I, HasFDerivAt (f i) (trialWeakPhasePair (newtonGradient (f i) x)) x) :
    HasFDerivAt (fun z => ∑ i ∈ I, f i z)
      (trialWeakPhasePair (newtonGradient (fun z => ∑ i ∈ I, f i z) x)) x ∧
      newtonGradient (fun z => ∑ i ∈ I, f i z) x = ∑ i ∈ I, newtonGradient (f i) x := by
  have hSum : HasFDerivAt (fun z => ∑ i ∈ I, f i z)
      (trialWeakPhasePair (∑ i ∈ I, newtonGradient (f i) x)) x := by
    rw [map_sum]
    exact HasFDerivAt.fun_sum h
  have hGradient := newton_gradient_eq hSum
  exact ⟨by rw [hGradient]; exact hSum, hGradient⟩

end QG.Scalar.Laboratory
