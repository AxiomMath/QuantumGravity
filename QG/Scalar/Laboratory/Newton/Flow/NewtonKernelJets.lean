import QG.Scalar.Laboratory.Newton.Flow.NewtonGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonJets

/-! Strong derivatives of a scalar Hamiltonian, its physical gradient,
and its first two variations in the unweighted phase norm. -/

noncomputable section

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- The first and second variations are evaluated before taking their
strong derivatives. This keeps two testing directions in physical L². -/
structure NewtonKernelJets (k : ℕ) (x : E) (f : E → ℝ) (A B C : ℝ) : Prop where
  derivative : HasFDerivAt f (trialWeakPhasePair (newtonGradient f x)) x
  value : NewtonJets k x f A
  gradient : NewtonJets k x (newtonGradient f) B
  first : ∀ v, NewtonJets k x (fun z => fderiv ℝ f z v) (B * weakNorm v)
  second : ∀ v w, NewtonJets k x (fun z => fderiv ℝ (fderiv ℝ f) z v w)
    (C * weakNorm v * weakNorm w)
  nonneg : 0 ≤ C

theorem NewtonKernelJets.mono {k : ℕ} {x : E} {f : E → ℝ} {A B C A' B' C' : ℝ}
    (h : NewtonKernelJets k x f A B C) (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    NewtonKernelJets k x f A' B' C' :=
  ⟨h.derivative, h.value.mono hA, h.gradient.mono hB, fun v =>
    (h.first v).mono (mul_le_mul_of_nonneg_right hB (weakNorm_nonneg v)), fun v w =>
    (h.second v w).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (weakNorm_nonneg v)) (weakNorm_nonneg w)), h.nonneg.trans hC⟩

end QG.Scalar.Laboratory
