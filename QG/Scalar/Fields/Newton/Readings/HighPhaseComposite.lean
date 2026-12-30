import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Physical gradients of compositions through finitely many phase scalars. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Fields

open Geometry.Dirichlet Scattering QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : ι → E → ℝ} {g : (ι → ℝ) → ℝ}

/-- The derivative of the outer scalar function weights the physical
gradients of the inner scalars by their coordinate partial derivatives. -/
theorem high_phase_composite (hf : ∀ i, NewtonKernelPair (f i)) (hg : Differentiable ℝ g) :
    NewtonKernelPair (fun z => g (fun i => f i z)) ∧
      ∀ z, newtonGradient (fun x => g (fun i => f i x)) z =
        ∑ i, fderiv ℝ g (fun j => f j z) (Pi.single i 1) • newtonGradient (f i) z := by
  have hPair (z : E) :
      HasFDerivAt (fun x => g (fun i => f i x))
        (trialWeakPhasePair
          (∑ i, fderiv ℝ g (fun j => f j z) (Pi.single i 1) • newtonGradient (f i) z)) z := by
    let A : E →L[ℝ] (ι → ℝ) :=
      ContinuousLinearMap.pi fun i => trialWeakPhasePair (newtonGradient (f i) z)
    let B := fderiv ℝ g (fun i => f i z)
    have hA : HasFDerivAt (fun x i => f i x) A z := hasFDerivAt_pi.mpr (fun i => hf i z)
    have hB := (hg (fun i => f i z)).hasFDerivAt.comp z hA
    have hMap : B.comp A =
        trialWeakPhasePair (∑ i, B (Pi.single i 1) • newtonGradient (f i) z) := by
      ext v : 1
      calc
        (B.comp A) v = B (A v) := rfl
        _ = ∑ i, A v i • B (Pi.single i 1) := by
          conv_lhs => rw [pi_eq_sum_univ' (A v)]
          simp only [map_sum, map_smul]
        _ = _ := by
          simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hMap]
    exact hB
  exact ⟨fun z => by rw [newton_gradient_eq (hPair z)]; exact hPair z,
    fun z => newton_gradient_eq (hPair z)⟩

/-- The finite composition has a smooth physical gradient if its outer
function, inner scalars, and inner physical gradients are smooth. -/
theorem high_phase_composite_gradient_smooth
    (hf : ∀ i, NewtonKernelPair (f i)) (hg : ContDiff ℝ ∞ g)
    (hfSmooth : ∀ i, ContDiff ℝ ∞ (f i))
    (hGradSmooth : ∀ i, ContDiff ℝ ∞ (newtonGradient (f i))) :
    ContDiff ℝ ∞ (newtonGradient (fun z => g (fun i => f i z))) := by
  have hGradient := (high_phase_composite hf (hg.differentiable (by simp))).2
  rw [funext hGradient]
  have hCoordinates : ContDiff ℝ ∞ (fun z i => f i z) := contDiff_pi.mpr hfSmooth
  have hDerivative : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  refine ContDiff.sum fun i _ => ?_
  exact ((hDerivative.comp hCoordinates).clm_apply contDiff_const).smul (hGradSmooth i)

end QG.Scalar.Fields
