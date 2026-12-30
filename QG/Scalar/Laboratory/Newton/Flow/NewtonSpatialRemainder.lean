import QG.Scalar.Laboratory.Newton.Flow.NewtonSpatialChain
import QG.Scalar.Geometry.Flow.SpatialPartitions

/-! Removing the single-block term from the free-phase spatial chain rule. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

/-- The spatial derivative minus the linearization on the top-order
spatial word is exactly the sum over partitions with several blocks. -/
theorem newton_gradient_spatial_remainder {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b z, f (newtonTranslate b z) = f z)
    {y : Amp} (hy : SmoothEnergy y) {n : ℕ} (hn : 0 < n) (a : Fin n → Axis) :
    let x := trialStrongPoint (hy 2)
    iteratedFDeriv ℝ n (fun b => newtonTranslate b (newtonGradient f x)) 0 (axis ∘ a) -
      fderiv ℝ (newtonGradient f) x (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1) =
      ∑ p ∈ Finset.univ.erase (singleBlock hn), iteratedFDeriv ℝ p.length (newtonGradient f) x
        (fun i => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1) := by
  let x := trialStrongPoint (hy 2)
  let term (p : OrderedFinpartition n) : E :=
    iteratedFDeriv ℝ p.length (newtonGradient f) x
      (fun i => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1)
  have hSingle : term (singleBlock hn) = fderiv ℝ (newtonGradient f) x
      (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1) := by
    change iteratedFDeriv ℝ 1 (newtonGradient f) x
      (fun _ : Fin 1 => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1) = _
    rw [iteratedFDeriv_one_apply]
  have hChain :
      iteratedFDeriv ℝ n (fun b => newtonTranslate b (newtonGradient f x)) 0 (axis ∘ a) =
        ∑ p, term p :=
    newton_gradient_spatial_chain hf hSmooth hInvariant hy a
  change _ - _ = ∑ p ∈ Finset.univ.erase (singleBlock hn), term p
  rw [sub_eq_iff_eq_add, ← hSingle, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  exact hChain

end QG.Scalar.Laboratory
