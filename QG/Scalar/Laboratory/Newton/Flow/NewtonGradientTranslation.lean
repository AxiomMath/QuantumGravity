import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseTranslation
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair

/-! Translation equivariance of the represented physical gradient. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private trialWeakPhasePair_left_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

/-- An invariant scalar with a represented first variation has a
translation-equivariant physical gradient. -/
theorem newton_gradient_translate {f : E → ℝ} (hf : NewtonKernelPair f)
    (hInvariant : ∀ (b : Space3) (z : E), f (newtonTranslate b z) = f z)
    (b : Space3) (z : E) :
    newtonGradient f (newtonTranslate b z) = newtonTranslate b (newtonGradient f z) := by
  have hd := (hf (newtonTranslate b z)).comp z (newtonTranslate b).hasFDerivAt
  have he : f ∘ newtonTranslate b = f := funext (hInvariant b)
  rw [he] at hd
  apply trialWeakPhasePair_left_injective
  intro v
  have hInv : newtonTranslate b (newtonTranslate (-b) v) = v := by
    simpa only [neg_neg] using newtonTranslate_neg_apply (-b) v
  have hPair := DFunLike.congr_fun (hd.unique (hf z)) (newtonTranslate (-b) v)
  change trialWeakPhasePair (newtonGradient f (newtonTranslate b z))
      (newtonTranslate b (newtonTranslate (-b) v)) =
    trialWeakPhasePair (newtonGradient f z) (newtonTranslate (-b) v) at hPair
  rw [hInv] at hPair
  have hPreserved := newton_weak_pair_translate b (newtonGradient f z) (newtonTranslate (-b) v)
  rw [hInv] at hPreserved
  exact hPair.trans hPreserved.symm

end QG.Scalar.Laboratory
