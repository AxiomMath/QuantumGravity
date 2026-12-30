import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The derivative of the instantaneous Hessian energy along strong curves. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet
open private weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

private local instance {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

/-- The base-point derivative acts on the Hessian with the two test
directions fixed. The two moving-slot terms agree by symmetry. -/
theorem newton_word_energy_hasDerivAt {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x w : ℝ → E} {t : ℝ} {v b : E} (hx : HasDerivAt x v t) (hw : HasDerivAt w b t) :
    HasDerivAt (fun s => trialWeakPhasePair (w s) (w s) +
        fderiv ℝ (fderiv ℝ f) (x s) (w s) (w s))
      (fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ f) z (w t) (w t)) (x t) v +
        2 * (trialWeakPhasePair (w t) b + fderiv ℝ (fderiv ℝ f) (x t) (w t) b)) t := by
  let H := fderiv ℝ (fderiv ℝ f)
  let dH := fderiv ℝ H (x t) v
  have hH : ContDiff ℝ ∞ H :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hHD := (hH.differentiable (by simp) (x t)).hasFDerivAt
  have hBase : HasDerivAt (fun s => H (x s)) dH t :=
    hHD.comp_hasDerivAt_of_eq t hx rfl
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (w t)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (w t))
  have hEval : HasFDerivAt (fun z => H z (w t) (w t)) (ev.comp (fderiv ℝ H (x t))) (x t) := by
    change HasFDerivAt (ev ∘ H) (ev.comp (fderiv ℝ H (x t))) (x t)
    exact ev.hasFDerivAt.comp (x t) hHD
  have hFixed : fderiv ℝ (fun z => H z (w t) (w t)) (x t) v = dH (w t) (w t) :=
    DFunLike.congr_fun hEval.fderiv v
  have hSymm : H (x t) b (w t) = H (x t) (w t) b :=
    (contDiff_infty.mp hf 2).contDiffAt.isSymmSndFDerivAt (by norm_num) b (w t)
  have hFree : HasDerivAt (fun s => trialWeakPhasePair (w s) (w s))
      (trialWeakPhasePair b (w t) + trialWeakPhasePair (w t) b) t :=
    (trialWeakPhasePair.hasFDerivAt.comp_hasDerivAt_of_eq t hw rfl).clm_apply hw
  change HasDerivAt (fun s => trialWeakPhasePair (w s) (w s) + H (x s) (w s) (w s))
    (fderiv ℝ (fun z => H z (w t) (w t)) (x t) v +
      2 * (trialWeakPhasePair (w t) b + H (x t) (w t) b)) t
  refine (hFree.add ((hBase.clm_apply hw).clm_apply hw)).congr_deriv ?_
  rw [hFixed, weakPair_symmetric b (w t), add_apply, hSymm]
  ring

end QG.Scalar.Laboratory
