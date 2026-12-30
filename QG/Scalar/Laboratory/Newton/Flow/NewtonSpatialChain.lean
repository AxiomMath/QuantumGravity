import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientTranslation
import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! The ordered spatial chain rule for the physical gradient on the free phase. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

private theorem gradient_orbit_eq {f : E → ℝ} (hf : NewtonKernelPair f)
    (hInvariant : ∀ b z, f (newtonTranslate b z) = f z) (z : E) :
    (fun b => newtonTranslate b (newtonGradient f z)) =
      newtonGradient f ∘ (fun b => newtonTranslate b z) :=
  funext fun b => (newton_gradient_translate hf hInvariant b z).symm

/-- Each block of the ordered partition supplies its corresponding
spatial derivative of the input to a derivative of the gradient. -/
theorem newton_gradient_spatial_chain {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b z, f (newtonTranslate b z) = f z)
    {y : Amp} (hy : SmoothEnergy y) {n : ℕ} (a : Fin n → Axis) :
    let x := trialStrongPoint (hy 2)
    iteratedFDeriv ℝ n (fun b => newtonTranslate b (newtonGradient f x)) 0 (axis ∘ a) =
      ∑ p : OrderedFinpartition n, iteratedFDeriv ℝ p.length (newtonGradient f) x
        (fun i => trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (a ∘ p.emb i)).1) := by
  let x := trialStrongPoint (hy 2)
  let F := fun b => newtonTranslate b x
  have hZero : F 0 = x := by
    change newtonTranslate 0 (trialStrongPoint (hy 2)) = trialStrongPoint (hy 2)
    rw [newtonTranslate_apply]
    apply Subtype.ext
    apply congrArg (coordinates 2)
    funext k
    simp [DS.translate, cis]
  have hG : ContDiffAt ℝ n (newtonGradient f) (F 0) :=
    (contDiff_infty.mp hSmooth n).contDiffAt
  have hF : ContDiffAt ℝ n F 0 :=
    (contDiff_infty.mp (newton_translate_contDiff hy) n).contDiffAt
  change iteratedFDeriv ℝ n (fun b => newtonTranslate b (newtonGradient f x)) 0 (axis ∘ a) = _
  rw [gradient_orbit_eq hf hInvariant x, iteratedFDeriv_comp hG hF le_rfl, hZero,
    FormalMultilinearSeries.taylorComp, sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply]
  change iteratedFDeriv ℝ p.length (newtonGradient f) x
    (fun i => iteratedFDeriv ℝ (p.partSize i) F 0 ((axis ∘ a) ∘ p.emb i)) = _
  apply congrArg (iteratedFDeriv ℝ p.length (newtonGradient f) x)
  exact funext fun i => newton_translate_iteratedFDeriv hy (a ∘ p.emb i)

/-- Every order-two representative of the gradient at smooth data has
all weighted energy orders. -/
theorem newton_gradient_smooth_energy {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b z, f (newtonTranslate b z) = f z)
    {y v : Amp} (hy : SmoothEnergy y) (hv : X 2 v)
    (hRep : trialStrongPoint hv = newtonGradient f (trialStrongPoint (hy 2))) :
    SmoothEnergy v := by
  let x := trialStrongPoint (hy 2)
  have hCoords : (fun b : Space3 => coordinates 2 (DS.translate b v)) =
      freeSpace.subtypeL ∘ (fun b => newtonTranslate b (newtonGradient f x)) := by
    funext b
    exact congrArg Subtype.val
      ((newtonTranslate_apply b hv).symm.trans (congrArg (newtonTranslate b) hRep))
  have hOrbit : ContDiff ℝ ∞ (fun b : Space3 => coordinates 2 (DS.translate b v)) := by
    rw [hCoords, gradient_orbit_eq hf hInvariant]
    exact freeSpace.subtypeL.contDiff.comp (hSmooth.comp (newton_translate_contDiff hy))
  exact smoothEnergy_of_spatialWord fun n a =>
    (spatialWord_of_contDiff hv (contDiff_infty.mp hOrbit) a).1

/-- At smooth input the physical gradient admits a smooth energy representative. -/
theorem newton_gradient_smooth_rep {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b z, f (newtonTranslate b z) = f z)
    {y : Amp} (hy : SmoothEnergy y) :
    ∃ v : Amp, ∃ hv : SmoothEnergy v,
      trialStrongPoint (hv 2) = newtonGradient f (trialStrongPoint (hy 2)) := by
  obtain ⟨v, hv, hCoords⟩ := freeSpace_realize (newtonGradient f (trialStrongPoint (hy 2))).property
  have hRep : trialStrongPoint hv = newtonGradient f (trialStrongPoint (hy 2)) :=
    Subtype.ext hCoords
  exact ⟨v, newton_gradient_smooth_energy hf hSmooth hInvariant hy hv hRep, hRep⟩

end QG.Scalar.Laboratory
