import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelRules

/-! Testing strong derivatives of the physical gradient against the weak pairing. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- Testing the differentiated gradient gives the corresponding strong
derivative of the Hessian with both weak directions already fixed. -/
theorem newton_jet_test {k l : ℕ} {x : E} {f : E → ℝ} {A B C : ℝ}
    (hp : NewtonKernelPair f) (h : NewtonKernelJets k x f A B C)
    (z : Fin l → E) (u w : E) :
    trialWeakPhasePair (iteratedFDeriv ℝ (l + 1) (newtonGradient f) x (Fin.snoc z u)) w =
      iteratedFDeriv ℝ l (fun y => fderiv ℝ (fderiv ℝ f) y u w) x z := by
  let g : E → ℝ := fun y => fderiv ℝ f y w
  let L := trialWeakPhasePair.flip w
  have hPair : L ∘ newtonGradient f = g :=
    funext fun y => DFunLike.congr_fun (hp y).fderiv.symm w
  have hTest : iteratedFDeriv ℝ (l + 1) (L ∘ newtonGradient f) x (Fin.snoc z u) =
      trialWeakPhasePair (iteratedFDeriv ℝ (l + 1) (newtonGradient f) x (Fin.snoc z u)) w := by
    rw [L.iteratedFDeriv_comp_left (contDiff_infty.mp h.gradient.smooth (l + 1)).contDiffAt le_rfl]
    rfl
  let D := fderiv ℝ g
  let ev := ContinuousLinearMap.apply ℝ ℝ u
  have hg : ContDiff ℝ ∞ g :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (h.value.smooth.fderiv_right (by simp))
  have hD : ContDiff ℝ ∞ D := hg.fderiv_right (by simp)
  have hEval : iteratedFDeriv ℝ l (ev ∘ D) x z = iteratedFDeriv ℝ l D x z u := by
    rw [ev.iteratedFDeriv_comp_left (contDiff_infty.mp hD l).contDiffAt le_rfl]
    rfl
  have hVariation : ev ∘ D = fun y => fderiv ℝ (fderiv ℝ f) y u w :=
    funext fun y => newton_variation_fderiv h.value.smooth y u w
  rw [← hTest, hPair, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  change iteratedFDeriv ℝ l D x z u = _
  rw [← hEval, hVariation]

end QG.Scalar.Laboratory
