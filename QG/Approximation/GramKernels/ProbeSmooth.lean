import QG.Approximation.GramKernels.WordProbe

/-! The scalar test depends smoothly on all coefficients, including after arbitrary successive insertions of fields. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

namespace Script

variable {ι : Type} {w : Script ι} {i : ι} {u v : Scores ι}

variable [Fintype ι]

theorem smooth_insert (i : ι) {f : Scores ι → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (insert i f)) := by
  have hc : ContDiff ℝ ∞ (fun p : Scores ι × ℝ => (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  unfold Function.uncurry insert
  apply ContDiff.mul
  · unfold scale
    fun_prop
  apply hf.comp
  unfold turn
  fun_prop

theorem smooth_test (w : Script ι) : ContDiff ℝ ∞ (test w) := by
  induction w with
  | nil => exact contDiff_const
  | cons a w ih =>
    obtain ⟨b,i⟩ := a
    have h := smooth_insert i ih
    cases b
    · exact h.comp (contDiff_id.prodMk contDiff_const)
    change ContDiff ℝ ∞ (fun u => -Complex.I * deriv (insert i (test w) u) 0)
    exact contDiff_const.mul (h.fderiv_apply contDiff_const contDiff_const (by simp))

theorem hasDeriv (w : Script ι) (u : Scores ι) (i : ι) :
    HasDerivAt (insert i (test w) u) (deriv (insert i (test w) u) 0) 0 := by
  have hc : ContDiff ℝ ∞ (insert i (test w) u) :=
    (smooth_insert i (smooth_test w)).comp (contDiff_const.prodMk contDiff_id)
  exact (hc.differentiable (by simp) 0).hasDerivAt

end Script
end QG.Approximation
