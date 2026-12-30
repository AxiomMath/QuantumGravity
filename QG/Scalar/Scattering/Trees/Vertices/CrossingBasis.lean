import QG.Scalar.Scattering.Trees.Vertices.Projection
import Mathlib.Analysis.Analytic.Constructions

/-! Analytic dependence of the crossing polarizations on nonzero momentum. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel

/-- The entries of each external polarization are analytic along an analytic momentum
curve wherever its momentum is nonzero. -/
theorem analytic_basisMode {k : ℝ → Space3} {t : ℝ} (h : AnalyticAt ℝ k t)
    (hne : k t ≠ 0) (i : Component) :
    (∀ a d, AnalyticAt ℝ (fun b => (basisMode (k b) i).1 a d) t) ∧
      AnalyticAt ℝ (fun b => (basisMode (k b) i).2) t := by
  rcases i with ⟨i, j⟩ | i
  · have hCoord (a : Axis) : AnalyticAt ℝ (fun b => k b a) t :=
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) a).analyticAt (k t)).comp h
    have hNorm : AnalyticAt ℝ (fun b => ‖k b‖ ^ 2) t := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.analyticAt_fun_sum _ fun a _ => (hCoord a).fun_pow 2
    have hProject (a d : Axis) : AnalyticAt ℝ (fun b => Project (k b) a d) t := by
      change AnalyticAt ℝ (fun b => kr a d - k b a * k b d / ‖k b‖ ^ 2) t
      exact analyticAt_const.fun_sub (((hCoord a).fun_mul (hCoord d)).fun_div hNorm
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))
    have hTensor (a d : Axis) :
        AnalyticAt ℝ (fun b => TTproject (k b) (symmetricBasis i j) a d) t := by
      simp only [ttBasis_apply, ttBasisCoeff]
      exact ((((hProject a i).fun_mul (hProject d j)).fun_add
        ((hProject a j).fun_mul (hProject d i))).fun_sub
        ((hProject a d).fun_mul (hProject i j))).div_const
    refine ⟨fun a d => ?_, analyticAt_const⟩
    refine Fin.cases analyticAt_const (fun a => ?_) a
    refine Fin.cases analyticAt_const (fun d => ?_) d
    change AnalyticAt ℝ (fun b => (TTproject (k b) (symmetricBasis i j) a d : ℂ)) t
    exact (Complex.ofRealCLM.analyticAt _).comp (hTensor a d)
  · exact ⟨fun _ _ => analyticAt_const, analyticAt_const⟩

end QG.Scalar.Scattering
