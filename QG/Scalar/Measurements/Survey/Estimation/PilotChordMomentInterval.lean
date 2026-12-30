import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-! An interval derivative bound controls every forward difference
whose stencil lies in the interval. -/

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pilot_contDiff_fwdDiff {f : ℝ → E} {h : ℝ} {n : ℕ}
    (hf : ContDiff ℝ n f) (j : ℕ) :
    ContDiff ℝ n ((fwdDiff h)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

private theorem pilot_deriv_fwdDiff_iter {f : ℝ → E} {h : ℝ}
    (hf : ContDiff ℝ 1 f) (j : ℕ) :
    deriv ((fwdDiff h)^[j] f) = (fwdDiff h)^[j] (deriv f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext x
    have hG := pilot_contDiff_fwdDiff (h := h) (n := 1) hf j
    have hdiff := hG.differentiable (by norm_num)
    have hshift : DifferentiableAt ℝ (fun y => ((fwdDiff h)^[j] f) (y + h)) x :=
      (hdiff _).comp x (differentiableAt_id.add_const h)
    change deriv (fun y => ((fwdDiff h)^[j] f) (y + h) - ((fwdDiff h)^[j] f) y) x = _
    rw [deriv_fun_sub hshift (hdiff x),
      deriv_comp_add_const, ih, fwdDiff]

/-- If the whole stencil of a forward difference lies in a real interval,
the difference is bounded by the mesh to the jth power times the derivative bound there. -/
theorem pilot_norm_fwdDiff_iter_le {f : ℝ → E} {h M a b : ℝ} {j : ℕ}
    (hf : ContDiff ℝ j f) (hh : 0 ≤ h)
    (hbound : ∀ y ∈ Set.Icc a b, ‖iteratedDeriv j f y‖ ≤ M)
    {x : ℝ} (hx : a ≤ x) (hxb : x + (j : ℝ) * h ≤ b) :
    ‖((fwdDiff h)^[j] f) x‖ ≤ M * h ^ j := by
  induction j generalizing f x with
  | zero =>
    simpa using hbound x ⟨hx, by simpa using hxb⟩
  | succ j ih =>
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos j)
    have hderiv : ContDiff ℝ j (deriv f) := hf.deriv'
    have hG := pilot_contDiff_fwdDiff (h := h) (n := 1) hf₁ j
    have hb (y : ℝ) (hy : y ∈ Set.Ico x (x + h)) :
        ‖deriv ((fwdDiff h)^[j] f) y‖ ≤ M * h ^ j := by
      rw [pilot_deriv_fwdDiff_iter hf₁]
      apply ih hderiv
      · simpa only [iteratedDeriv_succ'] using hbound
      · exact hx.trans hy.1
      · rw [Nat.cast_succ, add_mul, one_mul] at hxb
        linarith [hy.2]
    have hMean := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y _ => (hG.differentiable (by norm_num) y).hasDerivAt.hasDerivWithinAt)
      hb (x + h) (Set.right_mem_Icc.mpr (le_add_of_nonneg_right hh))
    simpa only [Function.iterate_succ_apply', fwdDiff, add_sub_cancel_left, pow_succ,
      mul_assoc] using hMean

end QG.Scalar.Measurements.Stations
