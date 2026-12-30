import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-! The first three Leibniz bounds for a continuous bilinear map on the diagonal. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem response_bilinear_diagonal_bound (B : E →L[ℝ] E →L[ℝ] E)
    {z : ℝ → E} {u : ℝ} {n : ℕ} (hz : ContDiffAt ℝ n z u) :
    ‖iteratedDeriv n (fun t => B (z t) (z t)) u‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedDeriv i z u‖ * ‖iteratedDeriv (n - i) z u‖ := by
  obtain ⟨s, hs, hu, hzWithin⟩ := hz.contDiffOn' le_rfl (by simp)
  have hzOn : ContDiffOn ℝ n z s := by
    simpa only [Set.insert_eq_of_mem (Set.mem_univ u), Set.univ_inter] using hzWithin
  have hBound := B.norm_iteratedFDerivWithin_le_of_bilinear hzOn hzOn hs.uniqueDiffOn hu
    (n := n) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hu, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    using hBound

theorem response_bilinear_deriv_zero (B : E →L[ℝ] E →L[ℝ] E) (z : ℝ → E) (u : ℝ) :
    ‖iteratedDeriv 0 (fun t => B (z t) (z t)) u‖ ≤ ‖B‖ * ‖z u‖ ^ 2 := by
  simpa only [iteratedDeriv_zero, pow_two, mul_assoc] using B.le_opNorm₂ (z u) (z u)

theorem response_bilinear_deriv_one (B : E →L[ℝ] E →L[ℝ] E)
    {z : ℝ → E} {u : ℝ} (hz : ContDiffAt ℝ 1 z u) :
    ‖iteratedDeriv 1 (fun t => B (z t) (z t)) u‖ ≤
      2 * ‖B‖ * ‖z u‖ * ‖iteratedDeriv 1 z u‖ := by
  convert response_bilinear_diagonal_bound B (n := 1) hz using 1
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]
  ring

theorem response_bilinear_deriv_two (B : E →L[ℝ] E →L[ℝ] E)
    {z : ℝ → E} {u : ℝ} (hz : ContDiffAt ℝ 2 z u) :
    ‖iteratedDeriv 2 (fun t => B (z t) (z t)) u‖ ≤
      2 * ‖B‖ * ‖z u‖ * ‖iteratedDeriv 2 z u‖ + 2 * ‖B‖ * ‖iteratedDeriv 1 z u‖ ^ 2 := by
  convert response_bilinear_diagonal_bound B (n := 2) hz using 1
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]
  ring

theorem response_bilinear_deriv_three (B : E →L[ℝ] E →L[ℝ] E)
    {z : ℝ → E} {u : ℝ} (hz : ContDiffAt ℝ 3 z u) :
    ‖iteratedDeriv 3 (fun t => B (z t) (z t)) u‖ ≤
      2 * ‖B‖ * ‖z u‖ * ‖iteratedDeriv 3 z u‖ +
        6 * ‖B‖ * ‖iteratedDeriv 1 z u‖ * ‖iteratedDeriv 2 z u‖ := by
  convert response_bilinear_diagonal_bound B (n := 3) hz using 1
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]
  ring

end QG.Scalar.Dynamics.Einstein
