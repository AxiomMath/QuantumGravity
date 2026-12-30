import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseFixedLeibniz
import Mathlib.Tactic.Linarith

/-! Derivative bounds for the quadratic fixed-point equation. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

/-- Smallness of the value absorbs the highest-order derivative in each Leibniz bound. -/
theorem response_fixed_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] E) {x z : ℝ → E} {u : ℝ}
    (hx : ContDiffAt ℝ 3 x u) (hz : ContDiffAt ℝ 3 z u)
    (he : ∀ᶠ t in 𝓝 u, z t = x t + B (z t) (z t)) (hs : 4 * ‖B‖ * ‖z u‖ ≤ 1) :
    ‖iteratedDeriv 1 z u‖ ≤ 2 * ‖iteratedDeriv 1 x u‖ ∧
    ‖iteratedDeriv 2 z u‖ ≤ 2 * (‖iteratedDeriv 2 x u‖ + 2 * ‖B‖ * ‖iteratedDeriv 1 z u‖ ^ 2) ∧
    ‖iteratedDeriv 3 z u‖ ≤ 2 * (‖iteratedDeriv 3 x u‖ +
      6 * ‖B‖ * ‖iteratedDeriv 1 z u‖ * ‖iteratedDeriv 2 z u‖) := by
  have hHalf : 2 * ‖B‖ * ‖z u‖ ≤ 1 / 2 := by
    calc
      _ = (4 * ‖B‖ * ‖z u‖) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hs (by norm_num)
  have hAbsorb {a q e : ℝ} (ha : 0 ≤ a) (h : a ≤ q + (2 * ‖B‖ * ‖z u‖ * a + e)) :
      a ≤ 2 * (q + e) := by
    linarith [mul_le_mul_of_nonneg_right hHalf ha]
  have hQuadratic : ContDiffAt ℝ 3 (fun t => B (z t) (z t)) u :=
    ((B.contDiff.contDiffAt).comp u hz).clm_apply hz
  have hEq : z =ᶠ[𝓝 u] (fun t => x t + B (z t) (z t)) := he
  have hSplit (n : ℕ) (hn : n ≤ 3) :
      ‖iteratedDeriv n z u‖ ≤ ‖iteratedDeriv n x u‖ + ‖iteratedDeriv n (fun t => B (z t) (z t)) u‖ := by
    have hn' : (n : ℕ∞ω) ≤ 3 := by exact_mod_cast hn
    rw [(hEq.iteratedDeriv n).eq_of_nhds, iteratedDeriv_fun_add (hx.of_le hn') (hQuadratic.of_le hn')]
    exact norm_add_le _ _
  have hOne := (hSplit 1 (by decide)).trans
    (add_le_add le_rfl (response_bilinear_deriv_one B (hz.of_le (by norm_num))))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_zero] using hAbsorb (e := 0) (norm_nonneg _) (by simpa only [add_zero] using hOne)
  · exact hAbsorb (norm_nonneg _) ((hSplit 2 (by decide)).trans
      (add_le_add le_rfl (response_bilinear_deriv_two B (hz.of_le (by norm_num)))))
  · exact hAbsorb (norm_nonneg _) ((hSplit 3 (by decide)).trans
      (add_le_add le_rfl (response_bilinear_deriv_three B hz)))

end QG.Scalar.Dynamics.Einstein
