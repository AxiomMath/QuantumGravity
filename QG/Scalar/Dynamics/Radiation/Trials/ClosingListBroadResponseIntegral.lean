import QG.Scalar.Fields.Peierls.WaitSecondVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! A uniform derivative error controls the response on the signed time segment. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open Canonical.BH.RegularFlow (Phase)

set_option autoImplicit false

theorem broad_response_integral {T : ℝ} {F G : ℕ → ℝ → Phase} {a : ℕ → ℝ} {H : ℝ → Phase}
    (hH : ContinuousOn H (uIcc (0:ℝ) T))
    (hd : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T, HasDerivAt (F n) (G n s) s)
    (he : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T, ‖G n s - a n • H s‖ ≤ ε) :
    Tendsto (fun n => F n T - F n 0 - a n • ∫ s in (0:ℝ)..T, H s) atTop (𝓝 0) := by
  let clamp : ℝ → uIcc 0 T := projIcc (min 0 T) (max 0 T) min_le_max
  let extended (s : ℝ) := H (clamp s).1
  have hExtended : Continuous extended :=
    hH.comp_continuous (continuous_subtype_val.comp (continuous_projIcc : Continuous clamp))
      (fun s => (clamp s).2)
  have hAgree : EqOn extended H (uIcc 0 T) := by
    intro s hs
    have hClamp : clamp s = ⟨s, hs⟩ := projIcc_of_mem _ hs
    simp only [extended, hClamp]
  let P (s : ℝ) := ∫ r in (0 : ℝ)..s, extended r
  have hZero : P 0 = 0 := intervalIntegral.integral_same
  have hEnd : P T = ∫ s in (0 : ℝ)..T, H s := intervalIntegral.integral_congr hAgree
  have hPrimitive (s : ℝ) (hs : s ∈ uIcc 0 T) : HasDerivAt P (H s) s := by
    rw [← hAgree hs]
    exact intervalIntegral.integral_hasDerivAt_right (hExtended.intervalIntegrable _ _)
      hExtended.aestronglyMeasurable.stronglyMeasurableAtFilter hExtended.continuousAt
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ := ε / (|T| + 1)
  have hDenominator : 0 < |T| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hSmall : δ * |T| < ε := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hDenominator).2 (mul_lt_mul_of_pos_left (by linarith) hε)
  filter_upwards [hd, he δ (div_pos hε hDenominator)] with n hFn hError
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 T) :
      HasDerivAt (fun r => F n r - F n 0 - a n • P r) (G n s - a n • H s) s :=
    ((hFn s hs).sub_const _).sub ((hPrimitive s hs).const_smul (a n))
  have hStep := (convex_uIcc (𝕜 := ℝ) 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hDeriv s hs).hasDerivWithinAt) hError left_mem_uIcc right_mem_uIcc
  simp only [hEnd, hZero, sub_self, smul_zero, sub_zero, Real.norm_eq_abs] at hStep
  rw [dist_zero_right]
  exact hStep.trans_lt hSmall

end QG.Scalar.Dynamics.Radiation
