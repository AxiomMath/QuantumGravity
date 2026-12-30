import QG.Scalar.Dynamics.Radiation.Shares.BroadShareStage

/-! The square-small regime lies on the plateau of the shared profile. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open Fields
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

theorem broad_square_small {W : Windows} {L b : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5) : ℝ)^(-(5/8 : ℝ))) :
    Tendsto (fun n => (b n)^2 * Real.sqrt (1 + (W.stage (L n^5) : ℝ))) atTop (𝓝 0) := by
  let s (n : ℕ) : ℝ := W.stage (L n^5)
  have hPow : Tendsto (fun l : ℝ => l^5) atTop atTop := tendsto_pow_atTop (by decide)
  have hs : Tendsto s atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp (hPow.comp hL))
  have hDecay : Tendsto (fun n => 4 * (s n)^(-(1/8:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp hs).const_mul 4
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    ?_ hDecay
  filter_upwards [hSmall, hs.eventually_ge_atTop 1] with n hn hs₁
  have hs₀ := zero_lt_one.trans_le hs₁
  have hRoot : Real.sqrt (1+s n) ≤ 2*(s n)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hs₀.le]
    linarith only [hs₁]
  change (b n)^2 * Real.sqrt (1+s n) ≤ 4*(s n)^(-(1/8:ℝ))
  calc
    _ ≤ (2*(s n)^(-(5/8:ℝ))) * (2*(s n)^(1/2:ℝ)) :=
      mul_le_mul hn hRoot (Real.sqrt_nonneg _) (by positivity)
    _ = 4*((s n)^(-(5/8:ℝ))*(s n)^(1/2:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hs₀]; norm_num

theorem broad_square_share {W : Windows} {L b : ℕ → ℝ} {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hsmall : Tendsto (fun n => (b n)^2 * Real.sqrt (1 + (W.stage (L n^5) : ℝ))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, broadShare W δ a (L n) (b n) = 1 := by
  let s (n : ℕ) := broadShareStage W (L n)
  have hs : Tendsto s atTop atTop := (broad_share_stage_top W).comp hL
  filter_upwards [hL.eventually_ge_atTop 1, hs.eventually_gt_atTop 1,
    hsmall.eventually_le_const (div_pos (sq_pos_of_pos hδ) ha)] with n hl hs₁ hSize
  have hs₀ := zero_lt_one.trans hs₁
  have hStage : s n ≤ 1 + (W.stage (L n^5) : ℝ) := by
    have hPow : (L n)^(98/100:ℝ) ≤ L n^5 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    exact (Nat.cast_le.mpr (W.increasing hPow)).trans (le_add_of_nonneg_left zero_le_one)
  have hBound : (b n)^2 * Real.sqrt (s n) ≤ δ^2/a :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hStage) (sq_nonneg (b n))).trans hSize
  have hPlateau : a*(b n)^2 ≤ δ^2*(s n)^(-1/2:ℝ) := by
    rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring, Real.rpow_neg hs₀.le,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hs₀)).2
    calc
      _ = a*((b n)^2*Real.sqrt (s n)) := by ring
      _ ≤ a*(δ^2/a) := mul_le_mul_of_nonneg_left hBound ha.le
      _ = _ := by rw [mul_comm a, div_mul_cancel₀ _ ha.ne']
  have hCut := newtonColourCut_one δ a (s n) ((b n)^2) 0 hδ ha hs₁ (sq_nonneg _) hPlateau
    (by rw [mul_zero]; positivity)
  change (newtonColourCut δ a (s n) ((b n)^2) 0)^2 = 1
  rw [hCut, one_pow]

end QG.Scalar.Dynamics.Radiation
