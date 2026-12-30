import QG.Scalar.Dynamics.Einstein.Fluctuations.CentreSmallJets
import QG.Scalar.Geometry.MassVariation.SignedTaylor

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.Canonical.BH.RegularFlow

set_option autoImplicit false

theorem response_jet_quadratic_error {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Y : ℕ → ℝ → F} {b C : ℕ → ℝ} {v : F}
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hSmooth : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n), ContDiffAt ℝ 3 (Y n) u)
    (hZero : ∀ᶠ n in atTop, Y n 0 = 0)
    (hFirst : ∀ᶠ n in atTop, deriv (Y n) 0 = v)
    (hThird : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n), ‖iteratedDeriv 3 (Y n) u‖ ≤ C n)
    (hPrice : Tendsto (fun n => C n * |b n|) atTop (𝓝 0)) :
    Tendsto (fun n => ((b n)^2)⁻¹ • (Y n (b n) - b n • v) -
      (1/2 : ℝ) • iteratedDeriv 2 (Y n) 0) atTop (𝓝 0) := by
  have hCost : Tendsto (fun n => C n * |b n| / 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hPrice.div_const 2
  refine squeeze_zero_norm' ?_ hCost
  filter_upwards [hb, hSmooth, hZero, hFirst, hThird] with n hn hs h0 h1 h3
  have hWithin (k : ℕ) (hk : k ≤ 3) (u : ℝ) (hu : u ∈ uIcc 0 (b n)) :
      iteratedDerivWithin k (Y n) (uIcc 0 (b n)) u = iteratedDeriv k (Y n) u :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hn))
      ((hs u hu).of_le (by exact_mod_cast hk)) hu
  have hPoly : taylorWithinEval (Y n) 2 (uIcc 0 (b n)) 0 (b n) =
      b n • v + ((1/2 : ℝ) * (b n)^2) • iteratedDeriv 2 (Y n) 0 := by
    rw [taylorWithinEval_succ (Y n) 1, taylorWithinEval_succ (Y n) 0, taylor_within_zero_eval,
      hWithin 1 (by decide) 0 left_mem_uIcc, hWithin 2 (by decide) 0 left_mem_uIcc,
      iteratedDeriv_one, h0, h1]
    norm_num
  have hTaylor := taylor_integral_remainder (n := 2) (x₀ := 0) (x := b n)
    (fun u hu => (hs u hu).contDiffWithinAt)
  have hRem : ‖Y n (b n) - taylorWithinEval (Y n) 2 (uIcc 0 (b n)) 0 (b n)‖ ≤
      (|b n|^2 / 2 * C n) * |b n - 0| := by
    rw [hTaylor]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have hu' := uIoc_subset_uIcc hu
    have hDist : |b n - u| ≤ |b n| := by
      simpa only [sub_zero] using abs_sub_right_of_mem_uIcc hu'
    rw [hWithin 3 le_rfl u hu', norm_smul, Real.norm_eq_abs, abs_div, abs_pow]
    rw [Nat.factorial_two, Nat.cast_ofNat, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hDist 2)
      (by norm_num)) (h3 u hu') (norm_nonneg _) (by positivity)
  have hCancel : ((b n)^2)⁻¹ * ((1/2 : ℝ) * (b n)^2) = 1/2 := by
    rw [mul_comm (1/2 : ℝ), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_mul]
  have hScale : ((b n)^2)⁻¹ • (Y n (b n) - b n • v) - (1/2 : ℝ) • iteratedDeriv 2 (Y n) 0 =
      ((b n)^2)⁻¹ • (Y n (b n) - taylorWithinEval (Y n) 2 (uIcc 0 (b n)) 0 (b n)) := by
    rw [hPoly, sub_add_eq_sub_sub]
    simp only [smul_sub, smul_smul, hCancel]
  rw [hScale, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
  calc
    _ ≤ (|b n|^2)⁻¹ * ((|b n|^2 / 2 * C n) * |b n - 0|) :=
      mul_le_mul_of_nonneg_left hRem (by positivity)
    _ = _ := by
      rw [sub_zero]
      field_simp [abs_ne_zero.mpr hn]

/-- A vanishing third-derivative price times the signed segment length
controls the quadratic coefficient uniformly along that segment. -/
theorem response_jet_quadratic {Y : ℕ → ℝ → Phase} {b C : ℕ → ℝ} {v w : Phase}
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hSmooth : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n), ContDiffAt ℝ 3 (Y n) u)
    (hZero : ∀ᶠ n in atTop, Y n 0 = 0)
    (hFirst : ∀ᶠ n in atTop, deriv (Y n) 0 = v)
    (hSecond : Tendsto (fun n => iteratedDeriv 2 (Y n) 0) atTop (𝓝 w))
    (hThird : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n), ‖iteratedDeriv 3 (Y n) u‖ ≤ C n)
    (hPrice : Tendsto (fun n => C n * |b n|) atTop (𝓝 0)) :
    Tendsto (fun n => ((b n)^2)⁻¹ • (Y n (b n) - b n • v)) atTop (𝓝 ((1/2 : ℝ) • w)) := by
  have hError := response_jet_quadratic_error hb hSmooth hZero hFirst hThird hPrice
  simpa only [sub_add_cancel, zero_add] using hError.add (hSecond.const_smul (1/2 : ℝ))

end QG.Scalar.Fields
