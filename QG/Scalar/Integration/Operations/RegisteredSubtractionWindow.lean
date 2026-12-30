import QG.Scalar.Integration.Operations.DyadicStageSelection
import QG.Canonical.RadialDelay
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

/-! The selected radial stage pays the two visible-carrier prices of the
outer subtraction window in Volume I, `sp:I:qu:outer-guards`. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Fields Canonical.RadialDelay
open private radialDyad_pos radialDyad_tendsto
  from QG.Scalar.Integration.Operations.DyadicClockMesh
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection

set_option autoImplicit false
set_option maxHeartbeats 500000

/-- The smallest allowed visible scale is seven dyads below the active window. -/
theorem subtraction_index_le_add {k j : ℕ} (h : r k / 128 ≤ r j) : k ≤ j + 7 := by
  apply radialDyad_strictMono.le_iff_le.mp
  have h' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 128)).mp h
  simpa only [r, pow_add, show (2 : ℝ) ^ 7 = 128 by norm_num] using h'

private theorem subtraction_inverse_price {u : ℝ} (hu : 0 < u) (h : 8 ≤ u ^ (1 / 4 : ℝ)) :
    4 * u⁻¹ ≤ u ^ (-3 / 4 : ℝ) / 2 := by
  have hPrice : u ^ (-3 / 4 : ℝ) = u ^ (1 / 4 : ℝ) * u⁻¹ := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]
    norm_num
  rw [hPrice]
  linarith only [mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hu.le)]

private theorem subtraction_hidden_price {B d : ℝ} (hB : 32768 ≤ B) (hd : B / 128 ≤ d) :
    (d ^ (4 : ℕ))⁻¹ * (16 * B) ≤ 4 * B⁻¹ := by
  have hBpos : 0 < B := by linarith
  have hdLower : 256 ≤ d := by linarith
  have hdPos : 0 < d := by linarith
  have hSquare : 2 * B ≤ d ^ 2 := calc
    _ ≤ 256 * d := by linarith
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hdLower) hdPos.le]
  have hFourth := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * B) hSquare 2
  rw [inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hdPos 4) hBpos]
  nlinarith only [hFourth]

namespace RegisteredSubtraction

variable (W : Windows) (hStep : ∀ R, W.stage (2 * R) ≤ W.stage R + 1)

private theorem stage_price :
    ∀ᶠ k : ℕ in atTop, (W.stage (r k) : ℝ) ≤ r k := by
  filter_upwards [radialDyad_tendsto.eventually W.slow,
    radialDyad_tendsto.eventually_ge_atTop 4] with k hSlow hLarge
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h₂ := Real.log_le_sub_one_of_pos (by linarith : 0 < (1 + r k) / 2)
  rw [Real.log_div (by linarith) (by norm_num)] at h₂
  linarith

include hStep in
/-- On the late dyadic windows, the visible floor and the four-leg count
price each fit alongside the hidden-leg cost under the subtraction price. -/
theorem subtractionPrices :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, r k / 128 ≤ r j →
      (1 + (W.stage (r j) : ℝ))⁻¹ + (r j ^ (4 : ℕ))⁻¹ * (16 * r k) ≤
          (W.stage (r k) : ℝ) ^ (-3 / 4 : ℝ) ∧
      4 * (r k)⁻¹ + (r j ^ (4 : ℕ))⁻¹ * (16 * r k) ≤
          (W.stage (r k) : ℝ) ^ (-3 / 4 : ℝ) := by
  have hGrowth : Tendsto (fun k => (W.stage (r k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp radialDyad_tendsto)
  have hSteps (j m : ℕ) : W.stage (r (j + m)) ≤ W.stage (r j) + m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h : W.stage (r (j + m + 1)) ≤ W.stage (r (j + m)) + 1 := by
        rw [show r (j + m + 1) = 2 * r (j + m) by unfold r; rw [pow_succ, mul_comm]]
        exact hStep _
      exact h.trans (Nat.add_le_add_right ih 1)
  have hQuarter := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [stage_price W, hGrowth.eventually_ge_atTop 14,
    (hQuarter.comp hGrowth).eventually_ge_atTop 8,
    (hQuarter.comp radialDyad_tendsto).eventually_ge_atTop 8,
    radialDyad_tendsto.eventually_ge_atTop 32768] with k hSub hLarge hStageQuarter hBQuarter hB j hj
  have hDepth : (W.stage (r k) : ℝ) ≤ (W.stage (r j) : ℝ) + 7 := by
    have hkj := radialDyad_strictMono.monotone (subtraction_index_le_add hj)
    exact_mod_cast (W.increasing hkj).trans (hSteps j 7)
  have hPositive : 0 < (W.stage (r k) : ℝ) := by linarith
  have hVisible : (1 + (W.stage (r j) : ℝ))⁻¹ ≤ 4 * (W.stage (r k) : ℝ)⁻¹ := by
    rw [inv_eq_one_div (1 + (W.stage (r j) : ℝ)), ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) hPositive]
    linarith only [hDepth, hLarge]
  have hStage := subtraction_inverse_price hPositive hStageQuarter
  have hDyad := subtraction_inverse_price (radialDyad_pos k) hBQuarter
  have hPrice := Real.rpow_le_rpow_of_nonpos hPositive hSub (by norm_num : (-3 / 4 : ℝ) ≤ 0)
  have hHidden := subtraction_hidden_price hB hj
  exact ⟨by linarith only [hVisible, hStage, hDyad, hPrice, hHidden],
    by linarith only [hDyad, hPrice, hHidden]⟩

include hStep in
/-- Each eligible shell in the energy window belongs to its selected
visible carrier, with the original lower and upper dyadic bounds. -/
theorem subtractionWindow :
    ∀ᶠ k : ℕ in atTop, ∀ (c : Constants) (first n : ℕ) (u : Shell n),
      outerSubtractionEligible c first (r k) ((W.stage (r k) : ℝ) ^ (-3 / 4 : ℝ)) u →
      Body.energy c u ≤ 16 * r k →
      ∃ j, outerVisibleCarrier c first j (fun i => W.stage (r i)) u ∧ r k / 128 ≤ r j ∧ r j ≤ 16 * r k := by
  filter_upwards [subtractionPrices W hStep] with k hk c first n u hEligible hEnergy
  obtain ⟨_, hSquare, j, hSelected, hLower, hUpper⟩ := hEligible
  obtain ⟨hVisible, hCount⟩ := hk j hLower
  exact ⟨j, outerVisibleCarrier_of_subtraction_window c first j (fun i => W.stage (r i))
    (radialDyad_pos k) u hSelected hLower hEnergy hSquare hVisible hCount, hLower, hUpper⟩

end RegisteredSubtraction
end QG.Scalar.Integration
