import QG.Scalar.Scattering.DatedPackets.DatedOutsideLimit

/-! Leg floors and cubic pairing limits under the common dated budget. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private rpow_tendsto_zero from QG.Scalar.Scattering.DatedPackets.DatedOutsideLimit

/-- The lower insertion radius at the budget energy fits below the dated leg floor. -/
theorem datedBudget_floor (c : Constants) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), let b := datedBudget a
      b^5 * (b^5/c.mass)^4 ≤ c.hbar * a^4 := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hId : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hDecay := rpow_tendsto_zero hId (show (0 : ℝ) < 3/4 by norm_num)
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hpos, hDecay.eventually_le_const (mul_pos c.quantum (pow_pos hm 4))]
    with a ha hSmall
  have hPower : datedBudget a ^ 25 = a^4 * a^(3/4 : ℝ) := by
    rw [datedBudget, ← Real.rpow_mul_natCast ha.le,
      show (19/100 : ℝ) * (25 : ℕ) = ((4 : ℕ) : ℝ) + 3/4 by norm_num,
      Real.rpow_add ha, Real.rpow_natCast]
  dsimp only
  rw [div_pow, ← pow_mul, ← mul_div_assoc, ← pow_add, div_le_iff₀ (pow_pos hm 4),
    show 5 + 5*4 = (25 : ℕ) by decide, hPower]
  calc
    _ ≤ a^4 * (c.hbar * c.mass^4) := mul_le_mul_of_nonneg_left hSmall (pow_nonneg ha.le 4)
    _ = _ := by ring

/-- A pairing with at least sixteen budget powers is little-o of the dilation cube. -/
theorem datedBudget_pair {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    {i j q : ℕ} (h : 16 ≤ q + 5*(i+j)) {K H C : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hC : 0 ≤ C)
    {e : ℕ → ℂ} (hb : ∀ᶠ l in atTop, let b := datedBudget (a l)
      ‖e l‖ ≤ C*b^q*((b^5)^i*K)*((b^5)^j*H)) :
    Tendsto (fun l => e l / (a l : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨hBudget, hScale⟩ := datedBudget_small ha
  have hDom : Tendsto (fun l => (C*K*H) * (datedBudget (a l)^16 / a l^3)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScale.const_mul (C*K*H)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDom
  have hBudget₀ := (tendsto_nhdsWithin_iff.mp hBudget).1
  filter_upwards [hb, ha.eventually self_mem_nhdsWithin, hBudget.eventually self_mem_nhdsWithin,
    hBudget₀.eventually_le_const zero_lt_one] with l hBound hal hbPos hbOne
  let b := datedBudget (a l)
  have haPos : 0 < a l := hal
  have hb₀ : 0 ≤ b := (show 0 < b from hbPos).le
  have hPair : ‖e l‖ ≤ C*K*H*b^16 := by
    calc
      _ ≤ C*b^q*((b^5)^i*K)*((b^5)^j*H) := hBound
      _ = C*K*H*b^(q+5*(i+j)) := by
        simp only [pow_add, pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb₀ hbOne h)
        (mul_nonneg (mul_nonneg hC hK) hH)
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg haPos.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hPair (pow_nonneg haPos.le 3)

end QG.Scalar.Scattering
