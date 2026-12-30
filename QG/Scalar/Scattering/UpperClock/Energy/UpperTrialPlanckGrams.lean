import QG.Scalar.Fields.Newton.Spin.NewtonWickGramBounds

/-! Exact scalar Gram bounds at fixed positive Newton shell ratio. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

set_option autoImplicit false

/-- The two selected Wick Gram values obey the cubic Planck cap, with the
reserve cap divided by the mark weight. Dilating both shell scales keeps
the scalar values fixed while the operator-to-scalar Wick error tends to zero. -/
theorem trialPlanckGrams {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) {a : ℝ} (ha : 0 < a)
    (b ℓ : ℕ → ℝ) {j : ℕ} (hj : 3 ≤ j) (hb : 0 < b j)
    (hbj : b j ≤ (j : ℝ)^18) (hℓ : 0 < ℓ j)
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {f : Amp}
    (hf : Amplitude f) (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f))
    (hy : Amplitude (toEnergy c f))
    (hMass : movingOrderedWaitTaylorMassProfile c a
      (L/r * normAmp (toEnergy c f)^2) ≠ 0) :
    let w := newtonWickValues c a b ℓ j (newtonShellLabel f L r)
    ∀ q, q = 1 ∨ q = 2 →
      |(w q).2.1| ≤ (4*c.mass*a)^3 ∧
      |(w q).2.2| ≤ (4*c.mass*a)^3 / b j := by
  intro w q hq
  let s := r/L
  let e := normAmp (toEnergy c f)^2
  have hs : 0 < s := div_pos hr hL
  have hA : 0 < L/r := div_pos hL hr
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hSupport : (5/8)*(c.mass*a) < (L/r)*e :=
    (movingOrderedWaitTaylorMassProfile_support c ha hMass).1
  have he : 0 < e :=
    pos_of_mul_pos_right ((mul_pos (by norm_num : (0 : ℝ) < 5/8) (mul_pos hc ha)).trans hSupport)
      hA.le
  have hWeighted : ∀ᶠ T : ℝ in atTop,
      normAmp (weightAmp (labelWeight 17) f) ≤ T^(1/4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).eventually (eventually_ge_atTop _)
  have hBounds : ∀ᶠ T : ℝ in atTop,
      |(w q).2.1| ≤ (4*c.mass*a)^3 + T^(-1+5/4096 : ℝ) ∧
      |(w q).2.2| ≤ (b j)⁻¹ * (4*c.mass*a)^3 + T^(-1+5/4096 : ℝ) := by
    filter_upwards [newton_wick_gram_bounds S hFree ha b ℓ hA (le_max_left 1 s) he,
      hWeighted, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / s),
      eventually_ge_atTop (newtonWickCost c a b ℓ j / s)] with T hGram hW hT hRadius hCost
    have hRatio : T/(T*s) = L/r := by
      rw [div_mul_cancel_left₀ hT.ne', show s = r/L from rfl, inv_div]
    have hLabel : newtonShellLabel f T (T*s) = newtonShellLabel f L r := by
      simp only [newtonShellLabel, hRatio]
    have hLower : T ≤ (L/r)*(T*s) :=
      (div_le_iff₀ (mul_pos hT hs)).mp hRatio.le
    have hUpper : T*s ≤ max 1 s * T := by
      rw [mul_comm T s]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 s) hT.le
    simpa only [hLabel, w] using
      hGram hf hfW hy hW (le_refl e) j hj hb hbj hℓ
        ((div_le_iff₀ hs).mp hRadius) hLower hUpper ((div_le_iff₀ hs).mp hCost)
        (by simpa only [hRatio] using hMass) q hq
  have hDecay : Tendsto (fun T : ℝ => T^(-1+5/4096 : ℝ)) atTop (𝓝 0) := by
    rw [show (-1+5/4096 : ℝ) = -(4091/4096 : ℝ) by norm_num]
    exact tendsto_rpow_neg_atTop (by norm_num)
  constructor
  · simpa only [add_zero] using
      ge_of_tendsto (hDecay.const_add ((4*c.mass*a)^3)) (hBounds.mono fun _ h => h.1)
  · simpa only [add_zero, div_eq_mul_inv, mul_comm (b j)⁻¹] using
      ge_of_tendsto (hDecay.const_add ((b j)⁻¹ * (4*c.mass*a)^3)) (hBounds.mono fun _ h => h.2)

end QG.Scalar.Scattering
