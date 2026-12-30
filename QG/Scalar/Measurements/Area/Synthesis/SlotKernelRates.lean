import QG.Scalar.Measurements.Area.Synthesis.SlotAnalyticScale

/-! Absorption of the concrete geometric estimates into the slot radii. -/

noncomputable section

namespace QG.Scalar.Measurements.Area.Synthesis

theorem slot_geometric_absorb {a t : ℝ} (ha : 16 ≤ a) (ht : 12*a^2 ≤ t) :
    10*Real.exp (4*a)*Real.exp (-17*t/20) ≤ Real.exp (-7*t/10) := by
  have h10 : 10 ≤ Real.exp a := by linarith only [Real.add_one_le_exp a, ha]
  have hAux := mul_nonneg (show 0 ≤ a by linarith only [ha]) (show 0 ≤ a-16 by linarith only [ha])
  calc
    _ ≤ Real.exp a * Real.exp (4*a)*Real.exp (-17*t/20) := by gcongr
    _ = Real.exp (5*a-17*t/20) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [ht, ha, hAux])

theorem slot_geometric_pow_le_exp {a : ℝ} {q : ℕ} (ha : 16 ≤ a)
    (hs : 100*(a^(38*q+9 : ℕ))^7 ≤ Real.exp a) :
    a^q ≤ Real.exp a := by
  have ha₁ : 1 ≤ a := by linarith only [ha]
  let z := a^(38*q+9 : ℕ)
  have hz : 1 ≤ z := one_le_pow₀ ha₁
  calc
    _ ≤ z := pow_le_pow_right₀ ha₁ (by omega)
    _ ≤ z^7 := le_self_pow₀ hz (by decide)
    _ ≤ 100*z^7 := by linarith only [pow_nonneg (zero_le_one.trans hz) 7]
    _ ≤ _ := hs

end QG.Scalar.Measurements.Area.Synthesis
