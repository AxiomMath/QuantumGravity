import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialHardy

/-! Comparison of the two energy conventions for the lowest radial modes. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_low_orders {B : ℝ} (hb : 0 < B) {F : Profile} (hF : energyDomain true B F) :
    energyDomain false B F ∧
      (energyForm false B F).toReal ≤ (energyForm true B F).toReal ∧
      (energyForm true B F).toReal ≤ 9 * (energyForm false B F).toReal := by
  let density (n : ℕ) (j : ModeIndex) (t : ℝ) : ℝ :=
    (deriv (F j) t)^2 + (n : ℝ) * (n+1) * (F j t / t)^2
  let modeEnergy (positive : Bool) (j : ModeIndex) : ℝ≥0∞ :=
    ∫⁻ t in Ioo 0 B, ENNReal.ofReal (density (order positive j) j t)
  have hOrder (j : ModeIndex) : order false j ≤ order true j := by
    by_cases h₀ : j.degree = 0
    · simp [order, h₀]
    · by_cases h₁ : j.degree = 1 <;> simp [order, h₀, h₁]
  have hLower : energyForm false B F ≤ energyForm true B F := by
    change (∑' j, modeEnergy false j) ≤ ∑' j, modeEnergy true j
    refine ENNReal.tsum_le_tsum fun j => lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
    dsimp only [density]
    have hn : (order false j : ℝ) ≤ (order true j : ℝ) := by exact_mod_cast hOrder j
    gcongr
  have hModeUpper (j : ModeIndex) : modeEnergy true j ≤ 9 * modeEnergy false j := by
    by_cases h₀ : j.degree = 0
    · have hHardy := faceRadial_energy_le hb (hF.2.1 j) ((hF.1.1 j).2 0 (by simp))
        (hF.1.1 j).1 1
      norm_num [modeEnergy, density, order, h₀] at hHardy ⊢
      exact hHardy
    · by_cases h₁ : j.degree = 1
      · have hSix : modeEnergy true j ≤ 6 * modeEnergy false j := by
          change _ ≤ 6 * ∫⁻ t in Ioo 0 B, ENNReal.ofReal (density (order false j) j t)
          rw [← lintegral_const_mul' 6 _ (by norm_num)]
          apply lintegral_mono
          intro t
          change ENNReal.ofReal (density (order true j) j t) ≤
            6 * ENNReal.ofReal (density (order false j) j t)
          rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
          apply ENNReal.ofReal_le_ofReal
          norm_num [density, order, h₀, h₁]
          nlinarith only [sq_nonneg (deriv (F j) t)]
        exact hSix.trans (mul_le_mul_of_nonneg_right (by norm_num) bot_le)
      · have he : order true j = order false j := by simp [order, h₀, h₁]
        have hSame : modeEnergy true j = modeEnergy false j := by simp [modeEnergy, he]
        rw [hSame]
        exact le_mul_of_one_le_left bot_le (by norm_num)
  have hUpper : energyForm true B F ≤ 9 * energyForm false B F := by
    change (∑' j, modeEnergy true j) ≤ 9 * ∑' j, modeEnergy false j
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hModeUpper
  have hFinite : energyForm false B F < ⊤ := hLower.trans_lt hF.2.2
  refine ⟨⟨hF.1, hF.2.1, hFinite⟩, ENNReal.toReal_mono hF.2.2.ne hLower, ?_⟩
  have hProduct : 9 * energyForm false B F ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hFinite.ne
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using ENNReal.toReal_mono hProduct hUpper

end QG.Scalar.Fields
