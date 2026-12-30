import QG.Scalar.Laboratory.Communication.Probes.ListControl

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem logTail_split {ρ : ℝ} (hρ : 2 ≤ ρ) (k : Space3) :
    logTail k ≤ 6 * (1 + Real.log ρ) * radialTail k ∨
    logTail k ≤ 8 * ρ^(-3 : ℤ) * weightedTail k := by
  let x : ℝ := 2 + 2 / ‖k‖
  have hx : 0 < x := by
    dsimp only [x]
    positivity
  have hρpos : 0 < ρ := (by norm_num : (0 : ℝ) < 2).trans_le hρ
  have hLog := Real.log_le_sub_one_of_pos (div_pos hx (pow_pos hρpos 3))
  rw [Real.log_div hx.ne' (pow_ne_zero 3 hρpos.ne'), Real.log_pow] at hLog
  have hRadial := (radialTail_pos k).le
  have hWeighted : x * radialTail k ≤ 4 * weightedTail k := by
    by_cases hk : ‖k‖ ≤ 2
    · have hShell : shellMajorant 0 k = 1 / ‖k‖ := by simp [shellMajorant, hk]
      calc
        x * radialTail k = 2 * radialTail k + (2 / ‖k‖) * radialTail k := by
          simp only [x, add_mul]
        _ ≤ 2 * radialTail k + 2 / ‖k‖ :=
          add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (radialTail_le_one k))
        _ ≤ 4 * weightedTail k := by
          rw [weightedTail, hShell, div_eq_mul_inv, one_div]
          linarith only [hRadial, inv_nonneg.mpr (norm_nonneg k)]
    · have hk' : 2 < ‖k‖ := lt_of_not_ge hk
      have hDiv : (2 : ℝ) / ‖k‖ ≤ 1 := (div_le_one ((by norm_num : (0 : ℝ) < 2).trans hk')).mpr hk'.le
      have hx' : x ≤ 3 := by
        dsimp only [x]
        linarith only [hDiv]
      calc
        x * radialTail k ≤ 3 * radialTail k := mul_le_mul_of_nonneg_right hx' hRadial
        _ ≤ 4 * weightedTail k := by
          rw [weightedTail]
          linarith only [hRadial, shellMajorant_nonneg 0 k]
  have hBound : logTail k ≤ 3 * (1 + Real.log ρ) * radialTail k +
      4 * ρ ^ (-3 : ℤ) * weightedTail k := by
    have hPower : ρ ^ (-3 : ℤ) = (ρ ^ (3 : ℕ))⁻¹ := by simp only [zpow_neg, zpow_ofNat]
    change (1 + Real.log x) * radialTail k ≤ _
    calc
      _ ≤ (x / ρ ^ (3 : ℕ) + 3 * Real.log ρ) * radialTail k :=
        mul_le_mul_of_nonneg_right (by linarith only [hLog]) hRadial
      _ = 3 * Real.log ρ * radialTail k + ρ ^ (-3 : ℤ) * (x * radialTail k) := by
        rw [hPower, div_eq_mul_inv]
        ring
      _ ≤ _ := by
        have hScaled := mul_le_mul_of_nonneg_left hWeighted (zpow_nonneg hρpos.le (-3))
        linarith only [hRadial, hScaled]
  by_cases hFirst : logTail k ≤ 6 * (1 + Real.log ρ) * radialTail k
  · exact Or.inl hFirst
  · exact Or.inr (by linarith only [hBound, lt_of_not_ge hFirst])

end QG.Scalar.Measurements.Laboratory
