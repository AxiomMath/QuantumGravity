import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix

/-! Near-dyad bounds and dilation for the diagonal capped square charge. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem broad_near_diagonal (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {s j : ℝ}, l^(98/100 : ℝ) ≤ s → s ≤ l^(102/100 : ℝ) →
      3 ≤ j → j ≤ 1 + Real.log (1 + s) →
      ∀ t : ℝ, (t = l / s ∨ t = j^32 * l / s) → ∀ {n : ℕ} (k : Shell n),
      let q := ∑ i, min (frequency c (k i)^2) (t^2)
      0 ≤ q ∧ q ≤ l^(21/1000 : ℝ) * (freeTotal c.hbar k).1 := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hSq : Tendsto (fun l : ℝ => l^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSq.eventually
    (broad_radius_log_power 32 (show (0 : ℝ) < 1/2000 by norm_num) hMass)] with l hl hLog
  intro s j hsMin hsMax hj hjMax t ht n k q
  have hl₀ := zero_lt_one.trans_le hl
  have hs₀ : 0 < s := (Real.rpow_pos_of_pos hl₀ _).trans_le hsMin
  have hj₁ : 1 ≤ j := by linarith
  have hRadiusSq : l^(102/100 : ℝ) ≤ l^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hjL : j ≤ 2 + Real.log (1 + l^2) := by
    linarith only [hjMax, Real.log_le_log (show 0 < 1 + s by positivity)
      (show 1 + s ≤ 1 + l^2 by linarith [hsMax.trans hRadiusSq])]
  have hjPow : j^32 ≤ c.mass * l^(1/1000 : ℝ) := calc
    _ ≤ (2 + Real.log (1 + l^2))^32 := pow_le_pow_left₀ (zero_le_one.trans hj₁) hjL 32
    _ ≤ c.mass * (l^2)^(1/2000 : ℝ) := hLog
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hl₀.le]; norm_num
  have hRatio : l / s ≤ l^(2/100 : ℝ) := calc
    _ ≤ l / l^(98/100 : ℝ) := div_le_div_of_nonneg_left hl₀.le (Real.rpow_pos_of_pos hl₀ _) hsMin
    _ = l^(1 : ℝ) / l^(98/100 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hl₀]; norm_num
  have ht₀ : 0 ≤ t := by
    rcases ht with rfl | rfl <;> positivity
  have htMax : t ≤ c.mass * l^(21/1000 : ℝ) := calc
    _ ≤ j^32 * (l / s) := by
      rcases ht with rfl | rfl
      · exact le_mul_of_one_le_left (div_nonneg hl₀.le hs₀.le) (one_le_pow₀ hj₁)
      · rw [mul_div_assoc]
    _ ≤ (c.mass * l^(1/1000 : ℝ)) * l^(2/100 : ℝ) :=
      mul_le_mul hjPow hRatio (div_nonneg hl₀.le hs₀.le) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hl₀]; norm_num
  constructor
  · exact Finset.sum_nonneg fun i _ => le_min (sq_nonneg (frequency c (k i))) (sq_nonneg t)
  · rw [freeTotal_time, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hω : 0 ≤ frequency c (k i) := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    calc
      _ ≤ t * frequency c (k i) := by
        rcases le_total (frequency c (k i)) t with h | h
        · exact (min_le_left ..).trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right h hω)
        · exact (min_le_right ..).trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left h ht₀)
      _ ≤ (c.mass * l^(21/1000 : ℝ)) * frequency c (k i) := mul_le_mul_of_nonneg_right htMax hω
      _ = _ := by rw [← mass_mul_frequency]; ring

theorem broad_near_scaled (c : Constants) {l : ℝ} (hl : 0 < l) (t : ℝ) {n : ℕ} (k : Shell n) :
    (∑ i, min (frequency c (l⁻¹ • k i)^2) ((t / l)^2)) =
      (l^2)⁻¹ * ∑ i, min (frequency c (k i)^2) (t^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hFreq : frequency c (l⁻¹ • k i) = l⁻¹ * frequency c (k i) := by
    unfold frequency
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le]
    ring
  rw [hFreq, div_eq_mul_inv, mul_comm t, mul_pow, mul_pow, inv_pow,
    mul_min_of_nonneg _ _ (inv_nonneg.mpr (sq_nonneg l))]

end QG.Scalar.Dynamics.Radiation
