import QG.Scalar.Measurements.Stations.Waves.StationWaveSeparated
import QG.Scalar.Measurements.Stations.Ward.StationWardBand

/-! Weighted radial norms on a band comparable to the clock frequencies. -/

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardComparable {R H C : ℝ} (hR : 1 < R) (hH : 1 ≤ H) (hC : 0 ≤ C)
    (S : Finset (ModeIndex × ℤ)) (r : ModeIndex × ℤ → ℝ)
    (y u d : ModeIndex × ℤ → RealFrameAmbient)
    (up : ∀ i ∈ S, ∀ᵐ p ∂(volume : Measure Space3),
      u i p = Real.sqrt (1+‖p‖) • y i p)
    (down : ∀ i ∈ S, ∀ᵐ p ∂(volume : Measure Space3),
      d i p = (Real.sqrt (1+‖p‖))⁻¹ • y i p)
    (inBand : ∀ i ∈ S, 1+|(i.2:ℝ)| ∈ Ico H (R*H))
    (price : ‖∑ i ∈ S, y i‖^2 ≤ C/H * ∑ i ∈ S, (r i)^2) :
    ‖stationWardBand (H/R) (R^2*H) (∑ i ∈ S, u i)‖^2 ≤ R^2*C * ∑ i ∈ S, (r i)^2 ∧
    ‖stationWardBand (H/R) (R^2*H) (∑ i ∈ S, d i)‖^2 ≤
      R^3*C * ∑ i ∈ S, (r i / (1+|(i.2:ℝ)|))^2 := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hLower : 0 < H/R := div_pos hHpos hRpos
  have hUpper : 0 ≤ R^2*H := mul_nonneg (sq_nonneg R) hHpos.le
  have hWeightedSum (f : ModeIndex × ℤ → RealFrameAmbient) (w : Space3 → ℝ)
      (hf : ∀ i ∈ S, ∀ᵐ p ∂(volume : Measure Space3), f i p = w p • y i p) :
      ∀ᵐ p ∂(volume : Measure Space3), (∑ i ∈ S, f i) p = w p • (∑ i ∈ S, y i) p := by
    filter_upwards [Lp.coeFn_finsetSum S f, Lp.coeFn_finsetSum S y,
      (Filter.eventually_all_finset S).mpr hf] with p hF hY hp
    simp only [hF, hY, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl hp
  have hUp :
      ‖stationWardBand (H/R) (R^2*H) (∑ i ∈ S, u i)‖ ≤
        Real.sqrt (R^2*H) * ‖∑ i ∈ S, y i‖ := by
    apply stationWardBand_bound (Real.sqrt_nonneg _)
    filter_upwards [hWeightedSum u (fun p => Real.sqrt (1+‖p‖)) up] with p hp hBand
    rw [hp, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hBand.2.le) (norm_nonneg _)
  have hDown :
      ‖stationWardBand (H/R) (R^2*H) (∑ i ∈ S, d i)‖ ≤
        (Real.sqrt (H/R))⁻¹ * ‖∑ i ∈ S, y i‖ := by
    apply stationWardBand_bound (inv_nonneg.mpr (Real.sqrt_nonneg _))
    filter_upwards [hWeightedSum d (fun p => (Real.sqrt (1+‖p‖))⁻¹) down] with p hp hBand
    have hRadius : 0 < 1+‖p‖ := hLower.trans_le hBand.1
    rw [hp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (Real.sqrt_pos.2 hRadius) (Real.sqrt_pos.2 hLower)).2
        (Real.sqrt_le_sqrt hBand.1)) (norm_nonneg _)
  have hClock :
      (∑ i ∈ S, (r i)^2) ≤ (R*H)^2 * ∑ i ∈ S, (r i / (1+|(i.2:ℝ)|))^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hK : 0 < 1+|(i.2:ℝ)| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
    calc
      (r i)^2 = (1+|(i.2:ℝ)|)^2 * (r i / (1+|(i.2:ℝ)|))^2 := by
        field_simp [hK.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hK.le (inBand i hi).2.le 2) (sq_nonneg _)
  have hUpConstant : (Real.sqrt (R^2*H))^2 * (C/H) = R^2*C := by
    rw [Real.sq_sqrt hUpper]
    field_simp [hHpos.ne']
  have hDownConstant : (Real.sqrt (H/R))⁻¹ ^ 2 * (C/H) * (R*H)^2 = R^3*C := by
    rw [inv_pow, Real.sq_sqrt hLower.le]
    field_simp [hRpos.ne', hHpos.ne']
  have hPriceClock :
      ‖∑ i ∈ S, y i‖^2 ≤ C/H * ((R*H)^2 * ∑ i ∈ S, (r i / (1+|(i.2:ℝ)|))^2) :=
    price.trans (mul_le_mul_of_nonneg_left hClock (div_nonneg hC hHpos.le))
  constructor
  · calc
      _ ≤ (Real.sqrt (R^2*H) * ‖∑ i ∈ S, y i‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hUp 2
      _ ≤ (Real.sqrt (R^2*H))^2 * (C/H * ∑ i ∈ S, (r i)^2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left price (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, hUpConstant]
  · calc
      _ ≤ ((Real.sqrt (H/R))⁻¹ * ‖∑ i ∈ S, y i‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hDown 2
      _ ≤ (Real.sqrt (H/R))⁻¹ ^ 2 * (C/H * ((R*H)^2 *
          ∑ i ∈ S, (r i / (1+|(i.2:ℝ)|))^2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hPriceClock (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hDownConstant]

end QG.Scalar.Measurements.Stations
