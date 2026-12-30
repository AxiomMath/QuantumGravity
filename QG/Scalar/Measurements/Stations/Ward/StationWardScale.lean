import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSpatial

/-! Combining the high-index and spatial decay estimates for one column. -/

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The high-index estimate controls the large-index and bounded-scale
regions. In the remaining region the spatial decay pays for both powers. -/
theorem stationWardScale (N p J : ℕ) {A B R : ℝ} (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hr : 2 ≤ R) :
    ∃ C > (0:ℝ), ∀ {s q X ε : ℝ}, 2 ≤ s → 1 ≤ q → 0 ≤ X → 0 ≤ ε →
      q^(N+1)*X ≤ A*(1+s^2)^(J+1) →
      (R ≤ s → q ≤ (1+s^2)^(J+1) →
        X ≤ q^p * (B*(s⁻¹)^(2*((J+1)*(p+N))) + ε/q^p)) →
      X ≤ C/(q+s^2)^N + ε := by
  let d := (J+1)*(p+N)
  let U := 1+R^2
  let large := (2 : ℝ)^N * A
  let bounded := U^N * (A * U^(J+1))
  let spatial := B * ((2 : ℝ)^N * (2 : ℝ)^d)
  let C := large + bounded + spatial + 1
  have hLarge : 0 ≤ large := by dsimp only [large]; positivity
  have hBounded : 0 ≤ bounded := by dsimp only [bounded, U]; positivity
  have hSpatial : 0 ≤ spatial := by dsimp only [spatial]; positivity
  have hCLarge : large ≤ C := by dsimp only [C]; linarith only [hBounded, hSpatial]
  have hCBounded : bounded ≤ C := by dsimp only [C]; linarith only [hLarge, hSpatial]
  have hCSpatial : spatial ≤ C := by dsimp only [C]; linarith only [hLarge, hBounded]
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro s q X ε hs hq hX hε hIndex hFar
  let S := 1+s^2
  let P := S^(J+1)
  have hs₁ : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 2).trans hs
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hS : 1 ≤ S := le_add_of_nonneg_right (sq_nonneg _)
  have hSP : S ≤ P := by
    simpa only [pow_one] using pow_le_pow_right₀ hS (Nat.succ_le_succ (Nat.zero_le J))
  have hsP : s^2 ≤ P := (le_add_of_nonneg_left zero_le_one).trans hSP
  have hDen : 0 < (q+s^2)^N := pow_pos (add_pos_of_pos_of_nonneg hq₀ (sq_nonneg _)) _
  have hDivide {Y : ℝ} (hY : (q+s^2)^N * Y ≤ C) : Y ≤ C/(q+s^2)^N :=
    (le_div_iff₀ hDen).2 (by rwa [mul_comm])
  have hFirst {L price : ℝ} (hL : 0 ≤ L) (hSize : q+s^2 ≤ L*q)
      (hPrice : A*P ≤ price*q) : (q+s^2)^N * X ≤ L^N*price := by
    have hQPrice : q^N*X ≤ price := by
      apply (mul_le_mul_iff_right₀ hq₀).mp
      calc
        q*(q^N*X) = q^(N+1)*X := by rw [pow_succ]; ring
        _ ≤ A*P := hIndex
        _ ≤ price*q := hPrice
        _ = q*price := mul_comm _ _
    calc
      _ ≤ (L*q)^N*X := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (add_nonneg hq₀.le (sq_nonneg _)) hSize _) hX
      _ = L^N*(q^N*X) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hQPrice (pow_nonneg hL _)
  by_cases hIndexLarge : P ≤ q
  · have hSize : q+s^2 ≤ 2*q := by linarith only [hsP.trans hIndexLarge]
    have hPrice := mul_le_mul_of_nonneg_left hIndexLarge ha
    exact (hDivide ((hFirst (by norm_num) hSize hPrice).trans hCLarge)).trans
      (le_add_of_nonneg_right hε)
  by_cases hLargeScale : R ≤ s
  · have hqP : q ≤ P := (lt_of_not_ge hIndexLarge).le
    have hSize : q+s^2 ≤ 2*P := by linarith only [hqP, hsP]
    have hIndexPowers : (q+s^2)^N * q^p ≤ (2:ℝ)^N * S^d := by
      calc
        _ ≤ (2*P)^N * P^p :=
          mul_le_mul (pow_le_pow_left₀ (add_nonneg hq₀.le (sq_nonneg _)) hSize _)
            (pow_le_pow_left₀ hq₀.le hqP _) (pow_nonneg hq₀.le _)
            (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (hS.trans hSP))) _)
        _ = (2:ℝ)^N * (P^p * P^N) := by rw [mul_pow]; ring
        _ = _ := by rw [← pow_add, pow_mul]
    have hScale : S ≤ 2*s^2 := by
      dsimp only [S]
      linarith only [show 1 ≤ s^2 from one_le_pow₀ hs₁]
    have hCancel : S^d * (s⁻¹)^(2*d) ≤ (2:ℝ)^d := by
      calc
        _ ≤ (2*s^2)^d * (s⁻¹)^(2*d) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hS) hScale _)
            (by positivity)
        _ = _ := by
          rw [mul_pow, ← pow_mul, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs₀.ne'), mul_one]
    have hDecays :
        (q+s^2)^N * (q^p * (s⁻¹)^(2*d)) ≤ (2:ℝ)^N * (2:ℝ)^d := by
      rw [← mul_assoc]
      calc
        _ ≤ ((2:ℝ)^N * S^d) * (s⁻¹)^(2*d) :=
          mul_le_mul_of_nonneg_right hIndexPowers (by positivity)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hCancel (by positivity)
    have hMain : B * (q^p * (s⁻¹)^(2*d)) ≤ C/(q+s^2)^N := by
      apply hDivide
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hDecays hb).trans hCSpatial
    calc
      X ≤ q^p * (B*(s⁻¹)^(2*d) + ε/q^p) := hFar hLargeScale hqP
      _ = B * (q^p * (s⁻¹)^(2*d)) + ε := by
        rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hq₀.ne')]
        ring
      _ ≤ _ := add_le_add hMain le_rfl
  · have hR : s ≤ R := (lt_of_not_ge hLargeScale).le
    have hsR : s^2 ≤ R^2 := pow_le_pow_left₀ hs₀.le hR _
    have hSBound : S ≤ U := add_le_add le_rfl hsR
    have hSize : q+s^2 ≤ U*q := by
      calc
        _ ≤ q+R^2 := add_le_add le_rfl hsR
        _ ≤ q+R^2*q := add_le_add le_rfl (le_mul_of_one_le_right (sq_nonneg _) hq)
        _ = _ := by dsimp only [U]; ring
    have hPrice : A*P ≤ (A*U^(J+1))*q :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hS) hSBound _) ha).trans
        (le_mul_of_one_le_right (by dsimp only [U]; positivity) hq)
    exact (hDivide ((hFirst (by dsimp only [U]; positivity) hSize hPrice).trans hCBounded)).trans
      (le_add_of_nonneg_right hε)

end QG.Scalar.Measurements.Stations
