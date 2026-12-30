import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFuture

/-! The least past threshold has a uniform cost of order `1 + δ` for
each prescribed `δ > 0`. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredCalibration

open private exists_past_threshold from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFuture

set_option autoImplicit false

private def priceExponent (m : ℕ) : ℕ := m*m + 6*m + 2

private theorem price_le_pow {b : ℝ} {m : ℕ} (hm : 2 ≤ m) (hb : b < (2 : ℝ)^(m*m-m)) :
    (((m*m : ℕ) : ℝ) + 2) * (b + (2 : ℝ)^((m+1)^2)) ≤ (2 : ℝ)^priceExponent m := by
  have step (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₁ : (((m*m : ℕ) : ℝ) + 2) ≤ (2 : ℝ)^(2*m) := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ ≤ ((m : ℝ)+1)^2 := by push_cast; nlinarith
      _ ≤ ((2 : ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) (step m) 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have h₂ : b + (2 : ℝ)^((m+1)^2) ≤ (2 : ℝ)^((m+1)^2+1) := by
    have hex : m*m-m ≤ (m+1)^2 := by
      calc
        _ ≤ m*m := Nat.sub_le _ _
        _ = m^2 := by ring
        _ ≤ (m+1)^2 := Nat.pow_le_pow_left (by omega) _
    have hb' := hb.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hex)
    rw [pow_succ (2 : ℝ) ((m+1)^2), mul_two]
    exact add_le_add hb' le_rfl
  calc
    _ ≤ (2 : ℝ)^(2*m) * (2 : ℝ)^((m+1)^2+1) :=
      (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
        (mul_le_mul_of_nonneg_right h₁ (by positivity))
    _ = (2 : ℝ)^(2*m+((m+1)^2+1)) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      have hex : 2*m+((m+1)^2+1) = m*m+4*m+2 := by ring
      rw [hex, priceExponent]
      omega

theorem exists_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 0 ≤ b → ∃ m : ℕ, 2 ≤ m ∧ b < (2 : ℝ)^(m*m-m) ∧
      (((m*m : ℕ) : ℝ) + 2) * (b + (2 : ℝ)^((m+1)^2)) ≤ C * (1+b)^(1+δ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (18/δ)
  let M := max 6 N
  let C := (2 : ℝ)^priceExponent M
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  refine ⟨C, hC, fun b hb => ?_⟩
  have hex := exists_past_threshold b
  let m := Nat.find hex
  have hm : 2 ≤ m ∧ b < (2 : ℝ)^(m*m-m) := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2, (price_le_pow hm.1 hm.2).trans ?_⟩
  have hnonneg : 0 ≤ 1+δ := by positivity
  have hrpow : 1 ≤ (1+b)^(1+δ) := Real.one_le_rpow (by linarith) hnonneg
  by_cases h : m ≤ M
  · have hExp : priceExponent m ≤ priceExponent M := by
      unfold priceExponent
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul_left 6 h)) _
    exact (pow_le_pow_right₀ (by norm_num) hExp).trans (le_mul_of_one_le_right (by positivity) hrpow)
  have hm6 : 6 ≤ m := (le_max_left 6 N).trans (by omega)
  have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_right 6 N).trans (by omega))
  have hmδ : 18 ≤ δ * (m : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hN.trans hNm)
  let a := m-1
  have ha : 2 ≤ a := by dsimp [a]; omega
  have ham : a < m := by dsimp [a]; omega
  have hPrev : (2 : ℝ)^(a*a-a) ≤ b := le_of_not_gt fun hlt =>
    Nat.find_min hex ham ⟨ha, hlt⟩
  have ha_cast : (a : ℝ) = (m : ℝ) - 1 := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hPrev_cast : ((a*a-a : ℕ) : ℝ) = (m : ℝ)^2 - 3*(m : ℝ) + 2 := by
    rw [Nat.cast_sub (Nat.le_mul_self a), Nat.cast_mul, ha_cast]
    ring
  have hHalf : (m : ℝ)^2 / 2 ≤ ((a*a-a : ℕ) : ℝ) := by
    have hm6' : (6 : ℝ) ≤ m := by exact_mod_cast hm6
    rw [hPrev_cast]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hm6')]
  have hAbsorb : 9 * (m : ℝ) ≤ δ * ((a*a-a : ℕ) : ℝ) := calc
    _ = 18 * ((m : ℝ)/2) := by ring
    _ ≤ (δ * (m : ℝ)) * ((m : ℝ)/2) := mul_le_mul_of_nonneg_right hmδ (by positivity)
    _ = δ * ((m : ℝ)^2/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hHalf hδ.le
  have hOrder : (priceExponent m : ℝ) ≤ (1+δ) * ((a*a-a : ℕ) : ℝ) := calc
    _ = ((a*a-a : ℕ) : ℝ) + 9 * (m : ℝ) := by
      simp only [priceExponent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hPrev_cast]
      ring
    _ ≤ _ := by linarith only [hAbsorb]
  calc
    _ = (2 : ℝ)^(priceExponent m : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ)^((1+δ) * ((a*a-a : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hOrder
    _ = ((2 : ℝ)^(a*a-a))^(1+δ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
    _ ≤ (1+b)^(1+δ) := Real.rpow_le_rpow (by positivity) (by linarith only [hPrev]) hnonneg
    _ ≤ C * (1+b)^(1+δ) := le_mul_of_one_le_left (by positivity) hC

end QG.Scalar.Integration.RegisteredCalibration
