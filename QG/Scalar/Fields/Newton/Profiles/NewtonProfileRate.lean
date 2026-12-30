import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform scalar bounds for the degree-eleven Newton profile expansion. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

set_option autoImplicit false

private theorem profile_scale_bound {C L w σ : ℝ}
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hσ : 0 ≤ σ) (hw : w ≤ L^σ) :
    L⁻¹ * (C*(1+w)) ≤ (2*C) * L^(σ-1) := by
  have hL₀ := zero_lt_one.trans_le hL
  calc
    _ ≤ L⁻¹ * (C*(L^σ + L^σ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (Real.one_le_rpow hL hσ) hw) hC) (inv_nonneg.mpr hL₀.le)
    _ = (2*C) * (L^σ * L⁻¹) := by ring
    _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hL₀, sub_eq_add_neg]

/-- The depth-eleven profile Taylor remainder decays as the inverse eighth
power of the displacement scale. Both profile polynomials together cost
at most the prescribed subpower, uniformly in the allowed stage and
weighted label norm. -/
theorem newton_profile_rate {C B η : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ j ≥ (0 : ℝ), j ≤ L^(min (1/128) (η/48) : ℝ) →
      ∀ w ≥ (0 : ℝ), w ≤ L^(1/4 : ℝ) →
        let D := C*(1+w)
        let M := B*j^12
        L⁻¹*D ≤ 1 ∧ M*(1+12*M)*(L⁻¹*D)^12 ≤ (L^8)⁻¹ ∧ (12*M)^2 ≤ L^η := by
  let K := B*(1+12*B)*(2*C)^12
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).eventually_ge_atTop (2*C),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13/16)).eventually_ge_atTop K,
    (tendsto_rpow_atTop (half_pos hη)).eventually_ge_atTop ((12*B)^2)]
    with L hL hC' hK hB'
  intro j hj hjL w hw hwL D M
  have hL₀ := zero_lt_one.trans_le hL
  have hC₀ := zero_le_one.trans hC
  have hScaled₀ : 0 ≤ L⁻¹*D :=
    mul_nonneg (inv_nonneg.mpr hL₀.le) (mul_nonneg hC₀ (by linarith))
  have hScaled : L⁻¹*D ≤ (2*C)*L^(-3/4 : ℝ) := by
    convert profile_scale_bound hC₀ hL (by norm_num : (0 : ℝ) ≤ 1/4) hwL using 1
    norm_num
  have hM₀ : 0 ≤ M := mul_nonneg hB (pow_nonneg hj _)
  have hj₁₂ : j^12 ≤ L^(3/32 : ℝ) := by
    calc
      _ ≤ (L^(1/128 : ℝ))^12 := pow_le_pow_left₀ hj
        (hjL.trans (Real.rpow_le_rpow_of_exponent_le hL (min_le_left _ _))) 12
      _ = _ := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
  have hM : M ≤ B*L^(3/32 : ℝ) := mul_le_mul_of_nonneg_left hj₁₂ hB
  have hFactor : 1+12*M ≤ (1+12*B)*L^(3/32 : ℝ) := by
    calc
      _ ≤ L^(3/32 : ℝ) + 12*(B*L^(3/32 : ℝ)) := add_le_add
        (Real.one_le_rpow hL (by norm_num)) (mul_le_mul_of_nonneg_left hM (by norm_num))
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      L⁻¹*D ≤ (2*C) * L^(-3/4 : ℝ) := hScaled
      _ ≤ L^(3/4 : ℝ) * L^(-3/4 : ℝ) :=
        mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hL₀.le _)
      _ = 1 := by rw [← Real.rpow_add hL₀]; norm_num
  · have hPow : ((2*C)*L^(-3/4 : ℝ))^12 = (2*C)^12 * L^(-9 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le]
      norm_num
    have hProduct : L^(3/32 : ℝ) * L^(3/32 : ℝ) * L^(-9 : ℝ) = L^(-141/16 : ℝ) := by
      rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
      norm_num
    calc
      M*(1+12*M)*(L⁻¹*D)^12 ≤
          (B*L^(3/32 : ℝ))*((1+12*B)*L^(3/32 : ℝ))*((2*C)*L^(-3/4 : ℝ))^12 := by
        exact mul_le_mul (mul_le_mul hM hFactor (by positivity) (by positivity))
          (pow_le_pow_left₀ hScaled₀ hScaled 12) (by positivity) (by positivity)
      _ = K * (L^(3/32 : ℝ) * L^(3/32 : ℝ) * L^(-9 : ℝ)) := by
        rw [hPow]
        dsimp only [K]
        ring
      _ = K * L^(-141/16 : ℝ) := by rw [hProduct]
      _ ≤ L^(13/16 : ℝ) * L^(-141/16 : ℝ) :=
        mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL₀.le _)
      _ = (L^8)⁻¹ := by
        rw [← Real.rpow_add hL₀, show (13/16 : ℝ) + (-141/16) = -(8 : ℝ) by norm_num,
          Real.rpow_neg hL₀.le, Real.rpow_ofNat]
  · have hj₂₄ : j^24 ≤ L^(η/2) := by
      calc
        _ ≤ (L^(η/48))^24 := pow_le_pow_left₀ hj
          (hjL.trans (Real.rpow_le_rpow_of_exponent_le hL (min_le_right _ _))) 24
        _ = _ := by
          rw [← Real.rpow_mul_natCast hL₀.le]
          congr 1
          push_cast
          ring
    calc
      (12*M)^2 = (12*B)^2 * j^24 := by
        dsimp only [M]
        rw [← mul_assoc, mul_pow, ← pow_mul]
      _ ≤ (12*B)^2 * L^(η/2) := mul_le_mul_of_nonneg_left hj₂₄ (sq_nonneg _)
      _ ≤ L^(η/2) * L^(η/2) :=
        mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg hL₀.le _)
      _ = L^η := by rw [← Real.rpow_add hL₀, add_halves]

/-- In the smaller stage and label range the cubic graph remainder of the
quadratic product has the stated decay in the displacement scale. -/
theorem newton_profile_small_jet_rate {C B : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ j ≥ (0 : ℝ), j ≤ L^(1/4096 : ℝ) →
      ∀ w ≥ (0 : ℝ), w ≤ L^(1/1024 : ℝ) →
        let D := C*(1+w)
        let M := B*j^12
        (((11 : ℝ)+4)*(11+7)+12) * M^2 * (L⁻¹*D)^3 ≤ L^(-3+1/64 : ℝ) := by
  let K := (((11 : ℝ)+4)*(11+7)+12) * B^2 * (2*C)^3
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/1024)).eventually_ge_atTop K]
    with L hL hK
  intro j hj hjL w hw hwL D M
  have hL₀ := zero_lt_one.trans_le hL
  have hC₀ := zero_le_one.trans hC
  have hScaled₀ : 0 ≤ L⁻¹*D :=
    mul_nonneg (inv_nonneg.mpr hL₀.le) (mul_nonneg hC₀ (by linarith))
  have hScaled : L⁻¹*D ≤ (2*C)*L^(-1023/1024 : ℝ) := by
    convert profile_scale_bound hC₀ hL (by norm_num : (0 : ℝ) ≤ 1/1024) hwL using 1
    norm_num
  have hM₀ : 0 ≤ M := mul_nonneg hB (pow_nonneg hj _)
  have hM : M ≤ B*L^(3/1024 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hB
    calc
      j^12 ≤ (L^(1/4096 : ℝ))^12 := pow_le_pow_left₀ hj hjL 12
      _ = L^(3/1024 : ℝ) := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
  have hPowers : (L^(3/1024 : ℝ))^2 * (L^(-1023/1024 : ℝ))^3 = L^(-3063/1024 : ℝ) := by
    rw [← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_add hL₀]
    norm_num
  calc
    _ ≤ (((11 : ℝ)+4)*(11+7)+12) * (B*L^(3/1024 : ℝ))^2 * ((2*C)*L^(-1023/1024 : ℝ))^3 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM₀ hM 2) (by norm_num))
        (pow_le_pow_left₀ hScaled₀ hScaled 3) (by positivity) (by positivity)
    _ = K * ((L^(3/1024 : ℝ))^2 * (L^(-1023/1024 : ℝ))^3) := by
      rw [mul_pow, mul_pow]
      dsimp only [K]
      ring
    _ = K * L^(-3063/1024 : ℝ) := by rw [hPowers]
    _ ≤ L^(7/1024 : ℝ) * L^(-3063/1024 : ℝ) :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL₀.le _)
    _ = L^(-3+1/64 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Fields
