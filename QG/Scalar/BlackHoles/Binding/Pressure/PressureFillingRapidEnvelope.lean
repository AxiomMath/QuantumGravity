import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCalibratedCollars


/-! Scalar bounds for the rapid exterior estimate after the two inverses. -/

namespace QG.Scalar.Binding.PressureFillingRapidEnvelope

/-- The final window polar inverse bound is at most two in the attained
range's smallness regime. -/
theorem polarNorm_le_two {ε : ℝ} (hSmall : 2 * ε < 1) : (1 - ε)⁻¹ ≤ 2 := by
  have hDenominator : 0 < 1 - ε := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hDenominator]
  linarith

/-- Taking the single-particle tail at order `m + 43` and the collar tail at
order `m + 40` compensates for the cubic degree and the kinetic inverse. -/
theorem rapid_exterior_envelope (m : ℕ) {K degree D L spin pull H C : ℝ}
    (hK : 1 ≤ K) (hDegree : degree ≤ D * K ^ (3 : ℕ))
    (hL : 0 ≤ L) (hSpin : 0 ≤ spin) (hPull : 0 ≤ pull) (hH : 0 ≤ H) :
    (L * (degree * spin * (H * (K ^ (m + 43))⁻¹)) + C / K ^ (m + 40)) *
        (pull * K ^ (40 : ℕ) * 2) ≤
      (2 * pull * (L * D * spin * H + C)) / K ^ m := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hTail : 0 ≤ H * (K ^ (m + 43))⁻¹ := mul_nonneg hH (by positivity)
  have hProduct : degree * spin * (H * (K ^ (m + 43))⁻¹) ≤
      (D * K ^ (3 : ℕ)) * spin * (H * (K ^ (m + 43))⁻¹) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDegree hSpin) hTail
  have hSingle :
      (D * K ^ (3 : ℕ)) * spin * (H * (K ^ (m + 43))⁻¹) =
        D * spin * H / K ^ (m + 40) := by
    rw [show m + 43 = (m + 40) + 3 by omega, pow_add]
    field_simp [hKpos.ne']
  calc
    _ ≤ (L * ((D * K ^ (3 : ℕ)) * spin * (H * (K ^ (m + 43))⁻¹)) + C / K ^ (m + 40)) *
        (pull * K ^ (40 : ℕ) * 2) :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hProduct hL) le_rfl)
        (by positivity)
    _ = _ := by
      rw [hSingle, ← mul_div_assoc, ← add_div, pow_add]
      field_simp [hKpos.ne']

/-- The coefficient at each requested order depends only on the fixed
scalar bounds and tail constants at that order, uniformly over scale,
degree and all tails below those constants. -/
theorem uniform_rapid_exterior_envelope {D L spin pull : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hSpin : 0 ≤ spin) (hPull : 0 ≤ pull) (H C : ℕ → ℝ)
    (hH : ∀ m, 0 ≤ H m) (hC : ∀ m, 0 ≤ C m) :
    ∃ E : ℕ → ℝ, (∀ m, 0 ≤ E m) ∧
      ∀ m : ℕ, ∀ {K degree h c : ℝ}, 1 ≤ K → degree ≤ D * K ^ (3 : ℕ) →
        0 ≤ h → h ≤ H m → c ≤ C m →
        (L * (degree * spin * (h * (K ^ (m + 43))⁻¹)) + c / K ^ (m + 40)) *
            (pull * K ^ (40 : ℕ) * 2) ≤ E m / K ^ m := by
  refine ⟨fun m => 2 * pull * (L * D * spin * H m + C m), fun m =>
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (hH m)) (hC m)), ?_⟩
  intro m K degree h c hK hDegree hh hBound hc
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  calc
    _ ≤ 2 * pull * (L * D * spin * h + c) / K ^ m :=
      rapid_exterior_envelope m hK hDegree hL hSpin hPull hh
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hBound (by positivity)) hc)
        (by positivity)) (pow_nonneg hKpos.le _)

end QG.Scalar.Binding.PressureFillingRapidEnvelope
