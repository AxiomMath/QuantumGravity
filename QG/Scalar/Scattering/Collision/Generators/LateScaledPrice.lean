import QG.Scalar.Scattering.Collision.Generators.FullHardStationary

/-! Uniform scale price for bounded-length paired products. -/

noncomputable section

namespace QG.Scalar.Scattering

open private scaleLogBound from QG.Scalar.Scattering.Collision.Generators.FullHardStationary

/-- A fixed gate dilation and all lengths through twice the Taylor order
share the same price in the packet scale. -/
theorem late_scaled_price (D : ℝ) (hD : 0 ≤ D) (q k d n : ℕ) {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ a : ℝ, 0 < a → ∀ i : ℕ, i ≤ 2 * k → ∀ u v : ℝ,
      0 ≤ u → u ≤ M → 0 ≤ v → v ≤ M →
        ((n : ℝ) * (D * (1 + |Real.log (a * ρ)|) ^ q)) ^ i * (a * ρ) ^ d * u * v ≤
          C * a ^ d * (1 + |Real.log a|) ^ (q * (2 * k)) := by
  let K := 1 + (n : ℝ) * D
  have hK : 1 ≤ K := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let C := K ^ (2 * k) * (ρ ^ d * (1 + |Real.log ρ|) ^ (q * (2 * k))) * M ^ 2
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro a ha i hi u v hu huM hv hvM
  let L := 1 + |Real.log (a * ρ)|
  have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hbase : 1 ≤ K * L ^ q :=
    (one_le_pow₀ hL).trans (le_mul_of_one_le_left (pow_nonneg hL₀ _) hK)
  have hcoeff : ((n : ℝ) * (D * L ^ q)) ^ i ≤ K ^ (2 * k) * L ^ (q * (2 * k)) := by
    have hle : (n : ℝ) * (D * L ^ q) ≤ K * L ^ q := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hL₀ _)
    calc
      _ ≤ (K * L ^ q) ^ i := pow_le_pow_left₀ (by positivity) hle _
      _ ≤ (K * L ^ q) ^ (2 * k) := pow_le_pow_right₀ hbase hi
      _ = _ := by rw [mul_pow, pow_mul L q (2 * k)]
  calc
    _ ≤ (K ^ (2 * k) * L ^ (q * (2 * k))) * (a * ρ) ^ d * M * M :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (by positivity)) huM hu
        (by positivity)) hvM hv (by positivity)
    _ = K ^ (2 * k) * ((a * ρ) ^ d * L ^ (q * (2 * k))) * M ^ 2 := by ring
    _ ≤ K ^ (2 * k) * (ρ ^ d * (1 + |Real.log ρ|) ^ (q * (2 * k)) *
        (a ^ d * (1 + |Real.log a|) ^ (q * (2 * k)))) * M ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (scaleLogBound hρ ha (q * (2 * k)) d) (pow_nonneg hK₀ _))
        (sq_nonneg M)
    _ = _ := by dsimp only [C]; ring

end QG.Scalar.Scattering
