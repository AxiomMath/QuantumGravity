import QG.Scalar.BlackHoles.Records.Histories.ThermalContactLaw
import Mathlib.Analysis.SpecificLimits.Normed

/-! Falling factorials of the outgoing geometric occupation at one
conditional contact. The tail estimates retain the unnormalized loss
at a finite number cutoff. -/

noncomputable section

namespace QG.Scalar.Evaporation

open QG.Scalar.Records

/-- The exact factorial moment on the whole occupation alphabet, including
vacuum. The measure on the natural counts has masses ((1-q)q^n). -/
theorem geometricOccupation_factorial_moment {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * geometricOccupationWeight q n)
      ((k.factorial : ℝ) * (q / (1 - q)) ^ k) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq₀]
  have hd : 1 - q ≠ 0 := (sub_pos.mpr hq₁).ne'
  convert (hasSum_descFactorial_mul_geometric_of_norm_lt_one k hnorm).mul_left (1 - q) using 1
  · funext n
    simp only [geometricOccupationWeight]
    ring
  · rw [div_pow, pow_succ]
    field_simp [hd]

/-- Independent thinning preserves the same factorial law with the
transmitted mean. This uses the full count law of the thermal contact. -/
theorem thinnedOccupation_factorial_moment {q T : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hT : T ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ) *
      thinnedOccupationWeight T (geometricOccupationWeight q) n)
      ((k.factorial : ℝ) * (T * (q / (1 - q))) ^ k) := by
  let u := thinnedGeometricParameter q T
  have hd : 0 < 1 - q * (1 - T) := by nlinarith [mul_nonneg hq₀ hT.1]
  have hu₀ : 0 ≤ u := div_nonneg (mul_nonneg hq₀ hT.1) hd.le
  have hu₁ : u < 1 := (div_lt_one hd).mpr (by nlinarith)
  have hratio : u / (1 - u) = T * (q / (1 - q)) := by
    have he : 1 - u = (1 - q)/(1 - q * (1 - T)) := by
      dsimp [u, thinnedGeometricParameter]
      field_simp [hd.ne']
      ring
    rw [he]
    dsimp [u, thinnedGeometricParameter]
    field_simp [(sub_pos.mpr hq₁).ne', hd.ne']
  simpa only [thinnedOccupationWeight_geometric hq₀ hq₁ hT.1 hT.2, ← hratio] using
    geometricOccupation_factorial_moment hu₀ hu₁ k

private theorem count_mul_factorial (n k : ℕ) :
    (n : ℝ) * (n.descFactorial k : ℝ) =
      (n.descFactorial (k + 1) : ℝ) + k * (n.descFactorial k : ℝ) := by
  by_cases hk : k ≤ n
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk]
    ring
  · have hl : n < k := Nat.lt_of_not_ge hk
    simp [Nat.descFactorial_of_lt hl]

/-- The factorial moment of the number-cap tail is controlled by one
higher moment, uniformly down to zero occupation. -/
theorem geometricOccupation_factorial_tail_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (k N : ℕ) (hN : 0 < N) :
    (∑' n : ℕ, if N ≤ n then (n.descFactorial k : ℝ) * geometricOccupationWeight q n else 0) ≤
      ((k + 1).factorial * (q / (1 - q)) ^ (k + 1) +
        k * (k.factorial * (q / (1 - q)) ^ k)) / N := by
  let m (l n : ℕ) := (n.descFactorial l : ℝ) * geometricOccupationWeight q n
  have hsum (l : ℕ) := geometricOccupation_factorial_moment hq₀ hq₁ l
  have hm (l n : ℕ) : 0 ≤ m l n :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sub_nonneg.mpr hq₁.le) (pow_nonneg hq₀ _))
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum' := ((hsum (k + 1)).add ((hsum k).mul_left (k : ℝ))).div_const (N : ℝ)
  have hdom (n : ℕ) : (if N ≤ n then m k n else 0) ≤ (m (k + 1) n + k * m k n) / N := by
    have he : m (k + 1) n + k * m k n = n * m k n := by
      dsimp only [m]
      rw [← mul_assoc, ← add_mul, ← count_mul_factorial, mul_assoc]
    rw [he]
    split_ifs with hn
    · exact (le_div_iff₀ hN').mpr (by
        rw [mul_comm (m k n)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (hm k n))
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hm k n)) hN'.le
  have hsmall : Summable (fun n : ℕ => if N ≤ n then m k n else 0) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> first | exact hm k n | exact le_rfl) hdom hsum'.summable
  change (∑' n : ℕ, if N ≤ n then m k n else 0) ≤ _
  exact (hsmall.tsum_le_tsum hdom hsum'.summable).trans_eq hsum'.tsum_eq

end QG.Scalar.Evaporation
