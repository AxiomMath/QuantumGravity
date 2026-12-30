import QG.Scalar.Fields.Newton.Profiles.NewtonColourCharge
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization

/-! The capped small-leg charge dominates the count in an enlarged annulus. -/

open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition

set_option autoImplicit false

/-- Each leg in the annulus contributes at least the square of the
smaller frequency and cap floor. -/
theorem newtonColourCharge_annulus (c : Constants) {B s ℓ : ℝ}
    (hs : 0 < s) (hℓ : 1 ≤ ℓ) (hUpper : c.length * (6 / s) ≤ (Real.sqrt B)⁻¹)
    (n : ℕ) (k : Shell n) :
    (min c.length 1 / (24 * s * ℓ)) ^ 2 *
        (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
          (wickVertexDyadic_annulus_measurable _ _)).value n k ≤
      (newtonColourCharge c B (1 / s)).value n k := by
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hDenLower : s ≤ 24 * s * ℓ := calc
    s ≤ 24 * s := by linarith
    _ ≤ 24 * s * ℓ := le_mul_of_one_le_right (by positivity) hℓ
  have hDen : 0 < 24 * s * ℓ := hs.trans_le hDenLower
  have hFloor : 0 ≤ min c.length 1 / (24 * s * ℓ) :=
    div_nonneg (le_min hLength zero_le_one) hDen.le
  have hCap : min c.length 1 / (24 * s * ℓ) ≤ 1 / s :=
    (div_le_div_of_nonneg_right (min_le_right _ _) hDen.le).trans
      (div_le_div_of_nonneg_left zero_le_one hs hDenLower)
  simp only [relativeEntry_countBandNumber, newtonColourCharge, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : k i ∈ wickVertexDyadic_annulus s ℓ
  · have hKept : frequency c (k i) ≤ (Real.sqrt B)⁻¹ :=
      (mul_le_mul_of_nonneg_left hi.2 hLength).trans hUpper
    have hFreq : min c.length 1 / (24 * s * ℓ) ≤ frequency c (k i) := calc
      _ ≤ c.length / (24 * s * ℓ) := div_le_div_of_nonneg_right (min_le_left _ _) hDen.le
      _ ≤ frequency c (k i) := by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_left hi.1 hLength
    rw [ite_eq_left hi, mul_one, ite_eq_left hKept]
    exact le_min (pow_le_pow_left₀ hFloor hFreq 2) (pow_le_pow_left₀ hFloor hCap 2)
  · rw [ite_eq_right hi, mul_zero]
    split_ifs
    · exact le_min (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl

end QG.Scalar.Fields
