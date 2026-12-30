import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
import QG.Scalar.Fields.Occupation.Rounding

/-! Rounded-cost estimates based on the physical main and outside frequencies. -/

noncomputable section

open Filter Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

variable {c : Constants}

private theorem responseBand_outside_nonneg (c : Constants) {I : Set ℝ} {n : ℕ} (k : Shell n) :
    0 ≤ (responseBandSums c I k).1 := by
  change 0 ≤ ∑ i, if frequency c (k i) ∈ I then 0 else frequency c (k i)
  refine Finset.sum_nonneg (fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · exact frequency_nonneg c (k i)

private theorem responseBand_outside_single (c : Constants) {I : Set ℝ} {n : ℕ}
    (k : Shell n) (j : Fin n) (hj : frequency c (k j) ∉ I) :
    frequency c (k j) ≤ (responseBandSums c I k).1 := by
  have h := Finset.single_le_sum
    (f := fun i : Fin n => if frequency c (k i) ∈ I then 0 else frequency c (k i))
    (s := Finset.univ) (fun i _ => by split_ifs; exacts [le_rfl, frequency_nonneg c (k i)])
    (Finset.mem_univ j)
  rw [ite_eq_right hj] at h
  exact h

/-- The two physical frequency sums compare to the rounded ratio cost
uniformly in the occupation count. The small-band lower bound uses only
frequencies in the main band, and the outside price is linear. -/
theorem shifted_band_rounded_cost (c : Constants) {ℓ H : ℝ} (hH₀ : 0 ≤ H) (hH : H ≤ 1)
    {I : Set ℝ} (hI : I ⊆ Icc ℓ H) {n : ℕ} (k : Shell n) :
    let D := Body.energy c k
    let O := (responseBandSums c I k).1
    let Q := (responseBandSums c I k).2
    ℓ*(D-O) ≤ Q ∧ Q ≤ H*D ∧
    ((64/65 : ℝ)^32/2)*Q ≤ Guard.B c k ∧ Guard.B c k ≤ Q+O ∧
    ∀ j, frequency c (k j) ≤ max H O := by
  intro D O Q
  let h (i : Fin n) := frequency c (k i)
  have hh (i : Fin n) : 0 ≤ h i := frequency_nonneg c (k i)
  have hSplit : D - O = ∑ i, if h i ∈ I then h i else 0 := by
    change (∑ i, h i) - (∑ i, if h i ∈ I then 0 else h i) = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : h i ∈ I <;> simp [hi]
  have hBLo (i : Fin n) (hi : h i ∈ I) : (h i)^2/2 ≤ (h i)^2/(1+h i) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith only [hh i]) (by linarith [(hI hi).2])
  have hBHi (i : Fin n) : (h i)^2/(1+h i) ≤ h i := by
    apply (div_le_iff₀ (by linarith only [hh i] : 0 < 1+h i)).mpr
    nlinarith only [hh i]
  have hBHi' (i : Fin n) : (h i)^2/(1+h i) ≤ (h i)^2 :=
    div_le_self (sq_nonneg _) (by linarith [hh i])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hSplit, Finset.mul_sum]
    change (∑ i, ℓ*(if h i ∈ I then h i else 0)) ≤ ∑ i, if h i ∈ I then (h i)^2 else 0
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : h i ∈ I
    · rw [ite_eq_left hi, ite_eq_left hi, pow_two]
      exact mul_le_mul_of_nonneg_right (hI hi).1 (hh i)
    · simp [hi]
  · change (∑ i, if h i ∈ I then (h i)^2 else 0) ≤ H*∑ i, h i
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : h i ∈ I
    · rw [ite_eq_left hi, pow_two]
      exact mul_le_mul_of_nonneg_right (hI hi).2 (hh i)
    · rw [ite_eq_right hi]
      exact mul_nonneg hH₀ (hh i)
  · apply le_trans _ (guardB_bounds c k).1
    change ((64/65 : ℝ)^32/2)*(∑ i, if h i ∈ I then (h i)^2 else 0) ≤
      (64/65 : ℝ)^32*∑ i, (h i)^2/(1+h i)
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : h i ∈ I
    · rw [ite_eq_left hi]
      calc
        _ = (64/65 : ℝ)^32*((h i)^2/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hBLo i hi) (by positivity)
    · rw [ite_eq_right hi, mul_zero]
      exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (by linarith only [hh i]))
  · apply (guardB_bounds c k).2.1.trans
    change (∑ i, (h i)^2/(1+h i)) ≤
      (∑ i, if h i ∈ I then (h i)^2 else 0) + ∑ i, if h i ∈ I then 0 else h i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : h i ∈ I
    · simpa only [ite_eq_left hi, add_zero] using hBHi' i
    · simpa only [ite_eq_right hi, zero_add] using hBHi i
  · intro i
    by_cases hi : h i ∈ I
    · exact (hI hi).2.trans (le_max_left _ _)
    · exact (responseBand_outside_single c k i hi).trans (le_max_right _ _)

end QG.Scalar.Dynamics.Radiation
