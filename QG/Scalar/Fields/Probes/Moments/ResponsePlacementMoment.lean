import Mathlib.Analysis.MeanInequalities

/-! The weighted two-removal moment on the propagated placement enclosure.
The ordinary energy and its square sum are measured at the increased scale,
while the bound retains the original assigned price. -/

namespace QG.Scalar.Fields

open scoped BigOperators

private theorem response_interpolate_leg_moments {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ h i) :
    (∑ i ∈ s, h i ^ (23 / 15 : ℝ)) ≤
      (∑ i ∈ s, h i) ^ (7 / 15 : ℝ) * (∑ i ∈ s, h i ^ (2 : ℝ)) ^ (8 / 15 : ℝ) := by
  have hHolder : Real.HolderConjugate (15 / 7) (15 / 8) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hBound := Real.inner_le_Lp_mul_Lq_of_nonneg s hHolder
    (f := fun i => h i ^ (7 / 15 : ℝ)) (g := fun i => h i ^ (16 / 15 : ℝ))
    (fun i hi => Real.rpow_nonneg (hn i hi) _) (fun i hi => Real.rpow_nonneg (hn i hi) _)
  have hProd : (∑ i ∈ s, h i ^ (7 / 15 : ℝ) * h i ^ (16 / 15 : ℝ)) =
      ∑ i ∈ s, h i ^ (23 / 15 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_add' (hn i hi) (by norm_num)]
    norm_num
  have hFirst : (∑ i ∈ s, (h i ^ (7 / 15 : ℝ)) ^ (15 / 7 : ℝ)) = ∑ i ∈ s, h i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hn i hi)]
    norm_num
  have hSecond : (∑ i ∈ s, (h i ^ (16 / 15 : ℝ)) ^ (15 / 8 : ℝ)) =
      ∑ i ∈ s, h i ^ (2 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hn i hi)]
    norm_num
  rw [hProd, hFirst, hSecond] at hBound
  norm_num at hBound
  simpa only [Real.rpow_two] using hBound

/-- For the main band after any of the three placement increases, the
    ordinary energy and square-sum bounds yield the original `23/15`
    price for two weighted removals. The bound includes the outside legs
    that lie below the fixed shear edge. -/
theorem response_placement_twoRemoval_moment {ι : Type*} (s t : Finset ι) (h : ι → ℝ)
    {d A K B₁ B₂ B₃ edge : ℝ}
    (hd : 1 ≤ d) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hEdge : 0 ≤ edge)
    (hPrice : d ^ (3 / 5 : ℝ) ≤ K * A)
    (hs : ∀ i ∈ s, 0 ≤ h i) (ht : ∀ i ∈ t, 0 ≤ h i ∧ h i ≤ edge)
    (hFirst : ∑ i ∈ s, h i ≤ B₁ * d)
    (hSecond : ∑ i ∈ s, h i ^ (2 : ℝ) ≤ B₂ * d ^ (17 / 20 : ℝ))
    (hOutside : ∑ i ∈ t, h i ≤ B₃ * d ^ (79 / 100 : ℝ)) :
    (∑ i ∈ s, h i ^ (23 / 15 : ℝ)) + (∑ i ∈ t, h i ^ (23 / 15 : ℝ)) ≤
      (B₁ ^ (7 / 15 : ℝ) * B₂ ^ (8 / 15 : ℝ) + edge ^ (8 / 15 : ℝ) * B₃) *
        K ^ (23 / 15 : ℝ) * A ^ (23 / 15 : ℝ) := by
  have hdp : 0 < d := zero_lt_one.trans_le hd
  have hPricePow : d ^ (23 / 25 : ℝ) ≤ K ^ (23 / 15 : ℝ) * A ^ (23 / 15 : ℝ) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hdp.le (3 / 5 : ℝ)) hPrice
      (by norm_num : 0 ≤ (23 / 15 : ℝ))
    rw [← Real.rpow_mul hdp.le, Real.mul_rpow hK hA] at hh
    norm_num at hh
    exact hh
  have hMain : (∑ i ∈ s, h i ^ (23 / 15 : ℝ)) ≤
      B₁ ^ (7 / 15 : ℝ) * B₂ ^ (8 / 15 : ℝ) * d ^ (23 / 25 : ℝ) := by
    refine (response_interpolate_leg_moments s h hs).trans ?_
    calc
      _ ≤ (B₁ * d) ^ (7 / 15 : ℝ) * (B₂ * d ^ (17 / 20 : ℝ)) ^ (8 / 15 : ℝ) := by
        exact mul_le_mul
          (Real.rpow_le_rpow (Finset.sum_nonneg hs) hFirst (by norm_num))
          (Real.rpow_le_rpow (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hs i hi) _) hSecond
            (by norm_num))
          (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hs i hi) _) _)
          (Real.rpow_nonneg (mul_nonneg hB₁ hdp.le) _)
      _ = _ := by
        rw [Real.mul_rpow hB₁ hdp.le, Real.mul_rpow hB₂ (Real.rpow_nonneg hdp.le _),
          ← Real.rpow_mul hdp.le]
        rw [show B₁ ^ (7 / 15 : ℝ) * d ^ (7 / 15 : ℝ) *
            (B₂ ^ (8 / 15 : ℝ) * d ^ (17 / 20 * (8 / 15) : ℝ)) =
            B₁ ^ (7 / 15 : ℝ) * B₂ ^ (8 / 15 : ℝ) *
              (d ^ (7 / 15 : ℝ) * d ^ (17 / 20 * (8 / 15) : ℝ)) by ring,
          ← Real.rpow_add hdp]
        norm_num
  have hExtra : (∑ i ∈ t, h i ^ (23 / 15 : ℝ)) ≤
      edge ^ (8 / 15 : ℝ) * B₃ * d ^ (23 / 25 : ℝ) := by
    calc
      _ ≤ ∑ i ∈ t, edge ^ (8 / 15 : ℝ) * h i := by
        apply Finset.sum_le_sum
        intro i hi
        have hSplit : h i ^ (23 / 15 : ℝ) = h i ^ (8 / 15 : ℝ) * h i := by
          calc
            _ = h i ^ ((8 / 15 : ℝ) + 1) := by norm_num
            _ = _ := by
              rw [Real.rpow_add' (ht i hi).1 (by norm_num), Real.rpow_one]
        rw [hSplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (ht i hi).1 (ht i hi).2 (by norm_num)) (ht i hi).1
      _ = edge ^ (8 / 15 : ℝ) * (∑ i ∈ t, h i) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hOutside.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) hB₃)) (Real.rpow_nonneg hEdge _)
  refine (add_le_add hMain hExtra).trans ?_
  rw [← add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hPricePow (by positivity)

end QG.Scalar.Fields
