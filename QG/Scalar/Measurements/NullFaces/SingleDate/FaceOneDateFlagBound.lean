import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFinitePrice

/-! Finite coherent price sum including the component and binary flags. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Laboratory

/-- The total amplitude weight times the entropy of the normalized flag weights. -/
def oneDateFlagEntropy {ι : Type} (J : Finset ι) (t : ι → ℝ) : ℝ :=
  ∑ j ∈ J, t j * Real.log ((∑ k ∈ J, t k) / t j)

private theorem flagEntropy_le_crossEntropy {ι : Type} (J : Finset ι) (t q : ι → ℝ)
    (ht : ∀ j ∈ J, 0 ≤ t j) (hq : ∀ j ∈ J, 0 < q j) (hqsum : ∑ j ∈ J, q j ≤ 1) :
    oneDateFlagEntropy J t ≤ ∑ j ∈ J, t j * Real.log (1 / q j) := by
  let T := ∑ j ∈ J, t j
  have hT : 0 ≤ T := Finset.sum_nonneg ht
  have hterm (j : ι) (hj : j ∈ J) :
      t j * Real.log (T / t j) ≤
        t j * Real.log (1 / q j) + (T * q j - t j) := by
    rcases (ht j hj).eq_or_lt with htj | htj
    · rw [← htj, zero_mul, zero_mul, sub_zero, zero_add]
      exact mul_nonneg hT (hq j hj).le
    have hT₀ : 0 < T := htj.trans_le (Finset.single_le_sum ht hj)
    have hr : 0 < T*q j/t j := div_pos (mul_pos hT₀ (hq j hj)) htj
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) htj.le
    rw [Real.log_div (mul_pos hT₀ (hq j hj)).ne' htj.ne',
      Real.log_mul hT₀.ne' (hq j hj).ne'] at h
    have hcancel : t j * (T*q j/t j - 1) = T*q j - t j := by
      field_simp [htj.ne']
    rw [hcancel] at h
    rw [Real.log_div hT₀.ne' htj.ne', one_div, Real.log_inv]
    linarith only [h]
  calc
    oneDateFlagEntropy J t ≤ ∑ j ∈ J,
        (t j * Real.log (1 / q j) + (T * q j - t j)) := Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left hqsum hT
      rw [mul_one] at h
      change _ + (T * (∑ j ∈ J, q j) - T) ≤ _
      linarith only [h]

private theorem oneDateFlagCharge {ι : Type} (J : Finset ι) (t s : ι → ℝ)
    (ht : ∀ j ∈ J, 0 ≤ t j) (hs : ∀ j ∈ J, 1 ≤ s j)
    (hdyads : ∑ j ∈ J, 1 / (4 * (s j)^2) ≤ 1) :
    oneDateFlagEntropy J t + (∑ j ∈ J, t j) ≤
      ∑ j ∈ J, t j * (12 * (s j)^(1/4 : ℝ)) := by
  let q (j : ι) := 1 / (4 * (s j)^2)
  have hs₀ (j : ι) (hj : j ∈ J) : 0 < s j := zero_lt_one.trans_le (hs j hj)
  have hq (j : ι) (hj : j ∈ J) : 0 < q j := by
    have h := hs₀ j hj
    dsimp [q]
    positivity
  calc
    _ ≤ (∑ j ∈ J, t j * Real.log (1 / q j)) + (∑ j ∈ J, t j) :=
      add_le_add_left (flagEntropy_le_crossEntropy J t q ht hq hdyads) _
    _ ≤ _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      rw [show t j * Real.log (1 / q j) + t j =
        t j * (Real.log (1 / q j) + 1) by ring]
      apply mul_le_mul_of_nonneg_left _ (ht j hj)
      have hs' := hs₀ j hj
      have hlog := Real.log_le_rpow_div hs'.le (by norm_num : 0 < (1/4 : ℝ))
      have h4 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))
      have h1 := Real.one_le_rpow (hs j hj) (by norm_num : 0 ≤ (1/4 : ℝ))
      rw [show 1 / q j = 4 * (s j)^2 by simp [q, one_div],
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero _ hs'.ne'), Real.log_pow]
      linarith only [hlog, h4, h1]

/-- Conditional finite-list converse. The price form supplies the first moment,
the rank estimate supplies the component bounds, and amplitude domination
supplies the read inequality with binary entropy bounded by one nat. -/
theorem oneDateFiniteInformationBound (ρ K M W₀ : ℝ) (hρ : 1 ≤ ρ) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hW₀ : 0 ≤ W₀) : ∃ C ≥ 0,
    ∀ {ι : Type} (J : Finset ι) (good : ι → Bool) (s p W gain : ι → ℝ) {B m read : ℝ},
    1 ≤ B → 1 ≤ m → B ≤ ρ*m →
    (∀ j ∈ J, 1 ≤ s j) → (∀ j ∈ J, 0 ≤ p j) → (∀ j ∈ J, 0 ≤ W j) →
    (∀ j ∈ J, W j ≤ 1 + (Real.log (s j))^2) →
    (∀ j ∈ J, good j = true → W j ≤ 1 + (Real.log (s j / oneDateCrossover B))^2) →
    (∑ j ∈ J, 1 / (4 * (s j)^2)) ≤ 1 →
    (∑ j ∈ J, p j * oneDateComponentCost (good j) (s j)) ≤ M*m →
    (∀ j ∈ J, gain j ≤ K * oneDateComponentProfile B m (good j) (s j)) →
    (let t := fun j => W₀ * (p j * W j)
     read ≤ (∑ j ∈ J, t j * gain j) + oneDateFlagEntropy J t + (∑ j ∈ J, t j)) →
    read ≤ C * m ^ (65/32 : ℝ) := by
  obtain ⟨C, hC, hEnvelope⟩ := oneDateFiniteEnvelope ρ hρ
  refine ⟨W₀ * (K+12) * C * M, by positivity, ?_⟩
  intro ι J good s p W gain B m read hB hm hBm hs hp hW hW₁ hWc hdyads hbudget hgain hread
  let t (j : ι) := W₀ * (p j * W j)
  have ht (j : ι) (hj : j ∈ J) : 0 ≤ t j := mul_nonneg hW₀ (mul_nonneg (hp j hj) (hW j hj))
  have hflag := oneDateFlagCharge J t s ht hs hdyads
  have hsum := hEnvelope J good s p W hB hm hBm hs hp hW₁ hWc hbudget
  change read ≤ (∑ j ∈ J, t j * gain j) + oneDateFlagEntropy J t + (∑ j ∈ J, t j) at hread
  calc
    read ≤ (∑ j ∈ J, t j * gain j) + (∑ j ∈ J, t j * (12 * (s j)^(1/4 : ℝ))) := by
      rw [add_assoc] at hread
      exact hread.trans (add_le_add_right hflag _)
    _ ≤ ∑ j ∈ J, W₀ * (K+12) * (p j * W j * oneDateComponentProfile B m (good j) (s j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_add]
      have h := oneDateComponentProfile_overhead hB hm (hs j hj) (good j)
      calc
        _ ≤ t j * (K * oneDateComponentProfile B m (good j) (s j) +
            12 * oneDateComponentProfile B m (good j) (s j)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hgain j hj)
            (mul_le_mul_of_nonneg_left h (by norm_num))) (ht j hj)
        _ = _ := by dsimp [t]; ring
    _ ≤ W₀ * (K+12) * (C * m^(33/32 : ℝ) * (M*m)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [← oneDateMassExponent (zero_lt_one.trans_le hm)]
      ring

end QG.Scalar.Laboratory
