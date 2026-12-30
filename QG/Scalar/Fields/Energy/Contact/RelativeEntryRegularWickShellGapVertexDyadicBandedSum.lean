import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSpectralBlock

/-! The number of neighboring bins is the only cost of summing a shell. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

/-- A finite banded form costs at most the common row and column degree
times the two square sums. The index sets on the two sides can differ. -/
theorem wickVertexDyadic_bandedSum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (edge : ι → κ → Prop) (L : ℕ)
    (hRow : ∀ i ∈ s, (t.filter (edge i)).card ≤ L)
    (hCol : ∀ j ∈ t, (s.filter (fun i => edge i j)).card ≤ L)
    (z : ι → κ → ℂ) (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {C : ℝ} (hC : 0 ≤ C)
    (hZero : ∀ i ∈ s, ∀ j ∈ t, ¬edge i j → z i j = 0)
    (h : ∀ i ∈ s, ∀ j ∈ t, edge i j → ‖z i j‖ ≤ C * (a i * b j)) :
    ‖∑ i ∈ s, ∑ j ∈ t, z i j‖ ≤
      ((L : ℝ) * C) * (Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ j ∈ t, b j ^ 2)) := by
  let W := (s ×ˢ t).filter fun p => edge p.1 p.2
  have hSum (f : ι × κ → ℝ) :
      ∑ p ∈ W, f p = ∑ i ∈ s, ∑ j ∈ t.filter (edge i), f (i,j) := by
    simp only [W, Finset.sum_filter, Finset.sum_product]
  have hSwap (f : ι × κ → ℝ) :
      ∑ p ∈ W, f p = ∑ j ∈ t, ∑ i ∈ s.filter (fun i => edge i j), f (i,j) := by
    rw [hSum]
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  have hA : (∑ p ∈ W, a p.1 ^ 2) ≤ (L : ℝ) * ∑ i ∈ s, a i ^ 2 := by
    rw [hSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    change (∑ _j ∈ t.filter (edge i), a i ^ 2) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hRow i hi)) (sq_nonneg _)
  have hB : (∑ p ∈ W, b p.2 ^ 2) ≤ (L : ℝ) * ∑ j ∈ t, b j ^ 2 := by
    rw [hSwap, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    change (∑ _i ∈ s.filter (fun i => edge i j), b j ^ 2) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hCol j hj)) (sq_nonneg _)
  have hRep : (∑ i ∈ s, ∑ j ∈ t, z i j) = ∑ p ∈ W, z p.1 p.2 := by
    simp only [W, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases he : edge i j
    · simp only [he, ite_true]
    · simp only [he, ite_false, hZero i hi j hj he]
  rw [hRep]
  calc
    _ ≤ ∑ p ∈ W, ‖z p.1 p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ W, C * (a p.1 * b p.2) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
      exact h p.1 hi p.2 hj he
    _ ≤ C * (Real.sqrt (∑ p ∈ W, a p.1 ^ 2) * Real.sqrt (∑ p ∈ W, b p.2 ^ 2)) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hC
      simpa only [Real.sqrt_sq (ha _), Real.sqrt_sq (hb _)] using
        Real.sum_sqrt_mul_sqrt_le W (fun p => sq_nonneg (a p.1)) (fun p => sq_nonneg (b p.2))
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg L), Real.sqrt_mul (Nat.cast_nonneg L)]
      rw [show Real.sqrt (L : ℝ) * Real.sqrt (∑ i ∈ s, a i^2) *
        (Real.sqrt (L : ℝ) * Real.sqrt (∑ j ∈ t, b j^2)) =
        (Real.sqrt (L : ℝ))^2 * (Real.sqrt (∑ i ∈ s, a i^2) *
          Real.sqrt (∑ j ∈ t, b j^2)) by ring, Real.sq_sqrt (Nat.cast_nonneg L)]
      ring

open ScalarModel

/-- A form bounded by two norms through the same weight is supported
where that weight is supported. -/
theorem wickVertexDyadic_support_of_form {H : Hilbert} (A B Q : Op H)
    (hBQ : ∀ x : H.E, B (Q x) = B x)
    {C : ℝ} (h : ∀ x y : H.E, ‖⟪x, A y⟫_ℂ‖ ≤ C * (‖B x‖ * ‖B y‖)) :
    ∀ x y : H.E, ⟪x, A y⟫_ℂ = ⟪Q x, A (Q y)⟫_ℂ := by
  intro x y
  have h0 (u : H.E) : B (u - Q u) = 0 := by rw [map_sub, hBQ, sub_self]
  have hLeft := h (x - Q x) y
  rw [h0, norm_zero, zero_mul, mul_zero, norm_le_zero_iff, inner_sub_left, sub_eq_zero] at hLeft
  have hRight := h (Q x) (y - Q y)
  rw [h0, norm_zero, mul_zero, mul_zero, norm_le_zero_iff, map_sub, inner_sub_right,
    sub_eq_zero] at hRight
  exact hLeft.trans hRight

/-- Once the interval decomposition and the local block comparisons hold,
the only loss is the maximum row and column degree. -/
theorem wickVertexDyadic_bandedForm {H : Hilbert} {ι : Type*}
    (s : Finset ι) (P : ι → Op H) (A B Q : Op H)
    (hRep : ∀ x : H.E, ∑ i ∈ s, P i x = Q x)
    (hFull : ∀ x y : H.E, ⟪x, A y⟫_ℂ = ⟪Q x, A (Q y)⟫_ℂ)
    (hBessel : ∀ x : H.E, ∑ i ∈ s, ‖B (P i x)‖ ^ 2 ≤ ‖B x‖ ^ 2)
    (edge : ι → ι → Prop) (L : ℕ)
    (hRow : ∀ i ∈ s, (s.filter (edge i)).card ≤ L)
    (hCol : ∀ j ∈ s, (s.filter (fun i => edge i j)).card ≤ L)
    {C : ℝ} (hC : 0 ≤ C)
    (hZero : ∀ i ∈ s, ∀ j ∈ s, ¬edge i j → ∀ x y : H.E, ⟪P i x, A (P j y)⟫_ℂ = 0)
    (hBlock : ∀ i ∈ s, ∀ j ∈ s, edge i j → ∀ x y : H.E,
      ‖⟪P i x, A (P j y)⟫_ℂ‖ ≤ C * (‖B (P i x)‖ * ‖B (P j y)‖))
    (x y : H.E) : ‖⟪x, A y⟫_ℂ‖ ≤ ((L : ℝ) * C) * (‖B x‖ * ‖B y‖) := by
  rw [hFull, ← hRep x, ← hRep y, sum_inner]
  simp_rw [map_sum, inner_sum]
  refine (wickVertexDyadic_bandedSum s s edge L hRow hCol
    (fun i j => ⟪P i x, A (P j y)⟫_ℂ) (fun i => ‖B (P i x)‖) (fun j => ‖B (P j y)‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hC
    (fun i hi j hj he => hZero i hi j hj he x y)
    (fun i hi j hj he => hBlock i hi j hj he x y)).trans ?_
  have hX := Real.sqrt_le_sqrt (hBessel x)
  have hY := Real.sqrt_le_sqrt (hBessel y)
  rw [Real.sqrt_sq (norm_nonneg _)] at hX hY
  exact mul_le_mul_of_nonneg_left (mul_le_mul hX hY (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (Nat.cast_nonneg L) hC)

end QG.Scalar.Fields
