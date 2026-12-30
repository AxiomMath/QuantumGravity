import QG.Witness.Apparatus

noncomputable section

open QG.ScalarModel QG.Witness QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Deviations outside distinct commuting projections accumulate orthogonally. -/
theorem stationAppliedSum {H : Hilbert} {α : Type} [Fintype α]
    (P : α → Op H) (X : α → H.E) {b d : ℝ} (hb : 0 ≤ b)
    (hP : ∀ i, (P i).adjoint = P i ∧ P i * P i = P i)
    (hFix : ∀ i j, i ≠ j → P j (X i) = X i)
    (hComm : ∀ i j, Commute (P i) (P j))
    (hX : ∀ i, ‖X i‖ ≤ b ∧ ‖P i (X i)‖ ≤ d) :
    ‖∑ i, X i‖ ≤ Real.sqrt (Fintype.card α) * b + (Fintype.card α:ℝ) * d := by
  let Y (i : α) := X i - P i (X i)
  have hIdem (i : α) (v : H.E) : P i (P i v) = P i v :=
    DFunLike.congr_fun (hP i).2 v
  have hZero (i : α) : P i (Y i) = 0 := by
    simp only [Y, map_sub, hIdem, sub_self]
  have hOther (i j : α) (hij : i ≠ j) : P j (Y i) = Y i := by
    have h := DFunLike.congr_fun (hComm j i).eq (X i)
    change P j (P i (X i)) = P i (P j (X i)) at h
    simp only [Y, map_sub, h, hFix i j hij]
  have hOrth (i j : α) (hij : i ≠ j) : ⟪Y i, Y j⟫_ℂ = 0 := by
    calc
      _ = ⟪Y i, (P i).adjoint (Y j)⟫_ℂ := by rw [(hP i).1, hOther j i hij.symm]
      _ = ⟪P i (Y i), Y j⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
      _ = 0 := by rw [hZero, inner_zero_left]
  have hSplit (i : α) : Y i + P i (X i) = X i := sub_add_cancel _ _
  have hY (i : α) : ‖Y i‖ ≤ b := by
    have hInner : ⟪Y i, P i (X i)⟫_ℂ = 0 := by
      rw [← (hP i).1, ContinuousLinearMap.adjoint_inner_right, hZero, inner_zero_left]
    have hSq : ‖X i‖ ^ 2 = ‖Y i‖ ^ 2 + ‖P i (X i)‖ ^ 2 := by
      simpa only [pow_two, hSplit] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hInner
    apply le_trans _ (hX i).1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [hSq]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have hSquares (s : Finset α) : ‖∑ i ∈ s, Y i‖ ^ 2 = ∑ i ∈ s, ‖Y i‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs =>
      have hInner : ⟪Y i, ∑ j ∈ s, Y j⟫_ℂ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun j hj => hOrth i j (fun e => hi (e ▸ hj))
      have hSq : ‖Y i + ∑ j ∈ s, Y j‖ ^ 2 = ‖Y i‖ ^ 2 + ‖∑ j ∈ s, Y j‖ ^ 2 := by
        simpa only [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hInner
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hSq, hs]
  have hSumY : ‖∑ i, Y i‖ ≤ Real.sqrt (Fintype.card α) * b := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb)).mp
    rw [hSquares, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _ : α, b ^ 2 :=
        Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hb).mpr (hY i)
      _ = _ := by simp
  have hSumP : ‖∑ i, P i (X i)‖ ≤ (Fintype.card α : ℝ) * d := by
    calc
      _ ≤ ∑ i, ‖P i (X i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : α, d := Finset.sum_le_sum fun i _ => (hX i).2
      _ = _ := by simp
  calc
    ‖∑ i, X i‖ = ‖(∑ i, Y i) + ∑ i, P i (X i)‖ := by
      rw [← Finset.sum_add_distrib]
      simp only [hSplit]
    _ ≤ ‖∑ i, Y i‖ + ‖∑ i, P i (X i)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hSumY hSumP

end QG.Scalar.Measurements.Stations
