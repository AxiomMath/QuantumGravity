import QG.Scalar.Scattering.Trees.Expansion.FastTreeGap
import QG.Scalar.Scattering.Trees.Expansion.FastTreePort

/-! Projected chronological gap rows have the physical scalar parity
and obey the leaf and middle estimates including the parent screen. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields

open private tensorScreen_coord_bound from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

private theorem fastTreeGap_rows (c : Constants) (x y d : Component) (z : Space3 × Space3) :
    fastTreeGap c x y d z = (c.hbar : ℂ)⁻¹ *
      match x, y, d with
      | .inl a, .inl b, .inl e => (FastTreeRow.tensor a b e).value c z
      | .inl a, .inr _, .inr _ => (FastTreeRow.split a.1 a.2).value c z
      | .inr _, .inr _, .inl e => ∑ a : Axis × Axis,
          (FastTreeRow.merge a.1 a.2).value c z *
            screenCoordinate (tt e.1 e.2) (z.1 + z.2) (tt a.1 a.2)
      | _, _, _ => 0 := by
  rcases x with ⟨u,v⟩ | x <;> rcases y with ⟨w,b⟩ | y <;> rcases d with ⟨i,j⟩ | d
  all_goals try cases x
  all_goals try cases y
  all_goals try cases d
  all_goals
    simp [fastTreeGap, Fintype.sum_sum_type, FastTreeRow.value, fastTensorGap,
      screenCoordinate, relativeEntry_wickShell_physicalVertex, relativeEntry_wickShell_vertex,
      wickVertexPhysicalNumerator, tt, sc]
  split <;> simp only [zero_div, mul_zero, Finset.sum_div, mul_div_right_comm]

theorem fastTreeGap_even (c : Constants) (x y d : Component) (z : Space3 × Space3)
    (h : fastTreeGap c x y d z ≠ 0) :
    ((if x = sc then 1 else 0 : ℕ) + (if y = sc then 1 else 0) +
      (if d = sc then 1 else 0)) % 2 = 0 := by
  rw [fastTreeGap_rows] at h
  rcases x with ⟨u,v⟩ | x <;> rcases y with ⟨w,b⟩ | y <;> rcases d with ⟨i,j⟩ | d
  all_goals try cases x
  all_goals try cases y
  all_goals try cases d
  all_goals try solve | simp [sc]
  all_goals exact (h (mul_zero _)).elim

theorem fastTreeGap_port (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ B ≥ (0 : ℝ), ∀ {m leaf x y z}, FastTreePort δ R m leaf x y z →
      ∀ d, ‖fastTreeGap c x y d z‖ ≤ B * fastTreeCost leaf m := by
  obtain ⟨A, hA, hrow⟩ := FastTreeRow.port c hδ hR
  let C : ℝ := max 1 (2 * (Fintype.card (Axis × Axis) : ℝ))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨‖(c.hbar : ℂ)⁻¹‖ * (C * A), mul_nonneg (norm_nonneg _) (mul_nonneg hC hA), ?_⟩
  intro m leaf x y z h d
  have hcost := fastTreeCost_nonneg leaf h.positive
  have hbound : A * fastTreeCost leaf m ≤ (C * A) * fastTreeCost leaf m :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA hC1) hcost
  have hzero : ‖(0 : ℂ)‖ ≤ (C * A) * fastTreeCost leaf m := by
    rw [norm_zero]
    exact mul_nonneg (mul_nonneg hC hA) hcost
  rw [fastTreeGap_rows, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases x with ⟨u,v⟩ | x <;> rcases y with ⟨w,b⟩ | y <;> rcases d with ⟨i,j⟩ | d
  all_goals try cases x
  all_goals try cases y
  all_goals try cases d
  all_goals try exact hzero
  · exact (hrow h (.tensor (u,v) (w,b) (i,j)) (by simp [FastTreeRow.daughters, sc])).trans hbound
  · exact (hrow h (.split u v) (by simp [FastTreeRow.daughters, sc])).trans hbound
  · change ‖∑ a : Axis × Axis, (FastTreeRow.merge a.1 a.2).value c z *
        screenCoordinate (tt i j) (z.1 + z.2) (tt a.1 a.2)‖ ≤ (C * A) * fastTreeCost leaf m
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Axis × Axis, (A * fastTreeCost leaf m) * 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hrow h (.merge a.1 a.2) trivial)
          (tensorScreen_coord_bound i j (tt a.1 a.2) _) (norm_nonneg _) (mul_nonneg hA hcost)
      _ = ((2 * (Fintype.card (Axis × Axis) : ℝ)) * A) * fastTreeCost leaf m := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) hcost

end QG.Scalar.Scattering
