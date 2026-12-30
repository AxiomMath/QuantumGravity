import QG.Scalar.Fields.Newton.Spin.NewtonSpinDegree
import QG.Scalar.Fields.Transfers.MovingOrderedGraph

/-! Graph bounds through a requested order after collecting spin degrees. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false

/-- Collecting by degree preserves the graph loss at the total coefficient price. -/
theorem short_spin_collect_bound {H : Hilbert} (E : Spectrum H) (m n N : ℕ)
    (T : ℕ → ℕ → Module.End ℂ (movingEnergyCore E)) (C : ℕ → ℕ → ℝ)
    (hC : ∀ l k, 0 ≤ C l k)
    (hBound : ∀ l k p : ℕ, p ≤ N → movingCoreBound (T l k) p (p + 32 * (l + k)) (C l k)) :
    let A (q : ℕ) := ∑ z ∈ newtonSpinDegree m n q, T z.1 z.2
    let D := ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1), C l k
    ∀ q p : ℕ, p ≤ N → movingCoreBound (A q) p (p + 32 * q) D := by
  intro A D
  have hPrice (q : ℕ) : (∑ z ∈ newtonSpinDegree m n q, C z.1 z.2) ≤ D := by
    dsimp only [D]
    rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range (n + 1)) C]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z _ _ => hC z.1 z.2)
  intro q p hp v
  simp only [A, LinearMap.sum_apply, map_sum]
  calc
    _ ≤ ∑ z ∈ newtonSpinDegree m n q, ‖movingCorePower E p (T z.1 z.2 v)‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ newtonSpinDegree m n q, C z.1 z.2 * ‖movingCorePower E (p + 32*q) v‖ := by
      apply Finset.sum_le_sum
      intro z hz
      rw [← (newtonSpinDegree_mem m n q z).mp hz |>.2.2]
      exact hBound z.1 z.2 p hp v
    _ ≤ D * ‖movingCorePower E (p + 32*q) v‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hPrice q) (norm_nonneg _)

end QG.Scalar.Fields
