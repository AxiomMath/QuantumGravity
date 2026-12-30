import QG.Scalar.Fields.Newton.Spin.NewtonSpinDegree
import QG.Scalar.Fields.Transfers.MovingOrderedGraph

/-! Common graph and quadratic form bounds after collecting spin degrees. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false

/-- Collecting by degree retains symmetry, the graph loss for that degree,
and the degree-two imaginary-part bound at the total coefficient price. -/
theorem newton_spin_collect_bound {H : Hilbert} (E : Spectrum H) (m n : ℕ)
    (T : ℕ → ℕ → Module.End ℂ (movingEnergyCore E)) (C : ℕ → ℕ → ℝ)
    (hC : ∀ l k, 0 ≤ C l k)
    (hSym : ∀ l k (u v : movingEnergyCore E),
      ⟪(T l k u).val, v.val⟫_ℂ = ⟪u.val, (T l k v).val⟫_ℂ)
    (hBound : ∀ l k p : ℕ, p ≤ 320 → movingCoreBound (T l k) p (p + 32 * (l + k)) (C l k))
    (hImag : ∀ l k : ℕ, l + k = 2 → ∀ v : movingEnergyCore E,
      |(⟪movingCorePower E 640 v, (T l k v).val⟫_ℂ).im| ≤ C l k * ‖movingCorePower E 320 v‖^2) :
    let A (q : ℕ) := ∑ z ∈ newtonSpinDegree m n q, T z.1 z.2
    let D := ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1), C l k
    (∀ q (u v : movingEnergyCore E), ⟪(A q u).val, v.val⟫_ℂ = ⟪u.val, (A q v).val⟫_ℂ) ∧
    (∀ q p : ℕ, p ≤ 320 → movingCoreBound (A q) p (p + 32 * q) D) ∧
    (∀ v : movingEnergyCore E,
      |(⟪movingCorePower E 640 v, (A 2 v).val⟫_ℂ).im| ≤ D * ‖movingCorePower E 320 v‖^2) := by
  intro A D
  have hPrice (q : ℕ) : (∑ z ∈ newtonSpinDegree m n q, C z.1 z.2) ≤ D := by
    dsimp only [D]
    rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range (n + 1)) C]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z _ _ => hC z.1 z.2)
  refine ⟨?_, ?_, ?_⟩
  · intro q u v
    simp only [A, LinearMap.sum_apply, Submodule.coe_sum, sum_inner, inner_sum, hSym]
  · intro q p hp v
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
  · intro v
    simp only [A, LinearMap.sum_apply, Submodule.coe_sum, inner_sum, Complex.im_sum]
    calc
      _ ≤ ∑ z ∈ newtonSpinDegree m n 2,
          |(⟪movingCorePower E 640 v, (T z.1 z.2 v).val⟫_ℂ).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ newtonSpinDegree m n 2, C z.1 z.2 * ‖movingCorePower E 320 v‖^2 :=
        Finset.sum_le_sum (fun z hz => hImag z.1 z.2 ((newtonSpinDegree_mem m n 2 z).mp hz).2.2 v)
      _ ≤ D * ‖movingCorePower E 320 v‖^2 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hPrice 2) (sq_nonneg _)

end QG.Scalar.Fields
