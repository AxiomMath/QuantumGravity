import QG.Scalar.Measurements.Survey.Estimation.StationKernelProduct

/-! Upper tail of a product of kernels expanded around replacement kernels. -/

noncomputable section
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Use the kernel difference on the selected bands. -/
def stationKernelTerm {α β : Type} {s : ℕ}
    (g h : Fin s → α → α → β → β → ℂ) (A : Finset (Fin s)) (j : Fin s) (a b : α) (y z : β) :=
  if j ∈ A then g j a b y z - h j a b y z else h j a b y z

/-- The terms supported on more than `t` bands have a uniform amplified bound. -/
theorem stationKernelTail {α β : Type} [Fintype α] [Fintype β] {s : ℕ}
    (g h : Fin s → α → α → β → β → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hOne : δ ≤ 1)
    (hh : ∀ j, StationKernelBound (h j) 1)
    (hd : ∀ j, StationKernelBound (fun a b y z => g j a b y z - h j a b y z) δ)
    (t : ℕ) :
    ∃ K : (Fin s → α) → (Fin s → α) → (Fin s → β) → (Fin s → β) → ℂ,
      StationKernelBound K (2^s * δ^(t+1)) ∧
      ∀ a b y z, (∏ j, g j (a j) (b j) (y j) (z j)) =
        K a b y z +
          ∑ A : Finset (Fin s) with A.card ≤ t,
            ∏ j, stationKernelTerm g h A j (a j) (b j) (y j) (z j) := by
  let bad := Finset.univ.filter (fun A : Finset (Fin s) => t < A.card)
  let term (A : Finset (Fin s)) (a b : Fin s → α) (y z : Fin s → β) :=
    ∏ j, stationKernelTerm g h A j (a j) (b j) (y j) (z j)
  have hTerm (A : Finset (Fin s)) : StationKernelBound (term A) (δ^A.card) := @(by
    intro ι inst X C hC hX
    let cost (j : Fin s) := if j ∈ A then δ else 1
    have hCost (j : Fin s) : 0 ≤ cost j := by
      by_cases hj : j ∈ A <;> simp [cost, hj, hδ]
    have hBand (j : Fin s) : StationKernelBound (stationKernelTerm g h A j) (cost j) := @(by
      intro κ instκ Y D hD hY
      by_cases hj : j ∈ A
      · simpa only [stationKernelTerm, cost, ite_eq_left hj] using @hd j κ instκ Y D hD hY
      · simpa only [stationKernelTerm, cost, ite_eq_right hj] using @hh j κ instκ Y D hD hY)
    have hProd : (∏ j, cost j) = δ^A.card := by
      unfold cost
      rw [Finset.prod_ite_mem_eq, Finset.prod_const]
    simpa only [term, hProd] using
      @stationKernelProduct α β _ _ s (stationKernelTerm g h A) cost hCost hBand
        ι inst X C hC hX)
  refine ⟨fun a b y z => ∑ A ∈ bad, term A a b y z, ?_, ?_⟩
  · intro ι inst X C hC hX u v
    let test (B : Finset (Finset (Fin s))) :=
      ∑ i, ∑ j, ∑ a, ∑ b, conj (u i a) *
        (∑ y, ∑ z, X i j y z * (∑ A ∈ B, term A a b y z)) * v j b
    let testTerm (A : Finset (Fin s)) :=
      ∑ i, ∑ j, ∑ a, ∑ b, conj (u i a) *
        (∑ y, ∑ z, X i j y z * term A a b y z) * v j b
    have hSum (B : Finset (Finset (Fin s))) : test B = ∑ A ∈ B, testTerm A := by
      induction B using Finset.induction_on with
      | empty => simp [test]
      | insert A B hA ih =>
        simp only [test, testTerm] at ih ⊢
        rw [Finset.sum_insert hA, ← ih]
        simp only [Finset.sum_insert hA, mul_add, add_mul, Finset.sum_add_distrib]
    let su := Real.sqrt (∑ i, ∑ a, ‖u i a‖^2)
    let sv := Real.sqrt (∑ j, ∑ b, ‖v j b‖^2)
    have hScale : 0 ≤ C * su * sv :=
      mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hCard : bad.card ≤ 2^s := by
      simpa only [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ bad
    change ‖test bad‖ ≤ (2^s * δ^(t+1) * C) * su * sv
    calc
      ‖test bad‖ = ‖∑ A ∈ bad, testTerm A‖ := by rw [hSum]
      _ ≤ ∑ A ∈ bad, ‖testTerm A‖ := norm_sum_le _ _
      _ ≤ ∑ _A ∈ bad, δ^(t+1) * (C * su * sv) := by
        refine Finset.sum_le_sum fun A hA => ?_
        have hPower : δ^A.card ≤ δ^(t+1) :=
          pow_le_pow_of_le_one hδ hOne (Finset.mem_filter.mp hA).2
        calc
          ‖testTerm A‖ ≤ (δ^A.card * C) * su * sv := @hTerm A ι inst X C hC hX u v
          _ = δ^A.card * (C * su * sv) := by simp only [mul_assoc]
          _ ≤ δ^(t+1) * (C * su * sv) := mul_le_mul_of_nonneg_right hPower hScale
      _ = (bad.card : ℝ) * (δ^(t+1) * (C * su * sv)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^s * (δ^(t+1) * (C * su * sv)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (mul_nonneg (pow_nonneg hδ _) hScale)
      _ = _ := by simp only [mul_assoc]
  · intro a b y z
    let diff (j : Fin s) := g j (a j) (b j) (y j) (z j) - h j (a j) (b j) (y j) (z j)
    let base (j : Fin s) := h j (a j) (b j) (y j) (z j)
    have hExpansion :
        (∏ j, g j (a j) (b j) (y j) (z j)) = ∑ A : Finset (Fin s), term A a b y z := by
      calc
        _ = ∏ j, (diff j + base j) := by
          apply Finset.prod_congr rfl
          intro j _
          exact (sub_add_cancel _ _).symm
        _ = ∑ A : Finset (Fin s), (∏ j ∈ A, diff j) * ∏ j ∈ Finset.univ \ A, base j := by
          simpa only [Finset.powerset_univ] using Finset.prod_add diff base Finset.univ
        _ = _ := by
          apply Finset.sum_congr rfl
          intro A _
          change _ = ∏ j, if j ∈ A then diff j else base j
          rw [Finset.prod_ite diff base, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.filter_notMem_eq_sdiff]
    rw [hExpansion]
    simpa only [bad, term, not_lt] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun A : Finset (Fin s) => t < A.card) (fun A => term A a b y z)).symm

end QG.Scalar.Measurements.Stations
