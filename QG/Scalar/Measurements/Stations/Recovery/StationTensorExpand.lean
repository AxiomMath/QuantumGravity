import QG.Scalar.Measurements.Stations.Recovery.StationTensorNorm
import QG.Scalar.BlackHoles.Records.Memory.Tensor
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Coherent correction terms for rectangular finite tensors. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

open QG.ScalarModel QG.Recognition QG.Scalar.Records

set_option autoImplicit false

open WithLp

namespace QG.Scalar.Measurements.Stations

private def stationTensorExpand_map {s : ℕ} {α ι : Type} [Fintype α] [Fintype ι]
    (e : ι ≃ (Fin s → α)) (n : Fin s → ℕ)
    (X : ∀ j, Between (Register α) (Register (α × Fin (n j)))) :
    Between (Register ι) (Register (ι × (∀ j, Fin (n j)))) :=
  let column (a : ι) : EuclideanSpace ℂ (ι × (∀ j, Fin (n j))) :=
    toLp 2 fun p => ∏ j, ⟪ket (e p.1 j,p.2 j), X j (ket (e a j))⟫_ℂ
  ((EuclideanSpace.basisFun ι ℂ).toBasis.constr ℂ column).toContinuousLinearMap

private theorem stationTensorExpand_entry {s : ℕ} {α ι : Type} [Fintype α] [Fintype ι]
    (e : ι ≃ (Fin s → α)) (n : Fin s → ℕ)
    (X : ∀ j, Between (Register α) (Register (α × Fin (n j))))
    (a b : ι) (z : ∀ j, Fin (n j)) :
    ⟪ket (b,z), stationTensorExpand_map e n X (ket a)⟫_ℂ =
      ∏ j, ⟪ket (e b j,z j), X j (ket (e a j))⟫_ℂ := by
  unfold stationTensorExpand_map
  change ⟪ket (b,z), (EuclideanSpace.basisFun ι ℂ).toBasis.constr ℂ _
    ((EuclideanSpace.basisFun ι ℂ).toBasis a)⟫_ℂ = _
  rw [Module.Basis.constr_basis]
  exact EuclideanSpace.basisFun_inner (ι × (∀ j, Fin (n j))) ℂ _ (b,z)

/-- Expand the corrected tensor into its coherent subset terms. Each selected
correction contributes one factor of the single-band norm bound. -/
theorem stationTensorExpand {s : ℕ} {α ι : Type} [Fintype α] [Fintype ι]
    (e : ι ≃ (Fin s → α)) (n : Fin s → ℕ)
    (V W : ∀ j, Between (Register α) (Register (α × Fin (n j))))
    {ε : ℝ} (hε : 0 ≤ ε) (hW : ∀ j, ‖W j‖ ≤ 1) (hV : ∀ j, ‖V j - W j‖ ≤ ε) :
    let Z := Register (ι × (∀ j, Fin (n j)))
    ∃ (T : Between (Register ι) Z) (term : Finset (Fin s) → Between (Register ι) Z),
      (∀ a b z, ⟪ket (b,z), T (ket a)⟫_ℂ =
        ∏ j, ⟪ket (e b j,z j), V j (ket (e a j))⟫_ℂ) ∧
      (∑ A, term A) = T ∧
      ∀ A, ‖term A‖ ≤ ε ^ A.card ∧
        ∀ a b z, ⟪ket (b,z), term A (ket a)⟫_ℂ =
          ∏ j, ⟪ket (e b j,z j), (if j ∈ A then V j - W j else W j) (ket (e a j))⟫_ℂ := by
  intro Z
  let X (A : Finset (Fin s)) (j : Fin s) := if j ∈ A then V j - W j else W j
  let T : Between (Register ι) Z := stationTensorExpand_map e n V
  let term (A : Finset (Fin s)) : Between (Register ι) Z := stationTensorExpand_map e n (X A)
  have hTerm (A : Finset (Fin s)) (a b : ι) (z : ∀ j, Fin (n j)) :
      ⟪ket (b,z), term A (ket a)⟫_ℂ =
        ∏ j, ⟪ket (e b j,z j), X A j (ket (e a j))⟫_ℂ :=
    stationTensorExpand_entry e n (X A) a b z
  have hT := stationTensorExpand_entry e n V
  refine ⟨T, term, hT, ?_, ?_⟩
  · apply onTotal (ket_total ι)
    intro a
    apply eqByTotal (ket_total (ι × (∀ j, Fin (n j))))
    rintro ⟨b,z⟩
    rw [sum_apply, inner_sum, hT a b z]
    let d (j : Fin s) := ⟪ket (e b j,z j), (V j - W j) (ket (e a j))⟫_ℂ
    let w (j : Fin s) := ⟪ket (e b j,z j), W j (ket (e a j))⟫_ℂ
    calc
      _ = ∑ A : Finset (Fin s), ∏ j, if j ∈ A then d j else w j := by
        apply Finset.sum_congr rfl
        intro A _
        rw [hTerm]
        apply Finset.prod_congr rfl
        intro j _
        change ⟪ket (e b j,z j), (if j ∈ A then V j - W j else W j) (ket (e a j))⟫_ℂ = _
        split_ifs <;> rfl
      _ = ∏ j, (d j + w j) := by
        rw [Fintype.prod_add]
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        change ⟪ket (e b j,z j), (V j - W j) (ket (e a j))⟫_ℂ +
          ⟪ket (e b j,z j), W j (ket (e a j))⟫_ℂ = _
        rw [← inner_add_right, ← add_apply, sub_add_cancel]
  · intro A
    refine ⟨?_, hTerm A⟩
    let f : (ι × (∀ j, Fin (n j))) ≃ (∀ j, α × Fin (n j)) :=
      { toFun := fun p j => (e p.1 j,p.2 j)
        invFun := fun p => (e.symm (fun j => (p j).1), fun j => (p j).2)
        left_inv := by
          rintro ⟨b,z⟩
          simp
        right_inv := by
          intro p
          funext j
          simp }
    have hNorm : ‖term A‖ ≤ ∏ j, ‖X A j‖ :=
      stationTensorNorm e f (X A) (term A) (by
        rintro a ⟨b,z⟩
        exact hTerm A a b z)
    calc
      _ ≤ ∏ j, ‖X A j‖ := hNorm
      _ ≤ ∏ j, (if j ∈ A then |ε| else 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        by_cases hj : j ∈ A
        · simpa only [X, ite_eq_left hj] using (hV j).trans (le_abs_self ε)
        · simpa only [X, ite_eq_right hj] using hW j
      _ = _ := by rw [abs_of_nonneg hε, Finset.prod_ite_mem_eq, Finset.prod_const]

end QG.Scalar.Measurements.Stations
