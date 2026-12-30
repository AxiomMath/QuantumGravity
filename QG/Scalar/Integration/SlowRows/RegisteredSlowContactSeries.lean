import QG.Scalar.Integration.SlowRows.RegisteredSlowActions

/-! Norm summation of the sharp contact blocks. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- An absolutely summable family of coefficients preserves the sharp contact
compression and action, with the corresponding norm and matrix-element sums. -/
theorem slow_contact_series (c : Constants) {τ : Type} [Fintype τ]
    (P Q : Op completedHilbert) (z : τ → (Fin 9 → ℕ) → ℂ)
    (hZ : ∀ t, Summable fun n => ‖z t n‖) (B : ℝ)
    (Y : τ → (Fin 9 → ℕ) → Op completedHilbert)
    (hY : ∀ t n, Y t n ∈ slowActions c ∧ ‖Y t n‖ ≤ B ∧ P * Y t n * Q = Y t n) :
    let T := ∑ t, ∑' n, z t n • Y t n
    (∀ t, Summable fun n => ‖z t n • Y t n‖) ∧ T ∈ slowActions c ∧
      ‖T‖ ≤ (∑ t, ∑' n, ‖z t n‖) * B ∧ P * T * Q = T ∧
      ∀ u v, ⟪u, T v⟫_ℂ = ∑ t, ∑' n, z t n * ⟪u, Y t n v⟫_ℂ := by
  intro T
  let F (t : τ) (n : Fin 9 → ℕ) := z t n • Y t n
  have hCost (t : τ) (n : Fin 9 → ℕ) : ‖F t n‖ ≤ ‖z t n‖ * B := by
    change ‖z t n • Y t n‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hY t n).2.1 (norm_nonneg _)
  have hAbs (t : τ) : Summable fun n => ‖F t n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hCost t) ((hZ t).mul_right B)
  have hSum (t : τ) : HasSum (F t) (∑' n, F t n) := (hAbs t).of_norm.hasSum
  have hMem (t : τ) : (∑' n, F t n) ∈ slowActions c :=
    slowActions_hasSum (hSum t) fun n => (slowActions c).smul_mem (z t n) (hY t n).1
  refine ⟨hAbs, (slowActions c).sum_mem fun t _ => hMem t, ?_, ?_, ?_⟩
  · change ‖∑ t, ∑' n, F t n‖ ≤ _
    calc
      _ ≤ ∑ t, ‖∑' n, F t n‖ := norm_sum_le _ _
      _ ≤ ∑ t, (∑' n, ‖z t n‖) * B := by
        refine Finset.sum_le_sum fun t _ => (norm_tsum_le_tsum_norm (hAbs t)).trans ?_
        exact ((hAbs t).tsum_le_tsum (hCost t) ((hZ t).mul_right B)).trans_eq tsum_mul_right
      _ = _ := (Finset.sum_mul _ _ _).symm
  · have hCut (t : τ) : P * (∑' n, F t n) * Q = ∑' n, F t n := by
      have h := ((hSum t).mul_left P).mul_right Q
      refine (h.congr_fun fun n => ?_).unique (hSum t)
      change z t n • Y t n = P * (z t n • Y t n) * Q
      rw [mul_smul_comm, smul_mul_assoc, (hY t n).2.2]
    change P * (∑ t, ∑' n, F t n) * Q = ∑ t, ∑' n, F t n
    simp only [Finset.mul_sum, Finset.sum_mul, hCut]
  · intro u v
    let L := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ completedHilbert.E v)
    change L (∑ t, ∑' n, F t n) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hRead : HasSum (fun n => z t n * ⟪u, Y t n v⟫_ℂ) (L (∑' n, F t n)) := by
      refine ((hSum t).mapL L).congr_fun fun n => ?_
      change z t n * ⟪u, Y t n v⟫_ℂ = ⟪u, (z t n • Y t n) v⟫_ℂ
      rw [smul_apply, inner_smul_right]
    exact hRead.tsum_eq.symm

end QG.Scalar.Integration.RegisteredSplitting
