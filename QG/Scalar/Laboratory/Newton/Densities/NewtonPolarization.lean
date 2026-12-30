import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.BigOperators

/-! Algebraic polarization by signed subset sums of the diagonal. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
variable {n : ℕ}

/-- The permutation average preserves the diagonal of an algebraic multilinear map. -/
def newtonPolarize (p : MultilinearMap ℝ (fun _ : Fin n => E) F) :
    MultilinearMap ℝ (fun _ : Fin n => E) F :=
  (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), p.domDomCongr σ

theorem newtonPolarize_diagonal (p : MultilinearMap ℝ (fun _ : Fin n => E) F) (x : E) :
    newtonPolarize p (fun _ => x) = p (fun _ => x) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [newtonPolarize, smul_apply, sum_apply,
    MultilinearMap.domDomCongr_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]

private def selectorSign (b : Fin n → Bool) : ℝ :=
  ∏ i, if b i then 1 else -1

private def selectedSum (u : Fin n → E) (b : Fin n → Bool) : E :=
  ∑ i, if b i then u i else 0

private theorem selector_coefficient (τ : Fin n → Fin n) :
    (∑ b : Fin n → Bool, selectorSign b * (if ∀ j, b (τ j) = true then 1 else 0 : ℝ)) =
      if Function.Surjective τ then 1 else 0 := by
  classical
  let q (i : Fin n) (b : Bool) : ℝ := if b then 1 else if ∃ j, τ j = i then 0 else -1
  have factor (b : Fin n → Bool) :
      selectorSign b * (if ∀ j, b (τ j) = true then 1 else 0 : ℝ) = ∏ i, q i (b i) := by
    by_cases hb : ∀ j, b (τ j) = true
    · rw [ite_eq_left hb, mul_one, selectorSign]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : b i = true
      · simp [q, hi]
      · have hm : ¬ ∃ j, τ j = i := fun ⟨j, hj⟩ => hi (hj ▸ hb j)
        simp [q, hi, hm]
    · rw [ite_eq_right hb, mul_zero]
      push Not at hb
      obtain ⟨j, hj⟩ := hb
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (τ j))
      simp [q, hj, show ∃ i, τ i = τ j from ⟨j, rfl⟩]
  simp_rw [factor]
  rw [← Fintype.prod_sum]
  by_cases hτ : Function.Surjective τ
  · simp [q, hτ, show ∀ i, ∃ j, τ j = i from hτ]
  · obtain ⟨i, hi⟩ := not_forall.mp hτ
    rw [ite_eq_right hτ]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [q, hi]

private theorem selected_diagonal (p : MultilinearMap ℝ (fun _ : Fin n => E) F)
    (u : Fin n → E) (b : Fin n → Bool) :
    p (fun _ => selectedSum u b) = ∑ τ : Fin n → Fin n,
      (if ∀ j, b (τ j) = true then 1 else 0 : ℝ) • p (fun i => u (τ i)) := by
  classical
  unfold selectedSum
  rw [p.map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hb : ∀ j, b (τ j) = true
  · rw [ite_eq_left hb, one_smul]
    simp only [hb, ite_eq_left]
  · rw [ite_eq_right hb, zero_smul]
    push Not at hb
    obtain ⟨i, hi⟩ := hb
    exact p.map_coord_zero i (ite_eq_right hi)

omit [Module ℝ F] in
private theorem sum_surjective_eq_sum_perm (g : (Fin n → Fin n) → F) :
    (∑ τ : Fin n → Fin n, if Function.Surjective τ then g τ else 0) =
      ∑ σ : Equiv.Perm (Fin n), g σ := by
  classical
  let e : Equiv.Perm (Fin n) ≃ {τ : Fin n → Fin n // Function.Surjective τ} :=
    { toFun := fun σ => ⟨σ, σ.surjective⟩
      invFun := fun τ => Equiv.ofBijective τ.val τ.property.bijective_of_finite
      left_inv := fun σ => Equiv.ext fun _ => rfl
      right_inv := fun τ => Subtype.ext rfl }
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (e.sum_comp (fun τ => g τ.val)).symm

/-- Only the permutations survive the signed sum, including in degree zero. -/
theorem newtonPolarize_apply (p : MultilinearMap ℝ (fun _ : Fin n => E) F) (u : Fin n → E) :
    newtonPolarize p u =
      (n.factorial : ℝ)⁻¹ • ∑ b : Fin n → Bool, selectorSign b • p (fun _ => selectedSum u b) := by
  classical
  have hSum :
      (∑ b : Fin n → Bool, selectorSign b • p (fun _ => selectedSum u b)) =
        ∑ σ : Equiv.Perm (Fin n), p (fun i => u (σ i)) := by
    simp only [selected_diagonal, Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, selector_coefficient, ite_smul, one_smul, zero_smul]
    exact sum_surjective_eq_sum_perm (fun τ => p (fun i => u (τ i)))
  rw [hSum]
  simp only [newtonPolarize, smul_apply, sum_apply, MultilinearMap.domDomCongr_apply]

end QG.Scalar.Laboratory
