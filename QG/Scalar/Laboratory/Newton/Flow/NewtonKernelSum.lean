import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelLinear
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelZero

/-! Strong and weak jet prices for a fixed finite sum with at most five active terms. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Laboratory

open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

private theorem kernel_sum_prices {k : ℕ} {x : E} {f : ℕ → E → ℝ}
    {A B C : ℕ → ℝ} (I : Finset ℕ)
    (h : ∀ i ∈ I, NewtonKernelJets k x (f i) (A i) (B i) (C i)) :
    NewtonKernelJets k x (fun z => ∑ i ∈ I, f i z)
      (∑ i ∈ I, A i) (∑ i ∈ I, B i) (∑ i ∈ I, C i) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using newton_kernel_const_zero k x
  | @insert i I hi ih =>
    have hHead := h i (Finset.mem_insert_self i I)
    have hRest := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hHead.add hRest

/-- Summands outside the active set cost zero, so the prices depend only
on the bound of five for the cardinality of the active set. -/
theorem newton_kernel_sum {k : ℕ} {x : E} {f : ℕ → E → ℝ} {A B C : ℝ}
    {I J : Finset ℕ} (hJ : J.card ≤ 5) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hActive : ∀ i ∈ I, i ∈ J → NewtonKernelJets k x (f i) A B C)
    (hInactive : ∀ i ∈ I, i ∉ J → NewtonKernelJets k x (f i) 0 0 0) :
    NewtonKernelJets k x (fun z => ∑ i ∈ I, f i z) (5 * A) (5 * B) (5 * C) := by
  have h (i : ℕ) (hi : i ∈ I) : NewtonKernelJets k x (f i)
      (if i ∈ J then A else 0) (if i ∈ J then B else 0) (if i ∈ J then C else 0) := by
    by_cases hj : i ∈ J
    · simpa only [ite_eq_left hj] using hActive i hi hj
    · simpa only [ite_eq_right hj] using hInactive i hi hj
  have hCard : ((I ∩ J).card : ℝ) ≤ 5 := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hJ
  have hPrice (M : ℝ) (hM : 0 ≤ M) : (∑ i ∈ I, if i ∈ J then M else 0) ≤ 5 * M := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hCard hM
  exact (kernel_sum_prices I h).mono (hPrice A hA) (hPrice B hB) (hPrice C hC)

end QG.Scalar.Laboratory
