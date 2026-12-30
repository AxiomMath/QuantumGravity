import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Preimage

/-! Product majorants for truncating the Hilbert tensor of a multilinear form. -/

noncomputable section
open Filter Set
open scoped BigOperators Classical ENNReal Topology

namespace QG.Scalar.Fields

private theorem ennreal_tsum_prod_fin {n : ℕ} (I : Fin n → Type*)
    (w : ∀ i, I i → ℝ≥0∞) :
    (∑' a : ∀ i, I i, ∏ i, w i (a i)) = ∏ i, ∑' k, w i k := by
  induction n with
  | zero =>
    let : Unique (∀ i, I i) := uniqueOfSubsingleton (fun i => Fin.elim0 i)
    simp
  | succ n ih =>
    rw [← (Fin.consEquiv I).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right]

/-- The error on a rectangular projection is bounded by the sum of the
single-leg tails, with the full masses on the other legs. -/
theorem responseCalibration_tensor_tail_le_sum {J : Type*} {I : J → Type*} {n : ℕ}
    (slot : Fin n → J) (w : ∀ i, I (slot i) → ℝ≥0∞) (T : ∀ j, Finset (I j))
    (C : ℝ≥0∞) (f : (∀ i, I (slot i)) → ℝ≥0∞)
    (hf : ∀ a, f a ≤ C * ∏ i, w i (a i)) :
    let tail (i k : Fin n) (a : I (slot k)) :=
      if k = i ∧ a ∈ T (slot k) then 0 else w k a
    (∑' a : ∀ i, I (slot i), if ∀ i, a i ∈ T (slot i) then 0 else f a) ≤
      C * ∑ i, ∏ k, ∑' a, tail i k a := by
  classical
  intro tail
  calc
    _ ≤ ∑' a : ∀ i, I (slot i), ∑ i, C * ∏ k, tail i k (a k) := by
      apply ENNReal.tsum_le_tsum
      intro a
      by_cases h : ∀ i, a i ∈ T (slot i)
      · rw [ite_eq_left h]
        exact zero_le
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [ite_eq_right h]
        have he : (∏ k, tail i k (a k)) = ∏ k, w k (a k) := by
          apply Finset.prod_congr rfl
          intro k _
          by_cases hk : k = i
          · subst k
            simp [tail, hi]
          · simp [tail, hk]
        exact hf a |>.trans ((by rw [he] :
          C * ∏ k, w k (a k) = C * ∏ k, tail i k (a k)).le.trans
          (Finset.single_le_sum (f := fun j => C * ∏ k, tail j k (a k))
            (fun _ _ => zero_le) (Finset.mem_univ i)))
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
      simp_rw [ENNReal.tsum_mul_left, ennreal_tsum_prod_fin]

/-- One finite list for each label gives a uniform tensor error for any
coefficient family with the given product majorant. Each repeated label
uses the same list. The error is the sum of squared omitted coefficients. -/
theorem responseCalibration_uniform_tensor_tail {J : Type*} {I : J → Type*} {n : ℕ}
    (slot : Fin n → J) (w : ∀ i, I (slot i) → ℝ≥0∞)
    (hw : ∀ i, (∑' k, w i k) ≠ ∞) {C ε : ℝ≥0∞} (hC : C ≠ ∞) (hε : 0 < ε) :
    ∃ T : ∀ j, Finset (I j), ∀ f : (∀ i, I (slot i)) → ℝ≥0∞,
      (∀ a, f a ≤ C * ∏ i, w i (a i)) →
      (∑' a : ∀ i, I (slot i), if ∀ i, a i ∈ T (slot i) then 0 else f a) < ε := by
  classical
  let W (a : ∀ i, I (slot i)) : ℝ≥0∞ := C * ∏ i, w i (a i)
  have hW : (∑' a, W a) ≠ ∞ := by
    rw [show (∑' a, W a) = _ from ENNReal.tsum_mul_left, ennreal_tsum_prod_fin]
    exact ENNReal.mul_ne_top hC (ENNReal.prod_ne_top fun i _ => hw i)
  obtain ⟨S, hS⟩ := ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero hW)).2 ε hε).exists
  let U : Finset (Σ j, I j) := S.biUnion fun a => Finset.univ.image fun i => ⟨slot i, a i⟩
  let T (j : J) := U.preimage (Sigma.mk j) sigma_mk_injective.injOn
  have hU (a : ∀ i, I (slot i)) (ha : a ∈ S) : ∀ i, a i ∈ T (slot i) := by
    intro i
    change a i ∈ U.preimage _ _
    rw [Finset.mem_preimage]
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  refine ⟨T, fun f hf => lt_of_le_of_lt ?_ hS⟩
  change _ ≤ ∑' b : ↥((S : Set (∀ i, I (slot i)))ᶜ), W b
  rw [tsum_subtype]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : a ∈ S
  · simp [ha, hU a ha]
  · rw [indicator_of_mem (show a ∈ (S : Set (∀ i, I (slot i)))ᶜ from ha)]
    split
    · exact zero_le
    · exact hf a

end QG.Scalar.Fields
