import QG.Approximation.Symbols.Laplace
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Equal exponents at fixed total degree force equality of the full monomial, including its zeroth coordinate. Absolute summability justifies the expansion into ordered tuples. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {d : ℕ}

def extendedFrequency (D : ShapeFlow) : ℕ → ℝ
  | 0 => 0
  | i+1 => D.freq i

def tupleFrequency (D : ShapeFlow) (t : Fin d → ℕ) := ∑ i, extendedFrequency D (t i)

theorem extended_range (D : ShapeFlow) (j : ℕ) : extendedFrequency D j ∈ Set.Icc 0 1 := by
  cases j with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ j => exact Set.Ioo_subset_Icc_self (D.range j)

theorem frequency_range (D : ShapeFlow) (t : Fin d → ℕ) :
    tupleFrequency D t ∈ Set.Icc 0 ((d:ℝ)+1) := by
  have hx := extended_range D
  refine ⟨sum_nonneg fun _ _ => (hx _).1,?_⟩
  have ht : tupleFrequency D t ≤ ∑ _ : Fin d, (1:ℝ) := sum_le_sum fun _ _ => (hx _).2
  simpa using ht.trans (show (∑ _ : Fin d, (1:ℝ)) ≤ (d:ℝ)+1 by simp)

def multiplicity (t : Fin d → ℕ) (j : ℕ) := #{i | t i = j}

theorem tuple_total (t : Fin d → ℕ) {n : ℕ} (ht : ∀ i, t i ≤ n) :
    ∑ j ∈ range n, multiplicity t (j+1) + multiplicity t 0 = d := by
  rw [← sum_range_succ' (multiplicity t)]
  have h := sum_fiberwise_of_maps_to (s := univ) (t := range (n+1)) (g := t)
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (ht i))) (fun _ => (1:ℕ))
  simpa only [multiplicity,sum_const, smul_eq_mul,mul_one,card_univ,Fintype.card_fin] using h

theorem tuple_sum (D : ShapeFlow) (t : Fin d → ℕ) {n : ℕ} (ht : ∀ i, t i ≤ n) :
    tupleFrequency D t = ∑ j ∈ range n, (multiplicity t (j+1):ℚ) • D.freq j := by
  unfold tupleFrequency
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (n+1)) (g := t)
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (ht i))),sum_range_succ']
  have he (j : ℕ) : (∑ i : Fin d with t i = j, extendedFrequency D (t i)) =
      (multiplicity t j:ℚ) • extendedFrequency D j := by
    rw [Nat.cast_smul_eq_nsmul,multiplicity,← sum_const]
    exact sum_congr rfl fun _ hi => congrArg _ (mem_filter.mp hi).2
  simp_rw [he,extendedFrequency,smul_zero,add_zero]

theorem tuple_prod {A : Type*} [CommMonoid A] (f : ℕ → A)
    (t : Fin d → ℕ) {n : ℕ} (ht : ∀ i, t i ≤ n) :
    (∏ i, f (t i)) = (∏ j ∈ range n, f (j+1) ^ multiplicity t (j+1)) *
      f 0 ^ multiplicity t 0 := by
  rw [← prod_fiberwise_of_maps_to (s := univ) (t := range (n+1)) (g := t)
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (ht i))),prod_range_succ']
  have he (j : ℕ) : (∏ i : Fin d with t i = j, f (t i)) = f j ^ multiplicity t j := by
    rw [multiplicity,← prod_const]
    exact prod_congr rfl fun _ hi => congrArg _ (mem_filter.mp hi).2
  simp_rw [he]

theorem same_frequency {A : Type*} [CommMonoid A] (D : ShapeFlow) (f : ℕ → A)
    (t u : Fin d → ℕ) (he : tupleFrequency D t = tupleFrequency D u) :
    ∏ i, f (t i) = ∏ i, f (u i) := by
  let n := max (univ.sup t) (univ.sup u)
  have ht (i) : t i ≤ n := (le_sup (f := t) (mem_univ i)).trans (le_max_left _ _)
  have hu (i) : u i ≤ n := (le_sup (f := u) (mem_univ i)).trans (le_max_right _ _)
  rw [tuple_sum D t ht, tuple_sum D u hu] at he
  have h (i) (hi : i ∈ range n) : multiplicity t (i+1) = multiplicity u (i+1) := by
    have hi' := linearIndependent_iff'.mp D.independent (range n)
      (fun j => (multiplicity t (j+1):ℚ) - (multiplicity u (j+1):ℚ)) (by
        simp_rw [sub_smul,sum_sub_distrib,he,sub_self]) i hi
    exact_mod_cast sub_eq_zero.mp hi'
  have h0 : multiplicity t 0 = multiplicity u 0 := by
    have ht' := tuple_total t ht
    rw [sum_congr rfl h] at ht'
    exact Nat.add_left_cancel (ht'.trans (tuple_total u hu).symm)
  rw [tuple_prod f t ht,tuple_prod f u hu,h0]
  exact congrArg (· * _) (prod_congr rfl fun i hi => congrArg (f (i+1) ^ ·) (h i hi))

theorem tuple_power {A : Type*} [NormedCommRing A] [CompleteSpace A] {f : ℕ → A}
    (h : Summable fun i => ‖f i‖) (d : ℕ) :
    (Summable fun t : Fin d → ℕ => ‖∏ i, f (t i)‖) ∧
    HasSum (fun t : Fin d → ℕ => ∏ i, f (t i)) ((∑' i, f i)^d) := by
  induction d with
  | zero => exact ⟨(hasSum_fintype _).summable,by simp⟩
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    have he (p : ℕ × (Fin d → ℕ)) : ∏ i, f (e p i) = f p.1 * ∏ i, f (p.2 i) := by
      rw [Fin.prod_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [← e.summable_iff,← e.hasSum_iff, pow_succ']
    simp only [Function.comp_def,he]
    let g := fun t : Fin d → ℕ => ∏ i, f (t i)
    have ha : Summable (fun i => ‖g i‖) := ih.1
    have hg : HasSum g ((∑' i, f i)^d) := ih.2
    have hm := Summable.mul_norm (f := f) (g := g) h ha
    have hf : HasSum f (∑' i, f i) := h.of_norm.hasSum
    have hh := HasSum.mul (f := f) (g := g) hf hg hm.of_norm
    exact ⟨hm, hh⟩

end QG.Approximation
