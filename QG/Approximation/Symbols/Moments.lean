import QG.Approximation.Symbols.Frequencies
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Extract every monomial from the powers on any open subinterval. This is a linear density statement. Multiplication of the different directional tests is unnecessary. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {v : ℕ → C(X,ℝ)} {M : Submodule ℝ C(X,ℝ)} {s : Set ℝ}

theorem laplace_power (D : ShapeFlow) (hv : Summable fun i => ‖v i‖)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) (d : ℕ) :
    laplace (tupleFrequency D) (fun t : Fin d → ℕ => ∏ i, v (t i)) x =
      laplace (extendedFrequency D) v x ^ d := by
  have h := (tuple_power (laplace_bound (extended_range D) hv hx) d).2.tsum_eq
  unfold laplace
  refine Eq.trans ?_ h
  exact tsum_congr fun t => by
    rw [tupleFrequency,sum_mul,Real.exp_sum,prod_smul]

theorem monomial_mem (D : ShapeFlow) (hs : s ⊆ Set.Ioo 0 1) (ho : IsOpen s)
    (hn : s.Nonempty) (hc : IsClosed (M : Set C(X,ℝ)))
    (hv : Summable fun i => ‖v i‖) {d : ℕ}
    (hm : ∀ x ∈ s, laplace (extendedFrequency D) v x ^ d ∈ M) (t : Fin d → ℕ) :
    ∏ i, v (t i) ∈ M := by
  have h : LaplaceIn M s (tupleFrequency D) (fun u : Fin d → ℕ => ∏ i, v (u i)) := by
    refine ⟨(tuple_power hv d).1,fun x hx => ?_⟩
    rw [laplace_power D hv (Set.Ioo_subset_Icc_self (hs hx))]
    exact hm x hx
  exact h.atom (frequency_range D) hs ho hc (by positivity) hn t
    (fun i => same_frequency D v i t)

variable {ι : Type*} (f : ι → C(X,ℝ))

def products : Set C(X,ℝ) := {z | ∃ d, ∃ t : Fin d → ι, z = ∏ i, f (t i)}

def polynomialSpan := Submodule.span ℝ (products f)

omit [CompactSpace X] in
theorem multiply_mem (i : ι) (z : C(X,ℝ)) (hz : z ∈ polynomialSpan f) :
    f i * z ∈ polynomialSpan f := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨d,t,rfl⟩ := hz
    apply Submodule.subset_span
    refine ⟨d+1,Fin.cons i t,?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
  | zero => rw [mul_zero]; exact (polynomialSpan f).zero_mem
  | add _ _ _ _ hx hy => rw [mul_add]; exact (polynomialSpan f).add_mem hx hy
  | smul r z _ h => rw [mul_smul_comm]; exact (polynomialSpan f).smul_mem r h

def multipliers (N : Submodule ℝ C(X,ℝ)) : Subalgebra ℝ C(X,ℝ) where
  carrier := {p | ∀ z ∈ N, p * z ∈ N}
  zero_mem' z _ := by rw [zero_mul]; exact N.zero_mem
  one_mem' z hz := by rwa [one_mul]
  add_mem' ha hb z hz := by rw [add_mul]; exact N.add_mem (ha z hz) (hb z hz)
  mul_mem' ha hb z hz := by rw [mul_assoc]; exact ha _ (hb z hz)
  algebraMap_mem' a z hz := by rw [← Algebra.smul_def]; exact N.smul_mem a hz

theorem products_total (hf : ∀ x y : X, x ≠ y → ∃ i, f i x ≠ f i y)
    (hc : IsClosed (M : Set C(X,ℝ)))
    (hm : ∀ d, ∀ t : Fin d → ι, ∏ i, f (t i) ∈ M) (z : C(X,ℝ)) : z ∈ M := by
  let A := multipliers (polynomialSpan f)
  have hs : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hf x y hxy
    exact ⟨f i, ⟨f i, multiply_mem f i,rfl⟩,hi⟩
  have ha : polynomialSpan f ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,t,rfl⟩
    exact hm d t
  have hsub : (A : Set C(X,ℝ)) ⊆ (M : Set C(X,ℝ)) := by
    intro p hp
    apply ha
    have hone : (1 : C(X,ℝ)) ∈ polynomialSpan f :=
      Submodule.subset_span ⟨0,Fin.elim0,by simp⟩
    simpa only [mul_one] using (show ∀ y ∈ polynomialSpan f, p*y ∈ polynomialSpan f from hp) _ hone
  exact closure_minimal hsub hc
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hs z)

theorem laplace_total (D : ShapeFlow) (hs : s ⊆ Set.Ioo 0 1) (ho : IsOpen s)
    (hn : s.Nonempty) (hc : IsClosed (M : Set C(X,ℝ)))
    (hv : Summable fun i => ‖v i‖) (hsep : ∀ x y : X, x ≠ y → ∃ i, v i x ≠ v i y)
    (hm : ∀ d : ℕ, ∀ x ∈ s, laplace (extendedFrequency D) v x ^ d ∈ M)
    (z : C(X,ℝ)) : z ∈ M :=
  products_total v hsep hc (fun d => monomial_mem D hs ho hn hc hv (hm d)) z

end QG.Approximation
