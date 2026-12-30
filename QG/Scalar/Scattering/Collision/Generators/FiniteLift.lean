import QG.Scalar.Scattering.Clustering.LiftSupport
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Finite lift cutoffs are compatible. The lift determines symmetric matrix
elements on finite-count states and kills the zero- and one-particle subspace. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {M : BlockLaw} {N K : ℕ} {u v : x.H.E}

theorem liftElement_stable (p : Packets x) (M : BlockLaw) (h : N ≤ K)
    (hu : finiteCount x N u) (hv : finiteCount x N v) :
    liftElement p M N u v = liftElement p M K u v := by
  let f (a b : ℕ) :=
    ∑ n ∈ Finset.range (min a b + 1), lifted p M (a-n) (b-n) n u v
  have hsub : Finset.range (N+1) ⊆ Finset.range (K+1) := Finset.range_mono (by omega)
  calc
    _ = ∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (K+1), f a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_subset hsub
      intro b _ hb
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_range] at hb hn
      exact lifted_zero_wave p M _ _ (.inr ((finiteCount_iff N v).mp hv _ (by omega)))
    _ = liftElement p M K u v := by
      apply Finset.sum_subset hsub
      intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_range] at ha hn
      exact lifted_zero_wave p M _ _ (.inl ((finiteCount_iff N u).mp hu _ (by omega)))

theorem liftElement_low_left (p : Packets x) (M : BlockLaw) (K : ℕ)
    (hu : finiteCount x 1 u) (v : x.H.E) : liftElement p M K u v = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun n _ => ?_
  by_cases ha : 2 ≤ a - n
  · exact lifted_zero_wave p M _ _ (.inl ((finiteCount_iff 1 u).mp hu _ (by omega)))
  simp [lifted, ha]

theorem liftElement_low_right (p : Packets x) (M : BlockLaw) (K : ℕ)
    (u : x.H.E) (hv : finiteCount x 1 v) : liftElement p M K u v = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun n _ => ?_
  by_cases hb : 2 ≤ b - n
  · exact lifted_zero_wave p M _ _ (.inr ((finiteCount_iff 1 v).mp hv _ (by omega)))
  simp [lifted, hb]

theorem symmetric_lift_cutoffs (p : Packets x) (hM : SymmetricBlocks M)
    (hu : finiteCount x N u) (hv : finiteCount x N v)
    (hu' : finiteCount x K u) (hv' : finiteCount x K v) :
    liftElement p M K v u = conj (liftElement p M N u v) := by
  rw [liftElement_adjoint p hM]
  rcases le_total N K with h | h
  · rw [liftElement_stable p M h hu hv]
  · rw [liftElement_stable p M h hu' hv']

end QG.Scalar.Scattering
