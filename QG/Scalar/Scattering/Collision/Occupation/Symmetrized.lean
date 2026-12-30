import QG.Canonical.Scattering

open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- The kernel is invariant under separate relabelings of the incoming and
outgoing legs, with momenta and spins relabeled together. -/
def PermutationKernel {r s : ℕ} (M : KernelRS r s) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) p q i j,
    M (p ∘ σ) (q ∘ τ) (i ∘ σ) (j ∘ τ) = M p q i j

/-- Contracting symmetrized packets averages the ordered contractions over
the two shell permutations. -/
theorem contraction_symmetrize {r s : ℕ} {M : KernelRS r s}
    (h : PermutationKernel M) (u : Sector r) (v : Sector s) (z : Shell r × Shell s) :
    contraction M (symmetrize u) (symmetrize v) z =
      (∑ σ : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin s),
        contraction M u v (z.1 ∘ σ, z.2 ∘ τ)) /
        ((r.factorial : ℂ) * s.factorial) := by
  let entry (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) (i : Spins r) (j : Spins s) :=
    conj (v (z.2 ∘ τ) (j ∘ τ)) * M z.1 z.2 i j * u (z.1 ∘ σ) (i ∘ σ)
  have reindex (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) :
      (∑ i, ∑ j, entry σ τ i j) = contraction M u v (z.1 ∘ σ, z.2 ∘ τ) := by
    let eσ : Spins r ≃ Spins r := Equiv.arrowCongr σ.symm (Equiv.refl Component)
    let eτ : Spins s ≃ Spins s := Equiv.arrowCongr τ.symm (Equiv.refl Component)
    let f (i : Spins r) (j : Spins s) :=
      conj (v (z.2 ∘ τ) j) * M (z.1 ∘ σ) (z.2 ∘ τ) i j * u (z.1 ∘ σ) i
    calc
      _ = ∑ i, ∑ j, f (eσ i) (eτ j) := by
        change (∑ i, ∑ j, entry σ τ i j) = ∑ i, ∑ j, f (i ∘ σ) (j ∘ τ)
        simp only [entry, f, h σ τ z.1 z.2]
      _ = ∑ i, ∑ j, f (eσ i) j :=
        Finset.sum_congr rfl fun i _ => eτ.sum_comp (f (eσ i))
      _ = ∑ i, ∑ j, f i j := eσ.sum_comp (fun i => ∑ j, f i j)
      _ = _ := rfl
  have reorder :
      (∑ i, ∑ j, ∑ σ, ∑ τ, entry σ τ i j) =
        ∑ σ, ∑ τ, ∑ i, ∑ j, entry σ τ i j := by
    calc
      _ = ∑ i, ∑ σ, ∑ j, ∑ τ, entry σ τ i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ σ, ∑ i, ∑ j, ∑ τ, entry σ τ i j := Finset.sum_comm
      _ = ∑ σ, ∑ i, ∑ τ, ∑ j, entry σ τ i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    _ = (∑ i, ∑ j, ∑ σ, ∑ τ, entry σ τ i j) / ((r.factorial : ℂ) * s.factorial) := by
      simp only [contraction, symmetrize, map_div₀, map_sum, map_natCast]
      conv_rhs => simp only [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      calc
        _ = ((∑ τ : Equiv.Perm (Fin s), conj (v (z.2 ∘ τ) (j ∘ τ))) * M z.1 z.2 i j *
              (∑ σ : Equiv.Perm (Fin r), u (z.1 ∘ σ) (i ∘ σ))) /
              ((r.factorial : ℂ) * s.factorial) := by
          rw [div_mul_eq_mul_div, div_mul_div_comm, mul_comm (s.factorial : ℂ)]
        _ = _ := by simp_rw [entry, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    _ = _ := by
      rw [reorder]
      simp_rw [reindex]

/-- Exchanging the ordered packets and taking the conjugate-transposed
kernel conjugates the contraction. -/
theorem contraction_adjoint {r s : ℕ} {M : KernelRS r s} {N : KernelRS s r}
    (h : ∀ p q i j, N q p j i = conj (M p q i j))
    (u : Sector r) (v : Sector s) (z : Shell r × Shell s) :
    contraction N v u z.swap = conj (contraction M u v z) := by
  simp only [contraction, Prod.fst_swap, Prod.snd_swap, map_sum, map_mul, h,
    Complex.conj_conj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    ac_rfl

end QG.Scalar.Scattering
