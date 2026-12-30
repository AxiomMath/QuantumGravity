import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateDiagonal
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateTverberg
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMixture

/-! The simultaneous compression of Volume V, emission, with one isometry for the complete
finite family, at the strict rounded rank threshold. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace ComplexOrder

namespace QG.Scalar.Binding.PrivateCompression

variable {H : Hilbert} {n d : ℕ}

/-- Disjoint mixtures on the greedy diagonal family produce a common
scalar probability law for every input, including mixed matrix elements.
The strict bound is equivalent to d ≤ ⌈dim H / n²⌉ for positive n. -/
theorem effects (A : Fin n → Op H) (hA : ∀ k, 0 ≤ A k) (hsum : ∑ k, A k = 1)
    (hd : 0 < d) (hfit : (d - 1) * n * n < Module.finrank ℂ H.E) :
    ∃ (V : Iso (Dits d) H) (m : Fin n → ℝ), (∀ k, 0 ≤ m k) ∧ ∑ k, m k = 1 ∧
      ∀ k v u, ⟪V v, A k (V u)⟫_ℂ = (m k : ℂ) * ⟪v, u⟫_ℂ := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ r =>
    obtain ⟨e, he, hoff, hp, hmass, him⟩ := PrivateDiagonal.common_diagonal A hA hsum r hfit
    let x (i : Fin (r*n+1)) (k : Fin n) := (⟪e i, A k (e i)⟫_ℂ).re
    obtain ⟨w, m, hw, hn, hdis, hmean⟩ :=
      PrivateTverberg.disjoint_weights (r := r) x hmass
    obtain ⟨V, _, hV⟩ :=
      PrivateMixture.scalar_compression A e he hoff him w hw hn hdis m hmean
    refine ⟨V, m, ?_, ?_, hV⟩
    · intro k
      rw [← hmean 0 k]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw 0 i) (hp i k)
    · calc
        _ = ∑ k, ∑ i, w 0 i * x i k := Finset.sum_congr rfl fun k _ => (hmean 0 k).symm
        _ = 1 := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, show ∀ i, ∑ k, x i k = 1 from hmass, mul_one]
          exact hn 0

end QG.Scalar.Binding.PrivateCompression
