import QG.Scalar.Scattering.Trees.Expansion.FastTreeOperator

/-! At each chronological step, the surviving coefficient has a global
Lipschitz representative. The discarded part needs only a size bound
on the same box. -/

noncomputable section
open Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson

/-- Physical row on the part where at least one leg is hard. -/
structure LateTreeRow (K : FastTreeKernel) (δ B : ℝ) : Prop where
  size : ∀ x y d p, δ ≤ ‖planeTriple p‖ → ‖K x y d p‖ ≤ B
  lip : ∀ x y d p q, δ ≤ ‖planeTriple p‖ → δ ≤ ‖planeTriple q‖ →
    ‖K x y d p - K x y d q‖ ≤ B * ‖p - q‖
  support : ∀ x y d p, δ ≤ ‖planeTriple p‖ → K x y d p ≠ 0 →
    ∀ i, ‖planeTriple p i‖ ∈ Icc (δ^2/16) 1

/-- A pointwise bound with a lower and upper leg cutoff. -/
structure LateTreeBox {m : ℕ} (u : Sector m) (δ D : ℝ) : Prop where
  size : ∀ k i, ‖u k i‖ ≤ D
  support : ∀ k i, u k i ≠ 0 → ∀ j, ‖k j‖ ∈ Icc δ 1

/-- Regularity required only of the amplitudes after removing the group phases. -/
structure LateTreeProfile {m : ℕ} (u : Sector m) (δ D : ℝ) : Prop extends LateTreeBox u δ D where
  lip : ∀ k l i, ‖u k i - u l i‖ ≤ D * ‖k - l‖

/-- One spin summand in the contraction, before the relative integration. -/
def lateJoinEntry (K : FastTreeKernel) {m : ℕ} (u : Sector (m+2)) (i : Spins (m+1))
    (x y : Component) (k : Shell (m+1)) (p : Space3) : ℂ :=
  conj (K x y (i 0) (p,k 0 - p)) * u (fastTreeDaughters k p) (Fin.cons x (Fin.cons y (Fin.tail i)))

end QG.Scalar.Scattering
