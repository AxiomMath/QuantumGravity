import QG.ScalarModel.WordArray
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A common reflection for a family of matched laboratory vectors. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel

set_option autoImplicit false

variable {H : Hilbert} (D : Set H.E)

private theorem mem_orthogonal_span_iff {v : H.E} :
    v ∈ (Submodule.span ℂ D)ᗮ ↔ ∀ d ∈ D, ⟪d, v⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h d hd => h d (Submodule.subset_span hd), fun h u hu => ?_⟩
  refine Submodule.span_induction h (inner_zero_left _) ?_ ?_ hu
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_left, hx, mul_zero]

/-- Reflect through the orthogonal complement of the span of the differences. -/
def exchange : Unitary H H := (Submodule.span ℂ D)ᗮ.reflection

theorem exchange_involutive : Function.Involutive (exchange D) :=
  Submodule.reflection_involutive _

theorem exchange_fixes {v : H.E} (h : ∀ d ∈ D, ⟪d, v⟫_ℂ = 0) : exchange D v = v :=
  Submodule.reflection_mem_subspace_eq_self ((mem_orthogonal_span_iff D).mpr h)

theorem exchange_pair {a b : H.E} (hd : a - b ∈ D)
    (hs : ∀ d ∈ D, ⟪d, a + b⟫_ℂ = 0) : exchange D a = b := by
  have hSum := exchange_fixes D hs
  have hDiff : exchange D (a - b) = -(a - b) :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      ((Submodule.span ℂ D).le_orthogonal_orthogonal (Submodule.subset_span hd))
  rw [map_add] at hSum
  rw [map_sub] at hDiff
  apply smul_right_injective H.E (two_ne_zero : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • exchange D a = (2 : ℂ) • b
  rw [two_smul, two_smul]
  calc
    _ = (exchange D a + exchange D b) + (exchange D a - exchange D b) := by abel
    _ = _ := by rw [hSum, hDiff]; abel

/-- An additive map commutes with the exchange if it and its adjoint in the
orthogonality relation preserve the set of differences. -/
theorem exchange_commute (A B : H.E → H.E)
    (hadd : ∀ u v, A (u + v) = A u + A v)
    (horth : ∀ u v, ⟪A u, v⟫_ℂ = 0 ↔ ⟪u, B v⟫_ℂ = 0)
    (ha : Set.MapsTo A D D) (hb : Set.MapsTo B D D) :
    Function.Commute (exchange D) A := by
  let K := (Submodule.span ℂ D)ᗮ
  have hA {v : H.E} (hv : v ∈ K) : A v ∈ K := by
    apply (mem_orthogonal_span_iff D).mpr
    intro d hd
    apply inner_eq_zero_symm.mp
    apply (horth v d).mpr
    exact inner_eq_zero_symm.mp ((mem_orthogonal_span_iff D).mp hv _ (hb hd))
  have hB {v : H.E} (hv : v ∈ K) : B v ∈ K := by
    apply (mem_orthogonal_span_iff D).mpr
    intro d hd
    exact (horth d v).mp ((mem_orthogonal_span_iff D).mp hv _ (ha hd))
  have hAorth {v : H.E} (hv : v ∈ Kᗮ) : A v ∈ Kᗮ := by
    refine (K.mem_orthogonal' _).mpr fun w hw => (horth v w).mpr ?_
    exact (K.mem_orthogonal' _).mp hv _ (hB hw)
  have hNeg (v : H.E) : A (-v) = -A v := (AddMonoidHom.mk' A hadd).map_neg v
  intro v
  obtain ⟨p, hp, q, hq, rfl⟩ := K.exists_add_mem_mem_orthogonal v
  change K.reflection (A (p + q)) = A (K.reflection (p + q))
  rw [hadd, map_add, map_add, K.reflection_mem_subspace_eq_self (hA hp),
    K.reflection_mem_subspace_eq_self hp,
    K.reflection_mem_subspace_orthogonalComplement_eq_neg (hAorth hq),
    K.reflection_mem_subspace_orthogonalComplement_eq_neg hq, hadd, hNeg]

end QG.Scalar.Measurements.Laboratory
