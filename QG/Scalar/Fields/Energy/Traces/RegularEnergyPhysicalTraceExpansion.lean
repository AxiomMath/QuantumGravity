import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceAssembly
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceCoefficient
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceHessian

/-! The finite rank-one expansion of the actual four exterior factors
and projected quotient in the two amplitude slots. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

universe u
variable {Y E H S : Type u} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {ι : Type*} [Fintype ι]

/-- Indices for the two white slots, both on the quotient, split, or
assigned to distinct exterior factors. -/
abbrev PhysicalTraceIndex (ι : Type*) :=
  (ι × ι) ⊕ ((Fin 4 × ι × Bool) ⊕ (Fin 4 × Fin 4))

omit [CompleteSpace H] [FiniteDimensional ℝ S] in
theorem physicalTrace_basis_expansion (basis : OrthonormalBasis ι ℝ S)
    (l : Fin 4 → ℝ) (p : Fin 4 → H →L[ℝ] ℝ)
    (β : S → ℝ) (hβ : ContDiff ℝ 2 β) (s : S) (Q : H →L[ℝ] S) (u v : H) :
    let Ξ (a : ι) (w : H) := ⟪basis a, Q w⟫_ℝ
    let F (w : H) := (∏ i, (l i + p i w)) * β (s + Q w)
    fderiv ℝ (fderiv ℝ F) 0 v u =
      (∑ a : ι, ∑ b : ι, (∏ i, l i) *
        fderiv ℝ (fderiv ℝ β) s (basis b) (basis a) * Ξ a u * Ξ b v) +
      (∑ i : Fin 4, ∑ a : ι, (∏ k ∈ Finset.univ.erase i, l k) *
        fderiv ℝ β s (basis a) * (p i u * Ξ a v + Ξ a u * p i v)) +
      (∑ i, ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, l k) * β s * p i u * p j v) := by
  intro Ξ F
  rw [physicalTrace_point_hessian l p β hβ s Q u v]
  have hQ (w : H) : Q w = ∑ a : ι, Ξ a w • basis a := by
    rw [← basis.sum_repr (Q w)]
    simp only [OrthonormalBasis.repr_apply_apply, Ξ]
  congr 1
  congr 1
  · conv_lhs =>
      rw [hQ u, hQ v]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hQ u, hQ v]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

omit [CompleteSpace H] [FiniteDimensional ℝ S] in
theorem physicalTrace_basis_index (basis : OrthonormalBasis ι ℝ S)
    (l : Fin 4 → ℝ) (p : Fin 4 → H →L[ℝ] ℝ)
    (β : S → ℝ) (hβ : ContDiff ℝ 2 β) (s : S) (Q : H →L[ℝ] S) (u v : H) :
    let Ξ (a : ι) (w : H) := ⟪basis a, Q w⟫_ℝ
    let F (w : H) := (∏ i, (l i + p i w)) * β (s + Q w)
    fderiv ℝ (fderiv ℝ F) 0 v u = ∑ a : PhysicalTraceIndex ι,
      match a with
      | .inl (a, b) => (∏ i, l i) *
        fderiv ℝ (fderiv ℝ β) s (basis b) (basis a) * Ξ a u * Ξ b v
      | .inr (.inl (i, a, false)) => (∏ k ∈ Finset.univ.erase i, l k) *
        fderiv ℝ β s (basis a) * p i u * Ξ a v
      | .inr (.inl (i, a, true)) => (∏ k ∈ Finset.univ.erase i, l k) *
        fderiv ℝ β s (basis a) * Ξ a u * p i v
      | .inr (.inr (i, j)) => if j = i then 0 else
        (∏ k ∈ (Finset.univ.erase i).erase j, l k) * β s * p i u * p j v := by
  intro Ξ F
  rw [physicalTrace_basis_expansion basis l p β hβ s Q u v]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type]
  simp only
  rw [add_assoc]
  congr 1
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]
    ring
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he (j : Fin 4) :
        (if j = i then 0 else (∏ k ∈ (Finset.univ.erase i).erase j, l k) * β s * p i u * p j v) =
          if j ≠ i then (∏ k ∈ (Finset.univ.erase i).erase j, l k) * β s * p i u * p j v else 0 := by
      by_cases h : j = i <;> simp [h]
    simp only [he]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [eq_comm]

end QG.Scalar.Fields
