import QG.Scalar.Scattering.Trees.Vertices.CoeffProduct
import QG.Scalar.Scattering.Trees.Vertices.CoeffMonomial
import QG.Scalar.Scattering.Trees.Vertices.ActionSmooth

/-! The square-free determinant coefficient in four spacetime dimensions. -/

noncomputable section
open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem coefficient_mul_four (A : Finset ι) {f₀ f₁ f₂ f₃ : (ι → ℝ) → ℂ}
    (h₀ : ContDiffAt ℝ ∞ f₀ 0) (h₁ : ContDiffAt ℝ ∞ f₁ 0)
    (h₂ : ContDiffAt ℝ ∞ f₂ 0) (h₃ : ContDiffAt ℝ ∞ f₃ 0) :
    coefficient A (fun t => f₀ t * f₁ t * f₂ t * f₃ t) =
      ∑ B ∈ A.powerset, ∑ C ∈ (A \ B).powerset, ∑ D ∈ ((A \ B) \ C).powerset,
        coefficient B f₀ * coefficient C f₁ * coefficient D f₂ *
          coefficient (((A \ B) \ C) \ D) f₃ := by
  simp only [mul_assoc]
  rw [coefficient_mul A h₀ (h₁.mul (h₂.mul h₃))]
  simp_rw [coefficient_mul _ h₁ (h₂.mul h₃), coefficient_mul _ h₂ h₃, Finset.mul_sum]

/-- Each permutation contributes the convolution over ordered decompositions of the
coordinate set among its four matrix entries. -/
theorem coefficient_det (A : Finset ι) {g : (ι → ℝ) → CTensor}
    (hg : ContDiffAt ℝ ∞ g 0) :
    coefficient A (fun t => (g t).det) =
      ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ B ∈ A.powerset, ∑ C ∈ (A \ B).powerset, ∑ D ∈ ((A \ B) \ C).powerset,
          coefficient B (fun t => g t (σ 0) 0) *
            coefficient C (fun t => g t (σ 1) 1) *
            coefficient D (fun t => g t (σ 2) 2) *
            coefficient (((A \ B) \ C) \ D) (fun t => g t (σ 3) 3) := by
  let entry (σ : Equiv.Perm Index) (i : Index) (t : ι → ℝ) := g t (σ i) i
  have hs (σ : Equiv.Perm Index) (i : Index) : ContDiffAt ℝ ∞ (entry σ i) 0 :=
    smooth_matrix_entry hg (σ i) i
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  change coefficient A (fun t => ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (entry σ 0 t * entry σ 1 t * entry σ 2 t * entry σ 3 t)) = _
  have hprod (σ : Equiv.Perm Index) :
      ContDiffAt ℝ ∞ (fun t => entry σ 0 t * entry σ 1 t * entry σ 2 t * entry σ 3 t) 0 :=
    (((hs σ 0).mul (hs σ 1)).mul (hs σ 2)).mul (hs σ 3)
  rw [coefficient_sum A Finset.univ _ (fun σ _ => contDiffAt_const.mul (hprod σ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show coefficient A (fun t => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (entry σ 0 t * entry σ 1 t * entry σ 2 t * entry σ 3 t)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        coefficient A (fun t => entry σ 0 t * entry σ 1 t * entry σ 2 t * entry σ 3 t) from
      coefficient_clm (ContinuousLinearMap.mul ℝ ℂ ((Equiv.Perm.sign σ : ℤ) : ℂ)) A (hprod σ),
    coefficient_mul_four A (hs σ 0) (hs σ 1) (hs σ 2) (hs σ 3)]

end QG.Scalar.Scattering
