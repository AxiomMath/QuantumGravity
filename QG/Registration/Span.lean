import QG.Foundations.Targets

/-! Equal Gram kernels identify the algebraic spans, including all null relations.
The index can be any type. -/

noncomputable section
open Finsupp LinearMap
open scoped InnerProductSpace

namespace QG.Registration

variable {X F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : X → F} {w : X → H} (h : Matrix.gram ℂ v = Matrix.gram ℂ w)

include h in
theorem combination_norm (f : X →₀ ℂ) :
    ‖linearCombination ℂ v f‖ = ‖linearCombination ℂ w f‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (linearCombination ℂ w f),
    ← form_gram, ← form_gram, h]

include h in
theorem combination_ker :
    ker (linearCombination ℂ v) = ker (linearCombination ℂ w) := by
  ext f
  rw [mem_ker, mem_ker, ← norm_eq_zero, combination_norm h, norm_eq_zero]

/-- Descend the identity on coefficients through the common null space. -/
def spanLinearEquiv :
    range (linearCombination ℂ v) ≃ₗ[ℂ] range (linearCombination ℂ w) :=
  (linearCombination ℂ v).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (combination_ker h)).trans
      (linearCombination ℂ w).quotKerEquivRange)

theorem spanLinearEquiv_apply (f : X →₀ ℂ) :
    spanLinearEquiv h ((linearCombination ℂ v).rangeRestrict f) =
      (linearCombination ℂ w).rangeRestrict f := by
  apply Subtype.ext
  change (spanLinearEquiv h
    ((linearCombination ℂ v).quotKerEquivRange (Submodule.Quotient.mk f)) : H) = _
  rw [spanLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

def spanEquiv :
    range (linearCombination ℂ v) ≃ₗᵢ[ℂ] range (linearCombination ℂ w) where
  toLinearEquiv := spanLinearEquiv h
  norm_map' x := by
    obtain ⟨f, rfl⟩ := (linearCombination ℂ v).surjective_rangeRestrict x
    rw [spanLinearEquiv_apply]
    exact (combination_norm h f).symm

theorem spanEquiv_apply (f : X →₀ ℂ) :
    spanEquiv h ((linearCombination ℂ v).rangeRestrict f) =
      (linearCombination ℂ w).rangeRestrict f :=
  spanLinearEquiv_apply h f

theorem spanEquiv_unique
    (U : range (linearCombination ℂ v) ≃ₗᵢ[ℂ] range (linearCombination ℂ w))
    (hU : ∀ i, U ((linearCombination ℂ v).rangeRestrict (single i 1)) =
      (linearCombination ℂ w).rangeRestrict (single i 1)) :
    U = spanEquiv h := by
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨f, rfl⟩ := (linearCombination ℂ v).surjective_rangeRestrict x
  rw [spanEquiv_apply]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single i c => rw [← smul_single_one i c, map_smul, map_smul, map_smul, hU]

end QG.Registration
