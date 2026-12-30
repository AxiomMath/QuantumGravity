import QG.Boson.Completion
import QG.ScalarModel.WordArray
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The added read onto the spatial complement of the original range. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {R : completedHilbert.E →L[ℂ] E} {W : Submodule ℂ E} {A : Op completedHilbert}

/-- Transport the input range to the orthogonal complement of the original
range inside the spatial subspace. -/
def lineAdditional (e : A.range ≃ₗᵢ[ℂ] ↥(W ⊓ R.rangeᗮ)) :
    completedHilbert.E →L[ℂ] E :=
  (W ⊓ R.rangeᗮ).subtypeL.comp
    (e.toLinearIsometry.toContinuousLinearMap.comp A.rangeRestrict)

theorem lineAdditional_norm (e : A.range ≃ₗᵢ[ℂ] ↥(W ⊓ R.rangeᗮ))
    (v : completedHilbert.E) : ‖lineAdditional e v‖ = ‖A v‖ :=
  e.norm_map (A.rangeRestrict v)

theorem lineAdditional_range (e : A.range ≃ₗᵢ[ℂ] ↥(W ⊓ R.rangeᗮ)) :
    (lineAdditional e).range = W ⊓ R.rangeᗮ := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (e (A.rangeRestrict v)).property
  · intro w hw
    obtain ⟨q, hq⟩ := e.surjective ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := A.toLinearMap.surjective_rangeRestrict q
    exact ⟨v, congrArg Subtype.val hq⟩

end QG.Scalar.Integration.RegisteredClockBlocks
