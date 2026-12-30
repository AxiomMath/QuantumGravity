import QG.Scalar.Scattering.Trees.Expansion.FastTreeFilter

/-! The multiplier for a finite selection of the dated gap shells. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- Sum the selected gap shells in the comoving momentum variables. -/
def responseGapMask (cut : ShearCut) (D : RareGapCut) (L : ℝ) (I : Finset ℕ)
    (z : Space3 × Space3) : ℝ :=
  ∑ i ∈ I, rareReturn_gapShell cut D i (L⁻¹ • z)

/-- The finite gap mask is measurable and pointwise bounded by one. -/
theorem response_gap_mask (cut : ShearCut) (D : RareGapCut) (L : ℝ) (I : Finset ℕ) :
    Measurable (responseGapMask cut D L I) ∧ ∀ z, ‖responseGapMask cut D L I z‖ ≤ 1 :=
  ⟨Scattering.fastTreeFilter_measurable cut D I L⁻¹,
    Scattering.fastTreeFilter_contract cut D I L⁻¹⟩

end QG.Scalar.Fields
