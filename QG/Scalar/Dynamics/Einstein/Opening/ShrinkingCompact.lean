import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-! Compactness of shrinking normalized opening labels. -/

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open QG.Geometry (freeEnergy)
open QG.Scalar.Fields (isCompact_freeEnergyUnitPlane)

set_option autoImplicit false

/-- Normalized directions in one finite plane remain bounded in the label
topology, so rescaling them by strengths tending to zero gives a compact sequence with its limit. -/
theorem opening_shrinking_compact {n : ℕ} (z : Fin n → Label)
    (b : ℕ → ℝ) (u : ℕ → Label) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (Set.range z) ∧ freeEnergy (u k) = 1) :
    IsCompact (insert (0 : Label) (Set.range fun k => b k • u k)) := by
  have hK := isCompact_freeEnergyUnitPlane ⟨1, 1, zero_lt_one, zero_lt_one⟩ z
  have hZero : Tendsto (fun k => b k • u k) atTop (𝓝 (0 : Label)) :=
    (hK.isVonNBounded ℝ).smul_tendsto_zero (Eventually.of_forall hu) hb
  exact hZero.isCompact_insert_range

end QG.Scalar.Dynamics.Einstein
