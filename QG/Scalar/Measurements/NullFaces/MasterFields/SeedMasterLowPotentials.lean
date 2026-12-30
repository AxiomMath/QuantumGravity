import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePotential
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipoleRemainder
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopolePotential

/-! The low centrifugal coefficients on a common rank neighborhood. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- `sp:III:char-lowpot` for the potentials occurring in the two physical wave equations.
The subtracted coefficients are 1·2 and 3·4. -/
theorem SeedMasterLowChart.seedMaster_lowPotentials
    {P : SeedDiamondRawInputs e z τ b} (L : SeedMasterLowChart P)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ R₀ R₁ : QuotientPoint → ℝ,
      ContDiffOn ℝ ∞ R₀ (L.U ×ˢ L.I) ∧ ContDiffOn ℝ ∞ R₁ (L.U ×ˢ L.I) ∧
      ∀ p ∈ L.positive, seedMonopolePotential P p + 2 * P.fields.k p / p.2^2 = R₀ p ∧
        seedMasterPolarPotential P 2 p 1 1 + 12 * P.fields.k p / p.2^2 = R₁ p := by
  obtain ⟨R₀,h₀,hR₀⟩ := L.seedMaster_monopolePotentialRemainder hχ hz
  obtain ⟨R₁,h₁,hR₁⟩ := L.seedMaster_dipolePotentialRemainder hχ hz
  refine ⟨R₀,R₁,h₀,h₁,fun p hp => ⟨hR₀ p hp,?_⟩⟩
  have h := P.seedMaster_dipolePotential hχ hz (L.sub ⟨hp.1,hp.2.1⟩) hp.2.2 (L.det_unit hp)
  exact (congrArg (· + 12 * P.fields.k p / p.2^2) h).trans (hR₁ p hp)

end QG.Scalar.Laboratory
