import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-! Uniform weighted amplitudes on a normalized finite opening plane. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Geometry
open QG.Scalar.Fields (isCompact_freeEnergyUnitPlane)
open private compact_weighted_bound from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- Weighted amplitudes on the unit-energy directions of a finite plane
are uniformly bounded after factoring out the opening strength. -/
theorem opening_unit_weights (c : Constants) {m : ℕ} (z : Fin m → Label) (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ u ∈ Submodule.span ℝ (Set.range z),
      freeEnergy u = 1 → ∀ b : ℝ, 0 < b →
        normAmp (weightAmp (labelWeight j) (amplitude c.hbar (b • u))) ≤ K * b := by
  obtain ⟨K, hK, hWeight⟩ := compact_weighted_bound c _ (isCompact_freeEnergyUnitPlane c z) j
  refine ⟨K, hK, fun u hu hUnit b hb => ?_⟩
  rw [amplitude_smul_label, weightAmp_real_smul,
    normAmp_real_smul _ (weighted_amplitude_valid j c.quantum u), abs_of_pos hb, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hWeight u ⟨hu, hUnit⟩) hb.le

end QG.Scalar.Dynamics.Einstein
