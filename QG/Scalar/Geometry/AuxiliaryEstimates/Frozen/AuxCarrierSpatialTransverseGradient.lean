import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace

/-! The remaining gradient columns in the reached spatial rate supremum
are controlled directly by the compatible projected configuration. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
open private cylinderCutDerivative_density_section phaseModeDerivative_congr_section from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace

set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

theorem exists_reached_spatialTransverseGradient_le_of_orderTen :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (Q : ℝ) (s n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (z₀ : CylinderL2) (j : ReducedComponent) (b i : Axis), b ≠ 2 →
      (⇑z₀ =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s (a j) p.1 p.2) →
      u (.inr (b.succ,j)) = cylinderCutDerivative Q n b (cylinderCut n z₀ + u (.inl j)) →
      ∀ {B : ℝ}, 0 ≤ B →
      eLpNorm (cylinderRescaledMode ε 5 (sourceDensity s (configurationSources s n a u j)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal B →
      ∀ p : Space3 × ℝ,
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (u (.inr (b.succ,j))))).re| ≤
        K * (ε ^ (10 : ℕ))⁻¹ * B := by
  obtain ⟨K,hK,hJet⟩ := exists_realEnvelopeMode_ordinary_jets_le_of_orderTen
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ Q s n a u z₀ j b i hb hEntry hFlow B hB hCap p
  let v := z₀ + u (.inl j)
  have hCapCut := (cylinderCut_configuration_rescaled_le s n ε 5 a u z₀ j hEntry).trans hCap
  have hSlot : cylinderCutDerivative Q n b (cylinderCut n z₀ + u (.inl j)) =
      cylinderCutDerivative Q n b v := by
    rw [map_add, cylinderCutDerivative_cut_input, ← map_add]
  rw [hFlow, hSlot, cylinderCutDerivative_transverse_eq_ordinary Q n b hb,
    cylinderCutReadout_cutDerivative]
  rw [evalMode_congr_ae 0 p.2 p.1 (phaseModeDerivative_congr_section 0 i _ _
    (cylinderCutDerivative_density_section 0 n b v))]
  exact (hJet hε hε₁ (cutDensity_measurable n v) hB hCapCut p).2.2 i b

end QG.Scalar.Geometry.AuxiliaryPrice
