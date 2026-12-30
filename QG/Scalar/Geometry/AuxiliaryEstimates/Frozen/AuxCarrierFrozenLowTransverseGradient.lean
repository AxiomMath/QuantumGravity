import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenTransverseRows

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeSourceNorm_frozenTransverse_le from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenTransverseRows
open private cutDensity_measurable cylinder_ae_of_sections from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private cylinderCutDerivative_density_section from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTransverseTrace
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix
open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

theorem exists_reached_spatialTransverseGradient_le_of_frozen_split :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ) (n : ℕ) (b i : Axis), b ≠ 2 →
    ∀ (f : ModeDensity) (g w v : CylinderL2) {B H : ℝ}, 0 ≤ B → 0 ≤ H →
    (∀ l, Measurable (f l)) →
    (∀ l, (fun ξ => g (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b f l) →
    v = cylinderCut n g + cylinderCutDerivative Q n b w →
    modeSourceNorm 2 1 f ≤ ENNReal.ofReal B →
    eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n w (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal H →
    ∀ p : Space3 × ℝ,
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i v)).re| ≤
        K*(B+(ε^10)⁻¹*H) := by
  obtain ⟨A,hA,hEntry⟩ := exists_cylinderCutReadout_lowSpatialRatePrices_of_entrance
  obtain ⟨J,hJ,hJet⟩ := exists_cylinderCutReadout_liftedMixedJets_le_of_orderTen
  let K := max A J
  refine ⟨K,hA.trans (le_max_left _ _),?_⟩
  intro ε hε hε₁ Q n b i hb f g w v B H hB hH hf hg hv hBf hHw p
  obtain ⟨hg',hgB⟩ := modeSourceNorm_frozenTransverse_le Q b hb g f hf hg 1
  have hG := hEntry 1 le_rfl n g (phaseModeDerivative 0 b f) hB hg' (hgB.trans hBf) p
  have hW := ((hJet hε hε₁ 1 le_rfl n w hH hHw p).2.2 i b).1
  rw [hv,cylinderCutDerivative_transverse_eq_ordinary Q n b hb]
  simp only [map_add,cylinderCutDerivative_cut_input,Complex.add_re]
  refine ((abs_add_le _ _).trans (add_le_add (hG.2.1 i) hW)).trans ?_
  rw [mul_add K,mul_assoc J]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end QG.Scalar.Geometry.AuxiliaryPrice
