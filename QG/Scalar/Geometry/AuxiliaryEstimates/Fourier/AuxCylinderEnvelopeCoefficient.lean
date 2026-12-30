import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeBounds
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeDerivative

/-! The ordinary commutator price on the original harmonic coefficient
and a physical derivative of the rate. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem eLpNorm_cylinderEnvelopeJet_normalizedCoefficient_le {m : ℕ}
    (s : ℕ) (I : Fin m → Index) (S : Finset (Fin m)) (hS : S.card ≤ s) (a : HarmonicLp 1) :
    eLpNorm (cylinderEnvelopeJet I S (normalizedCylinderCoefficient s a)) 1 phaseFrequencyMeasure ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ * ‖a‖ₑ := by
  let F (p : PhaseFrequency) := sourceDensity s a p.1 p.2
  have h : cylinderEnvelopeJet I S (normalizedCylinderCoefficient s a) =ᵐ[phaseFrequencyMeasure]
      (auxFourierNormalization : ℂ) • cylinderEnvelopeJet I S F := by
    filter_upwards [normalizedCylinderCoefficient_ae s a] with p hp
    simp only [cylinderEnvelopeJet, Pi.smul_apply, smul_eq_mul, hp, F]
    ring
  rw [eLpNorm_congr_ae h, eLpNorm_const_smul]
  exact mul_le_mul' le_rfl (eLpNorm_cylinderEnvelopeJet_sourceDensity_le s I S hS a)

/-- The commuted normalized coefficient acting on a modulated spatial
rate is priced by the ordinary (2r)-order rate and weighted L¹ of the
coefficient. The leading term requires integrability and its norm
does not enter the bound. -/
theorem eLpNorm_cylinderEnvelopeJet_coefficient_commutator_le {m s r : ℕ}
    (I : Fin m → Index) (hs : m ≤ s) (hr : m ≤ 2 * r) (Q : ℝ) (i : Axis)
    (a : HarmonicLp 1) {v : PhaseFrequency → ℂ} (hv : Measurable v)
    (hW : MemLp (cylinderWeightedMode r (fun l k => v (l, k))) 2 phaseFrequencyMeasure)
    (hTop : MemLp (cylinderEnvelopeJet I Finset.univ (cylinderDerivativeDensity Q i v))
      2 phaseFrequencyMeasure) :
    let f := ⇑(normalizedCylinderCoefficient s a)
    let g := cylinderDerivativeDensity Q i v
    eLpNorm (cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) -
      cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g)) 2 phaseFrequencyMeasure ≤
      (↑(2 ^ m - 1 : ℕ) : ℝ≥0∞) *
        ((‖(auxFourierNormalization : ℂ)‖ₑ * ‖a‖ₑ) *
          (ENNReal.ofReal (1 + |Q| * kr i 2) *
            eLpNorm (cylinderWeightedMode r (fun l k => v (l, k))) 2 phaseFrequencyMeasure)) := by
  apply eLpNorm_cylinderEnvelopeJet_commutator_le_of_left_L1 I
    (Lp.stronglyMeasurable (normalizedCylinderCoefficient s a)).measurable
    (cylinderDerivativeDensity_measurable Q i hv)
  · exact ENNReal.mul_lt_top enorm_lt_top enorm_lt_top
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW.eLpNorm_lt_top
  · intro S
    have hS : S.card ≤ m := by simpa using Finset.card_le_card (Finset.subset_univ S)
    exact eLpNorm_cylinderEnvelopeJet_normalizedCoefficient_le s I S (hS.trans hs) a
  · intro S hS
    exact eLpNorm_cylinderEnvelopeJet_derivative_le I S ((Nat.succ_le_of_lt hS).trans hr) Q i hv 2
  · exact hTop

end QG.Scalar.Geometry.AuxiliaryPrice
