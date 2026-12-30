import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenChartProfiles
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices

/-! The ordinary second derivative reads the Fourier L¹ entrance and
the rescaled L² increment separately. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_norm_le_of_price from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenChartProfiles
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private weightedCut_memLp cutDensity_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxHeartbeats 3800000 in
theorem exists_configuration_ordinary_second_jet_le_of_frozen_split :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    {B H : ℝ}, 0 ≤ B → 0 ≤ H →
    modeSourceNorm 2 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal B →
    eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (u (.inl j)) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal H →
    ∀ (p : Space3 × ℝ) (i b : Axis),
      |realEnvelopeMode (phaseModeDerivative 0 i (phaseModeDerivative 0 b
        (sourceDensity s (configurationSources s n a u j)))) p| ≤
      ‖(auxFourierNormalization : ℂ)‖*B + K*(ε^10)⁻¹*H := by
  obtain ⟨K,hK,hJet⟩ := exists_realEnvelopeMode_ordinary_jets_le_of_orderTen
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ s n a u j B H hB hH hA hU p i b
  let f := sourceDensity s (a j)
  let w : ModeDensity := fun l ξ => cylinderCut n (u (.inl j)) (l,ξ)
  let z := sourceDensity s (configurationSources s n a u j)
  let D (F : ModeDensity) := phaseModeDerivative 0 i (phaseModeDerivative 0 b F)
  have hf := sourceDensity_measurable s (a j)
  have hw := cutDensity_measurable n (u (.inl j))
  have hD₀ (F : ModeDensity) (hF : ∀ l, Measurable (F l)) :
      modeSourceNorm 0 1 (D F) ≤ modeSourceNorm 2 1 F := by
    have h₁ := modeSourceNorm_phaseModeDerivative_le 0 i 0 (phaseModeDerivative_measurable 0 b hF)
    have h₂ := modeSourceNorm_phaseModeDerivative_le 0 b 1 hF
    norm_num at h₁ h₂
    exact h₁.trans h₂
  have hW₂ : modeSourceNorm 2 1 w < ∞ :=
    (developedSource_prices_finite_of_cylinderL2 2 hw (weightedCut_memLp 4 n (u (.inl j)))).1
  have hDmeas (F : ModeDensity) (hF : ∀ l, Measurable (F l)) :=
    phaseModeDerivative_measurable 0 i (phaseModeDerivative_measurable 0 b hF)
  have hSum (l : ℤ) : z l =ᵐ[volume] (f+w) l := by
    filter_upwards [sourceDensity_add s (a j) (cylinderCutToSource s n (Or.inl rfl) (u (.inl j))) l,
      cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)) l] with ξ ha hw
    change sourceDensity s (a j + cylinderCutToSource s n (Or.inl rfl) (u (.inl j))) l ξ = f l ξ + w l ξ
    rw [ha, Pi.add_apply, Pi.add_apply, hw]
  have hDsum (l : ℤ) : D z l =ᵐ[volume] (D f+D w) l := by
    filter_upwards [hSum l] with ξ hξ
    simp only [D, phaseModeDerivative, Pi.add_apply] at *
    rw [hξ, mul_add, mul_add]
  have hAf := (hD₀ f hf).trans hA
  have hAw := (hD₀ w hw).trans_lt hW₂
  have hEval := evalMode_add 0 p.2 p.1 (fun l => (hDmeas f hf l).aestronglyMeasurable)
    (fun l => (hDmeas w hw l).aestronglyMeasurable) (hAf.trans_lt ENNReal.ofReal_lt_top) hAw
  have hF := (Complex.abs_re_le_norm _).trans
    ((evalMode_norm_le_of_price (Q := 0) (t := p.2) (hDmeas f hf) ENNReal.ofReal_lt_top hAf p.1).trans_eq
      (by rw [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal hB]))
  have hW := (hJet hε hε₁ hw hH hU p).2.2 i b
  change |(evalMode 0 (D z) p.2 p.1).re| ≤ _
  rw [evalMode_congr_ae 0 p.2 p.1 hDsum, hEval, Complex.add_re]
  exact (abs_add_le _ _).trans (add_le_add hF hW)

end QG.Scalar.Geometry.AuxiliaryPrice
