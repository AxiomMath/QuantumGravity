import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyRateFamily
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxMetricCauchyRates

/-! Cylindrical Fourier rates for the complete harmonic first metric jet. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

/-- The completed harmonic derivative in every spacetime component has the
original affine rate price up to a carrier-independent constant. This
includes the four time derivatives fixed by harmonic gauge. -/
theorem eventually_metricCauchyJet_cylinderL2 (c : Constants) (B L : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ k i j : Index, ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧
        (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 → modeSourceNorm 45 p v ≤ C *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
            affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
        MemLp (cylinderWeightedMode 22 v) 2 phaseFrequencyMeasure ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun l => graphDensity 45 (z l)) t
            let H := baseDensityValues c y a x
            let D := baseDensityRates c y a x
            evalMode Q v t x = ((harmonicCauchyJet (liftMetric c y a x)⁻¹
              (rawMetricCauchyJet c H D) k i j : ℝ) : ℂ) := by
  obtain ⟨C, hC, h⟩ := eventually_initialCarrier_cauchyRateFamily (metricCauchyCoefficient c)
    (analyticAt_metricCauchyCoefficient c) c B L
  refine ⟨C, hC, h.mono fun S hS Q u hu z hz hPrice k i j => ?_⟩
  obtain ⟨v, hMeas, hv, hSobolev, hRead⟩ := hS Q u hu z hz hPrice (k, i, j)
  refine ⟨v, hMeas, hv, hSobolev, fun t y hy ht x => ?_⟩
  rw [hRead t y hy ht x, metricCauchyCoefficient_sum]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
