import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCauchy
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxMetricCauchyBudget

/-! The canonical initial Fourier graph and its full priced harmonic jet. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

/-- The graph and action witnesses carry a phase-independent Fourier density
for each first metric derivative and the scalar velocity. The same harmonic
Cauchy extension at each physical phase realizes those readouts. -/
theorem exists_initialCarrierFourierADM_harmonicCauchyBudget (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        ∃ G : Index → Index → Index → ModeDensity, ∃ Φ : ModeDensity,
          (∀ k i j, (∀ l, Measurable (G k i j l)) ∧
            (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 → modeSourceNorm 45 p (G k i j) ≤ C *
              (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
                affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
            MemLp (cylinderWeightedMode 22 (G k i j)) 2 phaseFrequencyMeasure) ∧
          (∀ l, Measurable (Φ l)) ∧ modeSourceNorm 45 1 Φ < (∞ : ℝ≥0∞) ∧
          MemLp (cylinderWeightedMode 22 Φ) 2 phaseFrequencyMeasure ∧
          ∀ t, ∃ y : Amp, SmoothEnergy y ∧
            (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
            (∀ f ∈ auxFields (a t), ContDiff ℝ 45 f ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
              (∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume) ∧
            (∀ x, 1 / 2 < (baseDensityValues c y (a t) x).metric.det ∧
              (spatialMetric c y (a t) x).PosDef ∧ 0 < 1 + (a t).2.1 x ∧
              (spatialBlock (liftMetric c y (a t) x + (0 : Space3 → Tensor) x)).PosDef ∧
              (liftMetric c y (a t) x + (0 : Space3 → Tensor) x).det < 0) ∧
            Energy.finite c y 0 (a t) ∧
            (∀ v : Aux, QG.ScalarModel.variation v →
              HasDerivAt (fun p : ℝ => Energy.action c y 0 (a t + p • v)) 0 0) ∧
            (∀ v w : Aux, QG.ScalarModel.variation v → QG.ScalarModel.variation w →
              let plane := fun p : ℝ × ℝ => a t + p.1 • v + p.2 • w
              (∀ᶠ p in 𝓝 0, Energy.finite c y 0 (plane p)) ∧
                ContDiffAt ℝ 2 (Energy.action c y 0 ∘ plane) 0) ∧
            ∃ Z : Development, developsFrom Z (-1) c y (a t) ∧
              (∀ r, waveGauge Z.1 (-1, r)) ∧
              (∀ p, (Z.1 p).IsSymm) ∧
              (∀ i j, ContDiff ℝ 44 (fun p => Z.1 p i j)) ∧ ContDiff ℝ 44 Z.2 ∧
              (∀ i j, ContDiff ℝ 44 (fun r => d4 (fun p => Z.1 p i j) 0 (-1, r))) ∧
              ContDiff ℝ 44 (fun r => d4 Z.2 0 (-1, r)) ∧
              (∀ k i j x, evalMode Q (G k i j) t x =
                (d4 (fun p => Z.1 p i j) k (-1, x) : ℂ)) ∧
              (∀ x, evalMode Q Φ t x = (d4 Z.2 0 (-1, x) : ℂ)) := by
  obtain ⟨L, hL, h⟩ := exists_initialCarrierFourierADM_action
    (s := 45) (by decide) (by decide) c B hB
  obtain ⟨C, hC, hG⟩ := eventually_metricCauchyJet_cylinderL2 c B L
  refine ⟨L, hL, C, hC, ?_⟩
  filter_upwards [h, hG, eventually_scalarCauchyVelocity_cylinderL2 c B L] with S hS hGS hΦS
  intro Q u hu
  obtain ⟨z, hReal, hnorm, hprice, ht⟩ := hS Q u hu
  choose G hGMeas hGNorm hGSob hGRead using hGS Q u hu z hReal hnorm
  obtain ⟨Φ, hΦMeas, hΦNorm, hΦSob, hΦRead⟩ := hΦS Q u hu z hReal hnorm
  refine ⟨z, hReal, hnorm, hprice, G, Φ, fun k i j => ⟨hGMeas k i j, hGNorm k i j, hGSob k i j⟩,
    hΦMeas, hΦNorm, hΦSob, fun t => ?_⟩
  obtain ⟨y, hy, hread, hreg, hm, hf, hAction, hPlane⟩ := ht t
  refine ⟨y, hy, hread, hreg, hm, hf, hAction, hPlane, ?_⟩
  obtain ⟨Z, hz, hg, hs, hsmooth, hφ, hdg, hdφ, hGJet, hΦJet⟩ :=
    exists_harmonicCauchyExtension_with_metricJet (n := 44) (by decide) c y _ (-1) hy
      (fun f hf => (hreg f hf).1) (fun r => ⟨(hm r).2.1, (hm r).2.2.1⟩)
  refine ⟨Z, hz, hg, hs, hsmooth, hφ, hdg, hdφ, fun k i j x => ?_, fun x => ?_⟩
  · rw [hGJet x k i j]
    exact hGRead k i j t y hy hread x
  · rw [hΦJet x]
    exact hΦRead t y hy hread x

end QG.Scalar.Geometry.AuxiliaryPrice
