import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSlice
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenHamiltonian
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenGaugeRates

/-! Gauge rates of the actual old and changed canonical offer slices. -/

noncomputable section
open Filter Set MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
  QG.Scalar.Geometry
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private potentialVariation_valid from QG.Scalar.Geometry.Dirichlet.CompactHamiltonian

set_option maxRecDepth 4500
set_option maxHeartbeats 2500000

/-- Hamiltonian generator of the spatial coefficients and rates in the
canonical zero-potential coordinates. -/
def offerGenerator (c : Constants) (H : Space3 → DensityValues)
    (D : Space3 → DensityRates) (φ : Function3) : Space3 → Direction :=
  let m := multipliersOfOfferDensity H
  generator c (fieldsOfOfferDensity c H D φ) ⟨0,0⟩ (1 + m.u) m.Y

private theorem RegularOfferDensity.generatorMetric_smooth {c : Constants}
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (h : RegularOfferDensity c H D φ) :
    MatSmooth 1 (fun x => (offerGenerator c H D φ x).metric) := by
  let z := fieldsOfOfferDensity c H D φ
  let m := multipliersOfOfferDensity H
  have hr := h.regularState
  have he := metricRate_smooth c z ⟨0,0⟩ (1 + m.u) m.Y hr.metric.smooth hr.metric.pos
    hr.momentum (contDiff_const.add (h.lapse.of_le (by decide))) (fun i => (h.shift i).of_le (by decide))
  intro i j
  simpa only [offerGenerator, z, m, metric_component, Matrix.of_apply] using he i j

private theorem RegularOfferDensity.generatorMetric_symmetric {c : Constants}
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (h : RegularOfferDensity c H D φ) (x : Space3) : (offerGenerator c H D φ x).metric.IsSymm := by
  let z := fieldsOfOfferDensity c H D φ
  let m := multipliersOfOfferDensity H
  let A := z.metric c ⟨0,0⟩ x
  let P := z.momentum c ⟨0,0⟩ x
  have hs : A.IsSymm := h.regularState.metric.symm x
  have hp : P.IsSymm := h.regularState.symmetric x
  have ht : (A * P * A).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hs, hp, Matrix.mul_assoc]
  have hSpeed : (speed c.gamma A P).IsSymm := by
    exact (ht.sub (hs.smul _)).smul _
  have hLie : (metricLie (z.metric c ⟨0,0⟩) m.Y x).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, metricLie, Matrix.of_apply, lieMetric]
    have hd (k : Axis) : entryD (z.metric c ⟨0,0⟩) k j i = entryD (z.metric c ⟨0,0⟩) k i j :=
      congrArg (fun f => partialD f k) (funext fun y => (h.regularState.metric.symm y).apply i j)
    exact Finset.sum_congr rfl fun k _ => by
      rw [hd k, (h.regularState.metric.symm x).apply i k, (h.regularState.metric.symm x).apply k j]
      ring
  exact (hSpeed.smul _).add hLie

private theorem RegularOfferDensity.generatorMomentumTrace_continuous {c : Constants}
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (h : RegularOfferDensity c H D φ) :
    Continuous (fun x => (offerGenerator c H D φ x).momentum.trace) :=
  offerGenerator_momentumTrace_continuous h.regularState
    (by rw [fieldsOfOfferDensity_metric]; exact h.metric)
    (by rw [fieldsOfOfferDensity_momentum]; exact h.momentum)
    h.lapse (fun i => (h.shift i).of_le (by decide))

/-- Keeping the flat trace and divergence of the Hamiltonian rates means
keeping the old rates at the developed offer, which can be nonzero. -/
def OfferGeneratorGaugeRatesEqual (X₀ X₁ : Space3 → Direction) : Prop :=
  (∀ x, (X₁ x).momentum.trace = (X₀ x).momentum.trace) ∧
    ∀ i x, ∑ j, partialD (fun r => traceFree (X₁ r).metric i j) j x =
      ∑ j, partialD (fun r => traceFree (X₀ r).metric i j) j x

theorem offerGenerator_gaugeRatesEqual_of_weakResidual {c : Constants} {v : CarrierData}
    {Z : ℝ → Development} {t : ℝ} {A : ℝ → Aux} (hWeak : CarrierOfferWeakResidual c v Z t A)
    (θ : ℝ)
    (h₀ : RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)))
    (h₁ : RegularOfferDensity c (reopenedOfferValues c v (Z θ) t (A θ))
      (reopenedOfferRates c v (Z θ) t (A θ)) (fun x => (Z θ).2 (t,x) + v.q sc 0 x)) :
    OfferGeneratorGaugeRatesEqual
      (offerGenerator c (fun x => offerDensityValues (Z θ) (t,x))
        (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)))
      (offerGenerator c (reopenedOfferValues c v (Z θ) t (A θ))
        (reopenedOfferRates c v (Z θ) t (A θ)) (fun x => (Z θ).2 (t,x) + v.q sc 0 x)) := by
  let X₀ := offerGenerator c (fun x => offerDensityValues (Z θ) (t,x))
    (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x))
  let X₁ := offerGenerator c (reopenedOfferValues c v (Z θ) t (A θ))
    (reopenedOfferRates c v (Z θ) t (A θ)) (fun x => (Z θ).2 (t,x) + v.q sc 0 x)
  change OfferGeneratorGaugeRatesEqual X₀ X₁
  apply reopenedGaugeRates_of_compactDifference (fun x => (X₁ x).metric) (fun x => (X₀ x).metric)
    (fun x => (X₁ x).momentum) (fun x => (X₀ x).momentum)
    h₁.generatorMetric_smooth h₀.generatorMetric_smooth
    (fun x => (h₁.generatorMetric_symmetric x).sub (h₀.generatorMetric_symmetric x))
  · simp only [Matrix.trace_sub]
    exact h₁.generatorMomentumTrace_continuous.sub h₀.generatorMomentumTrace_continuous
  · intro w hw
    let H₀ := fun x => offerDensityValues (Z θ) (t,x)
    let D₀ := fun x => offerDensityRates c (Z θ) (t,x)
    let H₁ := reopenedOfferValues c v (Z θ) t (A θ)
    let D₁ := reopenedOfferRates c v (Z θ) t (A θ)
    let z₀ := fieldsOfOfferDensity c H₀ D₀ (fun x => (Z θ).2 (t,x))
    let z₁ := fieldsOfOfferDensity c H₁ D₁ (fun x => (Z θ).2 (t,x) + v.q sc 0 x)
    let m₀ := multipliersOfOfferDensity H₀
    let m₁ := multipliersOfOfferDensity H₁
    have he := compactDensityDifference_eq_generatorDifference
      (z₀ := z₀) (z₁ := z₁) (m₀ := m₀) (m₁ := m₁) hw
      h₀.lapse h₁.lapse (fun i => (h₀.shift i).of_le (by decide)) (fun i => (h₁.shift i).of_le (by decide))
      (by dsimp only [z₀]; rw [fieldsOfOfferDensity_metric]; exact h₀.metric)
      (by dsimp only [z₁]; rw [fieldsOfOfferDensity_metric]; exact h₁.metric)
      (by dsimp only [z₀]; rw [fieldsOfOfferDensity_momentum]; exact h₀.momentum)
      (by dsimp only [z₁]; rw [fieldsOfOfferDensity_momentum]; exact h₁.momentum)
      h₀.regularState h₁.regularState
    change (∫ x, dot3 ((X₁ x).metric - (X₀ x).metric) (longitudinalAt w.Y x) -
      w.u x * ((X₁ x).momentum - (X₀ x).momentum).trace) = 0
    have hW := ((hWeak θ).2 (potentialVariation w) (potentialVariation_valid hw)).2
    have hLeft : (∫ x,
        fderiv ℝ (densityAtJet c (densityValues c z₁ ⟨0,0⟩ m₁ x) (densityRates c z₁ ⟨0,0⟩ m₁ x))
          0 (auxiliaryJetAt (potentialVariation w) x) -
        fderiv ℝ (densityAtJet c (densityValues c z₀ ⟨0,0⟩ m₀ x) (densityRates c z₀ ⟨0,0⟩ m₀ x))
          0 (auxiliaryJetAt (potentialVariation w) x)) = 0 := by
      simpa only [z₀,z₁,m₀,m₁,H₀,H₁,D₀,D₁,fieldsOfOfferDensity_values,h₀.jets.rates,h₁.jets.rates] using hW
    exact he.symm.trans hLeft

/-- At each admissible phase and date, the same weak reopening witness
carries equality of the actual slice Hamiltonian gauge rates. -/
theorem CarrierOfferRegularWeakReopened.actualGaugeRates {c : Constants} {S Q κ ξ ρ t : ℝ}
    {v : CarrierData} {E G : ℝ → Development}
    (hG : CarrierWholeSpaceSlab c ρ E G) (ht : t+1 ∈ Ioo (-ρ) ρ) (hv : RestartInput S ξ v)
    (h : CarrierOfferRegularWeakReopened c S Q κ v (fun θ => carrierCanonicalDevelopment (G θ)) t) :
    ∃ A : ℝ → Aux, auxPrice Q 20 A (weakScale S^3 * S^κ) ∧
      (∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j)) ∧
      CarrierOfferWeakResidual c v (fun θ => carrierCanonicalDevelopment (G θ)) t A ∧
      ∀ θ, let Z := carrierCanonicalDevelopment (G θ)
        OfferGeneratorGaugeRatesEqual
          (offerGenerator c (fun x => offerDensityValues Z (t,x))
            (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
          (offerGenerator c (reopenedOfferValues c v Z t (A θ))
            (reopenedOfferRates c v Z t (A θ)) (fun x => Z.2 (t,x) + v.q sc 0 x)) := by
  obtain ⟨A,hPrice,hAux,hWeak⟩ := h
  refine ⟨A,hPrice,hAux,hWeak,fun θ => ?_⟩
  have h₀ := carrierWholeSpace_oldOfferDensity_regular hG ht θ
  have h₁ := reopenedOfferDensity_regular h₀ hv (hAux θ) (hWeak θ).1
  exact offerGenerator_gaugeRatesEqual_of_weakResidual hWeak θ h₀ h₁

end QG.Scalar.Geometry.AuxiliaryPrice
