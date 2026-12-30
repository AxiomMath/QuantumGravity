import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenComparison
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedStationaryEntranceRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedStationaryEntranceWeights
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedStationaryFirstFlightWeights

/-! All ordinary weighted rate orders of the exact global affine first
flight, with the same stationary readout as the charged reopening. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The scale threshold is fixed before the data, the affine comparison
and the order. The resulting price is uniform on the closed signed wait
and over every reduced rate component on the original cylinder. -/
theorem eventually_carrierAffineUncutComparison_allOrder_rates_of_selected {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B B₀ : ℝ} (hB : 0 ≤ B)
    (W : CarrierStationaryWindow c B₀) :
    ∀ᶠ S : ℝ in atTop, ∀ {Q ρ : ℝ} {d : CarrierData}, S ≤ Q → 0 < ρ →
      CarrierInput S Q B₀ d →
      ∀ {a₀ : ℝ → Aux} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
        {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
        {V : ReducedComponent → ModeDensity} {G : ReducedRate → ModeDensity}
        (E : CarrierEntranceSlice c Q d a₀),
      selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development) →
      E.AgreesOn V G univ →
      CarrierAffineEntrancePrices P M Q (weakScale S) B a v₀ V G →
      CarrierUncutComparison S B U u →
      ∀ m : ℕ, ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
        eLpNorm (cylinderWeightedMode m (fun l ξ => U.state t (.inr k) (l,ξ))) 2
          phaseFrequencyMeasure ≤ H := by
  filter_upwards [eventually_carrierAffineUncutComparison_allOrder_rates P M hB,
    eventually_carrierAffineEntrance_rate_weights_of_selected P M W] with S hCompare hEntrance
  intro Q ρ d hSQ hρ hd a₀ a v₀ U u V G E hKey hTrace hPrice hComp
  exact hCompare hSQ hρ hComp hPrice.valueNorm hPrice.valueReality hPrice.valueSymm
    hPrice.gradient (hPrice.value_weights_of_selected W E hKey hTrace)
    (hEntrance Q d hd E hKey hTrace hPrice)

/-- The actual reopening retains every ordinary source order from the
stationary-selected global affine first flight. -/
theorem eventually_carrierReopening_source_weights_of_selected_affine
    (c : Constants) (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {B B₀ η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hη₁ : η < 1)
    (W : CarrierStationaryWindow c B₀) :
    ∀ᶠ S : ℝ in atTop,
    ∀ {Q ρ : ℝ}
      {d : CarrierData} {a₀ : ℝ → Aux} {a : ReducedComponent → HarmonicLp 1}
      {v₀ : ReducedRate → CylinderL2} {U : CarrierUncutEvolution c P M Q ρ a v₀}
      {u : ℕ → ℝ → CylinderReducedState} {V : ReducedComponent → ModeDensity}
      {G : ReducedRate → ModeDensity},
      S ≤ Q → 0 < ρ → CarrierInput S Q B₀ d → CarrierUncutComparison S B U u →
      ∀ (E : CarrierEntranceSlice c Q d a₀),
      selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development) →
      E.AgreesOn V G univ →
      CarrierAffineEntrancePrices P M Q (weakScale S) B a v₀ V G →
      CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state →
      (∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p)) →
      CarrierWholeSpaceSlab c ρ E.development U.development →
      ∀ {F : ℝ → Development}, CarrierWholeSpaceSlab c ρ E.development F →
      ∀ {t : ℝ}, t+1 ∈ Ioo (-ρ) ρ →
      ∀ {α κ : ℝ} {J : ℝ≥0∞} {v : CarrierData},
      ∀ (A : CarrierOfferFourierReopening c S Q α κ J v
        (fun θ => carrierCanonicalDevelopment (F θ)) t), J < ∞ →
      (∀ m j, modeSourceNorm m 1 (A.values j) < ∞) ∧
      (∀ m j, modeSourceNorm m 1 (A.rates j) < ∞) ∧
      (∀ m j, modeSourceNorm m 2 (A.rates j) < ∞) := by
  filter_upwards [eventually_carrierReopening_source_weights_of_selected_affine_rates c hB hη hη₁,
    eventually_carrierAffineUncutComparison_allOrder_rates_of_selected P M hB W]
    with S hWeights hRates
  intro Q ρ d a₀ a v₀ U u V G hSQ hρ hd C E hKey hTrace hPrice hOrd hADM hU F hF
    t ht α κ J v A hJ
  exact hWeights hρ C W E hKey hTrace hPrice hOrd (hRates hSQ hρ hd E hKey hTrace hPrice C)
    hADM hU hF ht A hJ

end QG.Scalar.Geometry.AuxiliaryPrice
