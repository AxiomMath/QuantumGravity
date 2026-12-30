import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedEnvelopeOrbit
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOfferReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenPhysicalSmooth

/-! Smooth physical translation of the selected order-20 correction. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private withinCoefficientBall from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenUpdateSmooth
open private smoothEnvelopeSources from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeStationaryGraph
open private strict_of_double_bound
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenPhysicalSmooth

set_option maxHeartbeats 5000000
set_option maxRecDepth 4500

/-- Higher moments of the original developed sources and the same small
analytic chart make the chosen reopened auxiliary graph spatially smooth. -/
theorem CarrierOfferFourierReopening.envelopeOrbit_of_old_source_weights {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (A : CarrierOfferFourierReopening c S Q η κ J v Z t)
    (hJ : J < (∞ : ℝ≥0∞)) (hv : RestartInput S ξ v)
    (P : CoefficientSeries)
    (hCoefficient : A.coefficients = fun j => coordinateTaylorCoefficient (P j))
    {r q : ℝ≥0} {K' : ℝ≥0∞} {ρ : ℝ}
    (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    (hK : K' < (∞ : ℝ≥0∞))
    (ha : ∀ j, ModeSubstitutionAt 20 (rateCoefficient c j) r K' (coordinateTaylorCoefficient (P j)))
    (hq : q < 1) (hz : ‖A.graph‖ < ρ)
    (hOldV : ∀ s i, modeSourceNorm s 1 (A.values i) < (∞ : ℝ≥0∞))
    (hOldW₁ : ∀ s i, modeSourceNorm s 1 (A.rates i) < (∞ : ℝ≥0∞))
    (hOldW₂ : ∀ s i, modeSourceNorm s 2 (A.rates i) < (∞ : ℝ≥0∞))
    (hSmall :
      let h := carrierOfferValueBudget J S η + carrierRestartBudget c S ξ
      let w := carrierOfferRateBudget J S η + carrierRestartBudget c S ξ
      ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h ρ ≤ (r : ℝ≥0∞) ∧
      2 * normalizedProductConstant 20 * ((Fintype.card ValueIndex : ℝ≥0∞) *
        periodicValueBall h ρ) ≤ (r : ℝ≥0∞) ∧
      periodicResidualSlope c 20 K' (periodicValueBall h ρ) (periodicRateBall w ρ) ≤ (q : ℝ≥0∞)) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph 20 x (A.graph j)) := by
  obtain ⟨hEval,hTaylor,hSlope⟩ := hSmall
  let H := changedCarrierValues c v A.values
  let W := changedCarrierRates c v A.rates
  let b := carrierRestartBudget c S ξ
  let h := carrierOfferValueBudget J S η + b
  let w := carrierOfferRateBudget J S η + b
  have hb : b < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  have hh : h < (∞ : ℝ≥0∞) :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top,hb⟩
  have hw : w < (∞ : ℝ≥0∞) :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top,hb⟩
  have hH (i l) : Measurable (H i l) := (A.values_measurable i l).add (carrierFreeValues_measurable c v i l)
  have hW (i l) : Measurable (W i l) := (A.rates_measurable i l).add (carrierFreeRates_measurable c 0 v i l)
  obtain ⟨hQ,hP₁,hP₂⟩ := RestartInput_freeBudgets (s := 20) (by decide) c hv
  have hV (i : ValueIndex) : modeSourceNorm 20 1 (H i) ≤ h :=
    (modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add (A.values_bound i) (hQ i))
  have hW₁ (i : RateIndex) : modeSourceNorm 20 1 (W i) ≤ w :=
    (modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add (A.rates_one_bound i) (hP₁ i))
  have hW₂ (i : RateIndex) : modeSourceNorm 20 2 (W i) ≤ w :=
    (modeSourceNorm_add_le 20 (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _).trans
      (add_le_add (A.rates_two_bound i) (hP₂ i))
  have hV₀ (i : ValueIndex) : modeSourceNorm 20 1 (A.values i) ≤ h :=
    (A.values_bound i).trans (le_add_of_nonneg_right bot_le)
  have hW₀₁ (i : RateIndex) : modeSourceNorm 20 1 (A.rates i) ≤ w :=
    (A.rates_one_bound i).trans (le_add_of_nonneg_right bot_le)
  have hW₀₂ (i : RateIndex) : modeSourceNorm 20 2 (A.rates i) ≤ w :=
    (A.rates_two_bound i).trans (le_add_of_nonneg_right bot_le)
  obtain ⟨hNewV,hNewW₁,hNewW₂⟩ := changedCarrier_allWeights c hv A.values A.rates hOldV hOldW₁ hOldW₂
  have hMoment {f : ModeDensity} {p : ℝ≥0∞} (hm : ∀ l, Measurable (f l))
      (hf : ∀ s, modeSourceNorm s p f < (∞ : ℝ≥0∞)) (n : ℕ) :
      sourceMoment 20 p envelopeFrequency f n < (∞ : ℝ≥0∞) :=
    sourceMoment_envelope_lt_top_of_all_weights 20 p hm (fun n => hf (20 + n)) n
  have hmV₀ (i : ValueIndex) := hMoment (A.values_measurable i) (fun s => hOldV s i)
  have hmW₀₁ (i : RateIndex) := hMoment (A.rates_measurable i) (fun s => hOldW₁ s i)
  have hmW₀₂ (i : RateIndex) := hMoment (A.rates_measurable i) (fun s => hOldW₂ s i)
  obtain ⟨f,g,_,_,hf,hg⟩ := smoothEnvelopeSources A.values_measurable A.rates_measurable
    (fun i => (hV₀ i).trans_lt hh) (fun i => (hW₀₁ i).trans_lt hw) (fun i => (hW₀₂ i).trans_lt hw)
    hmV₀ hmW₀₁ hmW₀₂
  have hTranslateZero (b : ModeDensity) : envelopeTranslateModes 0 b = b := by
    funext l x
    simp [envelopeTranslateModes, cis]
  have hf₀ (i l) : sourceDensity 20 (f 0 i) l =ᵐ[volume] A.values i l := by
    simpa only [hTranslateZero] using hf 0 i l
  have hg₀ (i l) : intersectionDensity 20 (g 0 i) l =ᵐ[volume] A.rates i l := by
    simpa only [hTranslateZero] using hg 0 i l
  have hStrictBall : normalizedProductConstant 20 * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall h ρ) < (r : ℝ≥0∞) := by
    apply strict_of_double_bound hr
    rw [← mul_assoc]
    exact hTaylor
  have hStrict : normalizedProductConstant 20 * ((Fintype.card ValueIndex : ℝ≥0∞) * h) < (r : ℝ≥0∞) :=
    (mul_le_mul_right (mul_le_mul_right (le_add_of_nonneg_right bot_le : h ≤ periodicValueBall h ρ) _) _).trans_lt
      hStrictBall
  let old : AuxiliaryModeGraph Q := sourceUpdate 20 c P (f 0) (g 0)
  have hOld (j l) := sourceUpdate_density (Q := Q) 20 c P hr hR (f 0) (g 0)
      (withinCoefficientBall (f 0) A.values hf₀ hV₀ hh hStrict) hf₀ hg₀ j l
  have hGraph : let a := fun j => coordinateTaylorCoefficient (P j)
      ∀ j l, graphDensity 20 (A.graph j) l =ᵐ[volume] residualInverseModes c Q
        (periodicResidualValue c 20 a H W A.graph - rateValueModes c a A.values A.rates)
        (periodicResidualFlux 20 a H W A.graph - fun i j => rateFluxModes a A.values A.rates (j,i)) j l := by
    simpa only [hCoefficient, H, W] using A.graph_equation
  exact reopenedAux_envelopeOrbit_smooth_of_sourceMoments c P hr hR hK ha
    hH A.values_measurable hW A.rates_measurable hh hw hV hV₀ hW₁ hW₂ hW₀₁ hW₀₂
    (fun i => hMoment (hH i) (fun s => hNewV s i)) hmV₀
    (fun i => hMoment (hW i) (fun s => hNewW₁ s i))
    (fun i => hMoment (hW i) (fun s => hNewW₂ s i)) hmW₀₁ hmW₀₂
    hEval hTaylor hSlope hq A.graph old hz hOld hGraph

/-- The envelope orbit of the literal solution gives pointwise spatial
smoothness at every physical phase. -/
theorem CarrierOfferFourierReopening.smooth_of_old_source_weights {c : Constants}
    {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (A : CarrierOfferFourierReopening c S Q η κ J v Z t)
    (hJ : J < (∞ : ℝ≥0∞)) (hv : RestartInput S ξ v)
    (P : CoefficientSeries)
    (hCoefficient : A.coefficients = fun j => coordinateTaylorCoefficient (P j))
    {r q : ℝ≥0} {K' : ℝ≥0∞} {ρ : ℝ}
    (hr : 0 < r) (hR : ∀ j, (r : ℝ≥0∞) < (P j).radius)
    (hK : K' < (∞ : ℝ≥0∞))
    (ha : ∀ j, ModeSubstitutionAt 20 (rateCoefficient c j) r K' (coordinateTaylorCoefficient (P j)))
    (hq : q < 1) (hz : ‖A.graph‖ < ρ)
    (hOldV : ∀ s i, modeSourceNorm s 1 (A.values i) < (∞ : ℝ≥0∞))
    (hOldW₁ : ∀ s i, modeSourceNorm s 1 (A.rates i) < (∞ : ℝ≥0∞))
    (hOldW₂ : ∀ s i, modeSourceNorm s 2 (A.rates i) < (∞ : ℝ≥0∞))
    (hSmall :
      let h := carrierOfferValueBudget J S η + carrierRestartBudget c S ξ
      let w := carrierOfferRateBudget J S η + carrierRestartBudget c S ξ
      ‖(auxFourierNormalization : ℂ)‖ₑ * periodicValueBall h ρ ≤ (r : ℝ≥0∞) ∧
      2 * normalizedProductConstant 20 * ((Fintype.card ValueIndex : ℝ≥0∞) *
        periodicValueBall h ρ) ≤ (r : ℝ≥0∞) ∧
      periodicResidualSlope c 20 K' (periodicValueBall h ρ) (periodicRateBall w ρ) ≤ (q : ℝ≥0∞)) :
    ∀ θ j, ContDiff ℝ (∞ : ℕ∞ω) (auxiliarySlot (A.auxiliary θ) j) := by
  have hOrbit := A.envelopeOrbit_of_old_source_weights hJ hv P hCoefficient hr hR hK ha hq hz
    hOldV hOldW₁ hOldW₂ hSmall
  have hSmooth := reconstructedAux_smooth_of_translationOrbit A.graph
    (contDiff_physicalOrbit_of_envelopeOrbit hOrbit)
  exact fun θ j => hSmooth θ _ (auxiliarySlot_mem _ j)

/-- The actual root lies strictly inside the contraction chart at a
slightly larger radius. Choosing the larger reserve leaves the
Fourier graph and its cubic entrance price fixed. -/
theorem eventually_carrierReopened_envelopeOrbit_of_old_source_weights
    (c : Constants) {J : ℝ≥0∞} (hJ : J < (∞ : ℝ≥0∞))
    {η ξ α κ : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α) (hα : 0 ≤ α)
    (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∀ᶠ S : ℝ in atTop, ∀ {Q t : ℝ} {v : CarrierData} {Z : ℝ → Development}
      (A : CarrierOfferFourierReopening c S Q η κ J v Z t),
      RestartInput S ξ v →
      (∀ m i, modeSourceNorm m 1 (A.values i) < (∞ : ℝ≥0∞)) →
      (∀ m i, modeSourceNorm m 1 (A.rates i) < (∞ : ℝ≥0∞)) →
      (∀ m i, modeSourceNorm m 2 (A.rates i) < (∞ : ℝ≥0∞)) →
      ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph 20 x (A.graph j)) := by
  let C := carrierReopenChart c
  let κ' := (κ + 3/2)/2
  have hκ' : κ < κ' := by dsimp [κ']; linarith
  have hκ'' : κ' < 3/2 := by dsimp [κ']; linarith
  filter_upwards [eventually_carrierReopen_cubicBall c 20 C.bound_finite hJ C.radius_pos
    (ε := 1) zero_lt_one hη hξ hα (hgap.trans hκ') hκ'', eventually_gt_atTop (1 : ℝ)]
    with S hChart hS
  intro Q t v Z A hv hV hW₁ hW₂
  obtain ⟨_,_,hEval,hTaylor,_,hSlope⟩ := hChart
  have hμ : 0 < weakScale S := by
    unfold weakScale
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hS) _)
      (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hInterior : ‖A.graph‖ < carrierReopenRadius S κ' := by
    apply A.graph_bound.trans_lt
    unfold carrierReopenRadius
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hS hκ') (pow_pos hμ _)) (by norm_num)
  exact A.envelopeOrbit_of_old_source_weights hJ hv C.series A.coefficients_eq
    C.radius_pos C.radius_inside C.bound_finite C.substitution (q := 1/2) (by norm_num)
    hInterior hV hW₁ hW₂ ⟨hEval,hTaylor,by simpa using hSlope⟩

end QG.Scalar.Geometry.AuxiliaryPrice
