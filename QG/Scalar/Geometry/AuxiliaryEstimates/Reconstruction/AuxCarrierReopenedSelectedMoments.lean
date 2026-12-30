import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedEntranceMoments
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedAuxiliarySmooth
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedJetConstraints
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedOfferFourierEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeAnalyticRates

/-! All-order moments of the selected reopened harmonic entrance. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6500
set_option maxHeartbeats 8000000

/-- All-order old source weights give the smooth envelope orbits of the literal
changed sources on the selected graph. -/
theorem CarrierOfferFourierReopening.changedEnvelopeOrbits_of_old_source_weights
    {c : Constants} {S Q η κ ξ t : ℝ} {J : ℝ≥0∞} {v : CarrierData} {Z : ℝ → Development}
    (R : CarrierOfferFourierReopening c S Q η κ J v Z t)
    (hv : RestartInput S ξ v)
    (hGraph : ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph 20 x (R.graph j)))
    (hOldV : ∀ m i, modeSourceNorm m 1 (R.values i) < ⊤)
    (hOldW₁ : ∀ m j, modeSourceNorm m 1 (R.rates j) < ⊤)
    (hOldW₂ : ∀ m j, modeSourceNorm m 2 (R.rates j) < ⊤)
    {φ₀ : ModeDensity} (hφm : ∀ l, Measurable (φ₀ l))
    (hφ : ∀ m, modeSourceNorm m 1 φ₀ < ⊤) :
    (∀ i, HasSmoothEnvelopeOrbit 20 1
      (affineCarrierValues 20 (changedCarrierValues c v R.values) R.graph i)) ∧
    (∀ j, HasSmoothRateEnvelopeOrbit 20
      (affineCarrierRates 20 (changedCarrierRates c v R.rates) R.graph j)) ∧
    HasSmoothEnvelopeOrbit 20 1 (φ₀ + ScalarModel.harmonic (v.q sc)) := by
  obtain ⟨hV,hW₁,hW₂⟩ := changedCarrier_allWeights c hv R.values R.rates hOldV hOldW₁ hOldW₂
  have hVm (i l) : Measurable (changedCarrierValues c v R.values i l) :=
    (R.values_measurable i l).add (carrierFreeValues_measurable c v i l)
  have hWm (j l) : Measurable (changedCarrierRates c v R.rates j l) :=
    (R.rates_measurable j l).add (carrierFreeRates_measurable c 0 v j l)
  have hValueOrbit (i) : HasSmoothEnvelopeOrbit 20 1 (changedCarrierValues c v R.values i) :=
    sourceEnvelopeTranslation_exists (hVm i) (hV 20 i)
      (sourceMoment_envelope_lt_top_of_all_weights 20 1 (hVm i) (fun n => hV (20+n) i))
  have hRateOrbit (j) : HasSmoothRateEnvelopeOrbit 20 (changedCarrierRates c v R.rates j) :=
    contDiff_rateEnvelopeTranslation (hWm j) (hW₁ 20 j) (hW₂ 20 j)
      (sourceMoment_envelope_lt_top_of_all_weights 20 1 (hWm j) (fun n => hW₁ (20+n) j))
      (sourceMoment_envelope_lt_top_of_all_weights 20 2 (hWm j) (fun n => hW₂ (20+n) j))
  obtain ⟨hFOrbit,hGOrbit⟩ := affineSources_haveSmoothEnvelopeOrbits hValueOrbit hRateOrbit hGraph
  obtain ⟨hRestartMeas,_,_⟩ := restart_scalarMode_readout hv
  have hRestart (m : ℕ) : modeSourceNorm m 1 (ScalarModel.harmonic (v.q sc)) < ⊤ :=
    (rapid_periodic_harmonic_prices (contDiff_infty.mpr (v.regular sc).1.2.1)
      (v.regular sc).1.1 (hv.2 sc).1 m).1
  have hΦm (l : ℤ) : Measurable ((φ₀ + ScalarModel.harmonic (v.q sc)) l) :=
    (hφm l).add (hRestartMeas l)
  have hΦ (m : ℕ) : modeSourceNorm m 1 (φ₀ + ScalarModel.harmonic (v.q sc)) < ⊤ :=
    (modeSourceNorm_add_le m le_rfl _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hφ m,hRestart m⟩)
  exact ⟨hFOrbit,hGOrbit,sourceEnvelopeTranslation_exists hΦm (hΦ 20)
    (sourceMoment_envelope_lt_top_of_all_weights 20 1 hΦm (fun n => hΦ (20+n)))⟩

/-- Any two Fourier entrances of the same changed first jet have the same
configuration and rate densities almost everywhere in each mode. -/
theorem CarrierReopenedFourierEntrance.densities_ae_eq
    {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
    {B W B' W' : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (E' : CarrierReopenedFourierEntrance c Q t τ v Z a B' W')
    (hB : B < ⊤) (hW : W < ⊤) (hB' : B' < ⊤) (hW' : W' < ⊤) :
    (∀ j l, E.config j l =ᵐ[volume] E'.config j l) ∧
    ∀ k l, E.rate k l =ᵐ[volume] E'.rate k l := by
  constructor
  · intro j
    apply evalMode_injective_ae Q (E.config_measurable j) (E'.config_measurable j)
      ((E.config_bound j).trans_lt hB) ((E'.config_bound j).trans_lt hB')
    intro θ x
    rw [E.config_read, E'.config_read, (HasDensityCauchyJet.reduced_readouts (E.jet θ) x).1 j,
      (HasDensityCauchyJet.reduced_readouts (E'.jet θ) x).1 j]
  · intro k
    apply evalMode_injective_ae Q (E.rate_measurable k) (E'.rate_measurable k)
      ((E.rate_bound k 1 (Or.inl rfl)).trans_lt hW) ((E'.rate_bound k 1 (Or.inl rfl)).trans_lt hW')
    intro θ x
    rw [E.rate_read, E'.rate_read, (HasDensityCauchyJet.reduced_readouts (E.jet θ) x).2 k,
      (HasDensityCauchyJet.reduced_readouts (E'.jet θ) x).2 k]

/-- The same old offer and the same stationary-selected reopening supply all
finite weighted configuration and rate moments on any finite-price entrance of
their changed jet. The scale threshold precedes the carrier, offer and order. -/
theorem eventually_carrierOfferFourierReopening_entrance_moments (c : Constants) {J Jφ : ℝ≥0∞}
    (hJ : J < ⊤) (hJφ : Jφ < ⊤) {η ξ α κ : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α)
    (hα : 0 ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∀ᶠ S : ℝ in atTop,
      ∀ {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development},
      RestartInput S ξ v → CarrierDevelopedOfferScalar Q S η Jφ Z t →
      (∃ φ : ModeDensity, (∀ l, Measurable (φ l)) ∧ (∀ m, modeSourceNorm m 1 φ < ⊤) ∧
        ∀ θ x, evalMode Q φ θ x = ((Z θ).2 (t,x) : ℂ)) →
      (∀ θ, RegularOfferDensity c (fun x => offerDensityValues (Z θ) (t,x))
        (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x))) →
      ∀ R : CarrierOfferFourierReopening c S Q η κ J v Z t,
      (∀ m i, modeSourceNorm m 1 (R.values i) < ⊤) →
      (∀ m k, modeSourceNorm m 1 (R.rates k) < ⊤) →
      (∀ m k, modeSourceNorm m 2 (R.rates k) < ⊤) →
      ∀ {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z R.auxiliary B W),
      B < ⊤ → W < ⊤ →
      (∀ j m, modeSourceNorm m 1 (E.config j) < ⊤) ∧
      ∀ k m, modeSourceNorm m 1 (E.rate k) < ⊤ ∧ modeSourceNorm m 2 (E.rate k) < ⊤ := by
  obtain ⟨ε,δ,K,hε,hδ,hK,hEntrance⟩ := exists_reopenedOffer_fourierEntrance_with_envelopeMoments c
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have hef : e < ⊤ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
  let n := auxFourierNormalization
  have hn : 0 < n := Real.rpow_pos_of_pos (by positivity) _
  let a := min δ (n * e.toReal)
  have ha : 0 < a := lt_min hδ (mul_pos hn (ENNReal.toReal_pos he.ne' hef.ne))
  have hLim (p : ℝ) (hp : p < 1) :
      Tendsto (fun S : ℝ => ENNReal.ofReal (S^p * weakScale S^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_carrierOffer_quadratic hp)
  have hScalar : Tendsto (fun S => carrierOfferValueBudget Jφ S η +
        ENNReal.ofReal (weakScale S^2 * S^ξ)) atTop (𝓝 0) := by
    have hξLim : Tendsto (fun S : ℝ => ENNReal.ofReal (weakScale S^2 * S^ξ)) atTop (𝓝 0) := by
      simpa only [mul_comm] using hLim ξ (by linarith)
    simpa only [carrierOfferValueBudget, mul_zero, zero_add] using
      (ENNReal.Tendsto.const_mul (hLim η (by linarith)) (Or.inr hJφ.ne)).add hξLim
  filter_upwards [eventually_carrierReopen_cubicBall c 20 (K := 0) (by simp) hJ
    (r := 1) zero_lt_one ha hη hξ hα hgap hκ, hScalar.eventually_lt_const he,
    eventually_carrierReopened_envelopeOrbit_of_old_source_weights c hJ hη hξ hα hgap hκ]
    with S hSmall hScalar hOrbit
  intro Q t τ v Z hv hLowScalar hHighScalar hOld R hOldV hOldW₁ hOldW₂ B W E hB hW
  obtain ⟨φ₀,hφm,hφn,hφr⟩ := hLowScalar
  obtain ⟨φ,hφm',hφn',hφr'⟩ := hHighScalar
  have hφEq := evalMode_injective_ae Q hφm hφm'
    (hφn.trans_lt (ENNReal.mul_lt_top hJφ ENNReal.ofReal_lt_top)) (hφn' 20)
    (fun θ x => (hφr θ x).trans (hφr' θ x).symm)
  obtain ⟨hFOrbit,hGOrbit,hΦOrbit⟩ := R.changedEnvelopeOrbits_of_old_source_weights hv
    (hOrbit R hv hOldV hOldW₁ hOldW₂) hOldV hOldW₁ hOldW₂ hφm (fun m => by
      rw [modeSourceNorm_congr_ae hφEq]
      exact hφn' m)
  let V := periodicValueBall (carrierOfferValueBudget J S η + carrierRestartBudget c S ξ)
    (carrierReopenRadius S κ)
  let T := reopenedFourierValueBudget c J Jφ S η ξ κ
  have hw : carrierOfferRateBudget J S η < ⊤ := ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top
  have hNear := hSmall.2.1
  have hNorm : ‖(auxFourierNormalization : ℂ)‖ₑ = ENNReal.ofReal n := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hn.le]
  have hV : V < e := by
    have hx := hNear.trans_le (ENNReal.ofReal_le_ofReal (min_le_right δ (n * e.toReal)))
    rw [ENNReal.ofReal_mul hn.le, ENNReal.ofReal_toReal hef.ne, ← hNorm] at hx
    exact lt_of_not_ge fun h => hx.not_ge (mul_le_mul_right h _)
  have hT : T < e := max_lt hV hScalar
  have hCompat (θ : ℝ) : DensityCauchySpatialRates (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)) :=
    ⟨fun x k i j => ((hOld θ).jets.metric x k i j).symm,
      fun x k => ((hOld θ).jets.lapse x k).symm,
      fun x k j => ((hOld θ).jets.shift x k j).symm,
      fun x k => ((hOld θ).jets.scalar x k).symm⟩
  obtain ⟨E',hHigh⟩ := hEntrance (τ := τ) hv R.graph_real R.graph_bound R.values R.rates φ₀
    (carrierOfferValueBudget J S η) (carrierOfferRateBudget J S η) (carrierOfferValueBudget Jφ S η)
    R.values_measurable R.rates_measurable hφm R.values_bound R.rates_one_bound R.rates_two_bound hφn
    R.values_readout R.rates_readout hφr hCompat (fun θ => (hOld θ).metricSymm) (fun θ => (hOld θ).momentumSymm)
    (hT.trans hef) (hT.le.trans (min_le_left _ _)) hw (hNear.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hD : reopenedFourierRateBudget c J S η ξ κ < ⊤ := by
    have hb := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
      (b := ENNReal.ofReal (weakScale S ^ 2 * S ^ ξ))
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hw,hb⟩,
      ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  obtain ⟨hConfigEq,hRateEq⟩ := E.densities_ae_eq E' hB hW
    (ENNReal.mul_lt_top hK (hT.trans hef)) (ENNReal.mul_lt_top hK hD)
  obtain ⟨hConfig,hRate⟩ := hHigh hFOrbit hGOrbit hΦOrbit
  refine ⟨fun j m => ?_,fun k m => ?_⟩
  · rw [modeSourceNorm_congr_ae (hConfigEq j)]
    exact hConfig j m
  · simp only [modeSourceNorm_congr_ae (hRateEq k)]
    exact hRate k m

end QG.Scalar.Geometry.AuxiliaryPrice
