import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenChargeScale
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenDevelopedPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferMetricEnd
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferChargeReadout

/-! Charge comparison on the literal old and changed physical offer. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open ProperChange
open private tendsto_weakScale_power
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private massValues massRates from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenChargeComparison

private theorem charge_slice_of_offer {c : Constants} {Z : Development} {t : ℝ}
    {H : Space3 → DensityValues} {D : Space3 → DensityRates} {φ : Function3}
    (hData : sliceData c Z t =
      ((fun x => (H x).metric), (fun x => (D x).momentum), φ, fun x => (D x).scalarMomentum))
    (hReg : RegularOfferDensity c H D φ)
    (hC : (fieldsOfOfferDensity c H D φ).AdmEquations c slicePotentials)
    (hEnd : Tendsto (surfaceFlux (excessFlux (Lab.sliceMetric Z t))) atTop (𝓝 0)) :
    CarrierChargeSlice c Z t := by
  have hM : Lab.sliceMetric Z t = fun x => (H x).metric :=
    funext fun x => congrArg (fun A : SliceData => A.1 x) hData
  have hP : Lab.sliceMomentum c Z t = fun x => (D x).momentum :=
    funext fun x => congrArg (fun A : SliceData => A.2.1 x) hData
  exact ⟨(by
    change (sliceFields c (sliceData c Z t)).AdmEquations c slicePotentials
    rw [hData]
    exact hC), hM ▸ hReg.metric.of_le (by decide), hM ▸ hReg.metricSymm, hM ▸ hReg.detPos,
    hP ▸ hReg.momentum.of_le (by decide), hP ▸ hReg.momentumSymm, hEnd⟩

private theorem charge_coordinates_continuous {H : Space3 → DensityValues}
    (h : MatSmooth 2 (fun x => (H x).metric)) :
    Continuous (fun x => (noShiftValues (H x) 0).coords) := by
  change Continuous (fun x => ((fun i j => (H x).metric i j), (0 : ℝ), (0 : Axis → ℝ)))
  exact (continuous_pi fun i => continuous_pi fun j => (h i j).continuous).prodMk continuous_const

/-- The developed Fourier reopening fixes the mass and translation
sphere limits of any second development with its physical data. Apply
the annular estimates on the reached graph before evaluating the
nonlinear flux. The exterior hypotheses concern the developed background
on the old slice and the free change. -/
theorem eventually_carrierOffer_fourierEndCharge (c : Constants) {J : ℝ≥0∞} (hJ : J < ∞)
    {η ξ α κ δ B : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α) (hα : 0 ≤ α)
    (hα' : α < 1/6) (hκ : κ < 1/2) (hgap : 3 * α ≤ δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q (v : CarrierData) (Z : ℝ → Development) t, RestartInput S ξ v →
      ∀ R : CarrierOfferFourierReopening c S Q η κ J v Z t, ∀ θ (F : Development) τ,
        let Z₀ := Z θ
        let H₀ := fun x => offerDensityValues Z₀ (t,x)
        let D₀ := fun x => offerDensityRates c Z₀ (t,x)
        let φ₀ := fun x => Z₀.2 (t,x)
        let H₁ := reopenedOfferValues c v Z₀ t (R.auxiliary θ)
        let D₁ := reopenedOfferRates c v Z₀ t (R.auxiliary θ)
        let φ₁ := fun x => Z₀.2 (t,x) + v.q sc 0 x
        RegularOfferDensity c H₀ D₀ φ₀ →
        RegularOfferDensity c H₁ D₁ φ₁ →
        (fieldsOfOfferDensity c H₀ D₀ φ₀).AdmEquations c slicePotentials →
        (fieldsOfOfferDensity c H₁ D₁ φ₁).AdmEquations c slicePotentials →
        sliceData c F τ =
          ((fun x => (H₁ x).metric), (fun x => (D₁ x).momentum), φ₁, fun x => (D₁ x).scalarMomentum) →
        (∀ i j, Lab.decays 1 (fun x => Lab.sliceMetric Z₀ t x i j - kr i j)) →
        (∃ Rback B₀ : ℝ, 0 ≤ B₀ ∧ ∀ (r : ℝ) (x : Space3),
          Rback ≤ r → (1 / 2 : ℝ) ≤ ‖x‖ →
            ReopenedOfferAnnularBackground c v Z₀ t r x (B₀ / r)) →
        ∀ p, Lab.EndCharge c Z₀ t p → ‖p‖ ≤ B * weakScale S ^ 2 →
          ∃ q, Lab.EndCharge c F τ q ∧ ‖q‖ ≤ (B + K) * weakScale S ^ 2 ∧
            |q.1 - p.1| ≤ K * weakScale S ^ 3 * S ^ δ ∧
            ‖q - p‖ ≤ K * weakScale S ^ 3 * S ^ (3 * α : ℝ) := by
  obtain ⟨C,hC,hPrices⟩ :=
    eventually_carrierOffer_chargePrices c hJ hη hξ hα (by linarith) hκ
  obtain ⟨r,K,hr,hK,hCharge⟩ :=
    eventually_carrier_charge_comparison_scaled c (B := B) hC hgap hα'
  obtain ⟨e,he,hEnd⟩ := exists_slice_excessFlux_zero
  have hSmall : Tendsto (fun S : ℝ => C * (S ^ α * weakScale S) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      ((tendsto_weakScale_power (b := α) (by linarith)).pow 2).const_mul C
  refine ⟨K,hK,?_⟩
  filter_upwards [hPrices,hCharge,hSmall.eventually_lt_const (lt_min hr he)]
    with S hPrices hCharge hSmall
  intro Q v Z t hv R θ F τ Z₀ H₀ D₀ φ₀ H₁ D₁ φ₁ hReg₀ hReg₁ hC₀ hC₁ hData₁ hEnd₀ hBack p hp hpB
  have hData₀ : sliceData c Z₀ t =
      ((fun x => (H₀ x).metric), (fun x => (D₀ x).momentum), φ₀, fun x => (D₀ x).scalarMomentum) := rfl
  obtain ⟨hm,hd⟩ := hPrices Q v Z t hv R θ
  have hRead₀ := offerDensity_unitLapseReadout c Z₀ t hData₀ hReg₀.jets
  have hRead₁ := offerDensity_unitLapseReadout c F τ hData₁ hReg₁.jets
  have hU₀ : (fun x => (noShiftValues (massValues c Z₀ t x) 0).coords) =
      fun x => (noShiftValues (H₀ x) 0).coords := funext fun x => by
    change (noShiftValues (densityValues c _ _ _ x) 0).coords = _
    rw [(hRead₀ x).2.1]
    rfl
  have hU₁ : (fun x => (noShiftValues (massValues c F τ x) 0).coords) =
      fun x => (noShiftValues (H₁ x) 0).coords := funext fun x => by
    change (noShiftValues (densityValues c _ _ _ x) 0).coords = _
    rw [(hRead₁ x).2.1]
    rfl
  have hRate₀ (i : RateIndex) : (fun x => (massRates c Z₀ t x).entry i) =
      fun x => (noShiftRates (D₀ x) 0).entry i :=
    funext fun x => congrArg (fun D : DensityRates => D.entry i) (hRead₀ x).2.2
  have hRate₁ (i : RateIndex) : (fun x => (massRates c F τ x).entry i) =
      fun x => (noShiftRates (D₁ x) 0).entry i :=
    funext fun x => congrArg (fun D : DensityRates => D.entry i) (hRead₁ x).2.2
  obtain ⟨Rb,Bb,hBb,hBackground⟩ := hBack
  obtain ⟨R₁,C₁,hR₁,_,hSharp⟩ := R.auxiliary_sharp_end hJ hv θ hReg₀ hBb hBackground
  have hEnd₁ := reopenedOffer_metric_chargeEnd hv hReg₀ hEnd₀
    ((R.auxiliary_regular θ (false,none)).of_le (by decide)) hR₁
    (fun x hx => hSharp x hx (false,none))
  have endFlux {G : Development} {s : ℝ} {A : Space3 → DensityValues}
      (hA : ∀ x, Lab.sliceMetric G s x = (A x).metric)
      (hM : MatSmooth 2 (fun x => (A x).metric))
      (hS : ∀ x, (A x).metric.IsSymm) (hD : ∀ x, 0 < (A x).metric.det)
      (hF : (∀ i j, Falls 3 (fun x => (A x).metric i j - kr i j)) ∧
        (∀ k i j, Falls 7 (entryD (fun x => (A x).metric) k i j)))
      (hBound : ∀ x, ‖(noShiftValues (A x) 0).coords - flatBulkCoords‖ < e) :
      Tendsto (surfaceFlux (excessFlux (Lab.sliceMetric G s))) atTop (𝓝 0) := by
    rw [funext hA]
    refine hEnd (hM.of_le (by decide)) hS hD (fun x => ?_) hF.1 hF.2
    exact (norm_fst_le ((noShiftValues (A x) 0).coords - flatBulkCoords)).trans_lt (hBound x)
  have hEndData₀ := sliceMetric_chargeEnd
    (show MatSmooth 2 (Lab.sliceMetric Z₀ t) from hReg₀.metric.of_le (by decide)) hEnd₀
  have hFlux₀ := endFlux (fun x => (hRead₀ x).1) (hReg₀.metric.of_le (by decide))
    hReg₀.metricSymm hReg₀.detPos hEndData₀
    (fun x => (hm x).1.trans_lt (hSmall.trans_le (min_le_right _ _)))
  have hFlux₁ := endFlux (fun x => (hRead₁ x).1) (hReg₁.metric.of_le (by decide))
    hReg₁.metricSymm hReg₁.detPos hEnd₁
    (fun x => (hm x).2.1.trans_lt (hSmall.trans_le (min_le_right _ _)))
  apply hCharge Z₀ F t τ (charge_slice_of_offer hData₀ hReg₀ hC₀ hFlux₀)
    (charge_slice_of_offer hData₁ hReg₁ hC₁ hFlux₁)
  · rw [hU₀]
    exact charge_coordinates_continuous (hReg₀.metric.of_le (by decide))
  · rw [hU₁]
    exact charge_coordinates_continuous (hReg₁.metric.of_le (by decide))
  · intro x
    rw [hU₀,hU₁]
    constructor
    · exact Metric.mem_ball.mpr ((hm x).1.trans_lt (hSmall.trans_le (min_le_left _ _)))
    · exact Metric.mem_ball.mpr ((hm x).2.1.trans_lt (hSmall.trans_le (min_le_left _ _)))
  · intro x
    change ‖(noShiftValues (massValues c F τ x) 0).coords -
      (noShiftValues (massValues c Z₀ t x) 0).coords‖ ≤ _
    rw [congrFun hU₀ x,congrFun hU₁ x]
    exact (hm x).2.2
  · intro i
    simpa only [hRate₀ i] using (hd i).1
  · intro i
    simpa only [hRate₁ i] using (hd i).2.1
  · intro i
    simpa only [hRate₀ i,hRate₁ i] using (hd i).2.2
  · exact hp
  · exact hpB

end QG.Scalar.Geometry.AuxiliaryPrice
