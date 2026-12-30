import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedAffineEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeCauchyRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleLow
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleEntrancePrice

/-! All rate components of the same stationary entrance are in weighted
cylindrical L² at every ordinary order. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private partialD_slice_eq from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial
open private initialCauchyValuePrice_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeCauchyRates

private theorem stationarySlice_spatialMetricRate {c : Constants} {a : Aux} {y : Amp}
    {Z : Development} (hSlice : CylinderInitialSlice c a y Z)
    (x : Space3) (d : Axis) (i j : Index) :
    d4 (carrierField Z (.inl (i,j))) d.succ (-1,x) =
      ∑ l, metricCauchyCoefficient c (d.succ,i,j) l
        (densityValueOffset (baseDensityValues c y a x)) * (baseDensityRates c y a x).entry l := by
  have hMetric (i j : Index) :
      (fun r => liftMetric c y a r i j) = fun r => Z.1 (-1,r) i j :=
    funext fun r => congrArg (fun g : Tensor => g i j) (hSlice.develops r).1.symm
  have hD (f : Function3) (hf : f ∈ auxFields a) : DifferentiableAt ℝ f x :=
    ((hSlice.regular f hf).1.differentiable (by decide)) x
  rw [metricCauchyCoefficient_sum,harmonicCauchyJet_spatial,
    rawMetricCauchyJet_space c y a x
      (fun i j => by
        change DifferentiableAt ℝ (fun r => liftMetric c y a r i.succ j.succ) x
        rw [hMetric]
        exact (hSlice.metricSmooth _ _).differentiable (by decide) _ |>.comp x
          ((differentiable_const _).prodMk differentiable_id).differentiableAt)
      (hD _ (auxiliarySlot_mem a (true,none)))
      (fun j => hD _ (auxiliarySlot_mem a (true,some j))) d, matD_apply,hMetric,
    partialD_slice_eq ((hSlice.metricSmooth i j).differentiable (by decide) _) d]
  simp only [carrierField,Sum.elim_inl,d4,fderiv_sub_const]

set_option maxHeartbeats 3000000 in
/-- An order-independent scale threshold supplies all spatial rates on
the stationary graph, including the free scalar gradient. -/
theorem eventually_carrierStationaryInput_rate_weights (c : Constants) (B L : ℝ) :
    ∀ᶠ S : ℝ in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ {K C M : ℝ≥0∞}, C < ∞ → ∀ X : CarrierStationaryInput c B L S Q K C M u,
        ∀ k m, modeSourceNorm m 2 (X.rates k) < ∞ := by
  let g (k : Axis × Index × Index) (j : RateIndex) (x : ValueIndex → ℝ) :=
    metricCauchyCoefficient c (k.1.succ,k.2.1,k.2.2) j x
  have hg (k : Axis × Index × Index) (j : RateIndex) : AnalyticAt ℝ (g k j) 0 :=
    analyticAt_metricCauchyCoefficient c _ j
  obtain ⟨A,hA,hRates⟩ := eventually_initialCarrier_envelopeRateFamily g hg c B L
  refine hRates.mono fun S hS Q u hu K C M hC X k m => ?_
  have hInput (j : ReducedRate) : modeSourceNorm 45 1 (X.rates j) < ∞ :=
    (X.rate_price j 1 (Or.inl rfl)).trans_lt
      (ENNReal.mul_lt_top hC (initialRateBudget_lt_top c B L S))
  rcases k with ⟨b,j⟩
  induction b using Fin.cases with
  | zero => exact X.rate_high j m
  | succ d =>
    rcases j with ⟨i,j⟩ | ⟨⟩
    · obtain ⟨v,hv,hCost,hHigh,hRead⟩ :=
        hS Q u hu X.graph X.real X.norm X.envelope (d,i,j)
      have hFin : modeSourceNorm 45 1 v < ∞ :=
        (hCost 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top
          (ENNReal.add_lt_top.mpr
            ⟨ENNReal.sum_lt_top.mpr (fun _ _ => enorm_lt_top),
              ENNReal.mul_lt_top hA (initialCauchyValuePrice_lt_top c B L S)⟩)
          (initialRateBudget_lt_top c B L S))
      have hEq := evalMode_injective_ae Q hv (X.rate_measurable (d.succ,.inl (i,j))) hFin
        (hInput (d.succ,.inl (i,j))) fun θ x => by
          rw [hRead θ (X.slice.amplitude θ) (X.slice.slice θ).smooth (X.slice.data θ) x,
            (X.jet θ).2 (d.succ,.inl (i,j)) x (mem_univ x)]
          exact congrArg Complex.ofReal
            (stationarySlice_spatialMetricRate (X.slice.slice θ) x d i j).symm
      exact (modeSourceNorm_congr_ae (s := m) (p := 2) hEq).symm ▸ hHigh m
    · let i : RateIndex := .inr (.inr (.inr (.inl d)))
      let v := carrierFreeRates c Q u i
      have hv := carrierFreeRates_measurable c Q u i
      obtain ⟨_,hFree₁,hFree₂⟩ := CarrierInput_freeBudgets (s := 45) le_rfl c hu
      have hv₁ := (hFree₁ i).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top)
      have hv₂ := (hFree₂ i).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top)
      obtain ⟨_,hMoment₁,hMoment₂⟩ := carrierFree_sourceMoments c hu.2 Q 45
      have hOrbit := contDiff_rateEnvelopeTranslation hv hv₁ hv₂ (hMoment₁ i) (hMoment₂ i)
      have hEq := evalMode_injective_ae Q hv (X.rate_measurable (d.succ,.inr ())) hv₁
        (hInput (d.succ,.inr ())) fun θ x => by
          have hRead := (evalMode_carrierFree_physical (s := 45) le_rfl c hu θ x (X.slice.data θ)).2 i
          rw [show evalMode Q v θ x = _ from hRead, (X.jet θ).2 _ x (mem_univ x)]
          congr 1
          change partialD (position (X.slice.amplitude θ) sc) d x =
            d4 (X.slice.development θ).2 d.succ (-1,x)
          rw [← partialD_slice_eq ((X.slice.slice θ).scalarSmooth.differentiable (by decide) _) d,
            funext fun r => (X.slice.slice θ).develops r |>.2.1]
      exact (modeSourceNorm_congr_ae (s := m) (p := 2) hEq).symm ▸
        modeSourceNorm_two_of_smoothRateEnvelopeOrbit hv hOrbit m

set_option maxHeartbeats 1800000 in
/-- The all-order rate estimate concerns the same affine entrance vector
chosen by the global readout, on the full counting-times-Lebesgue cylinder. -/
theorem eventually_carrierAffineEntrance_rate_weights_of_selected
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B : ℝ}
    (W : CarrierStationaryWindow c B) :
    ∀ᶠ S : ℝ in atTop, ∀ (Q : ℝ) (d : CarrierData), CarrierInput S Q B d →
      ∀ {L : ℝ} {a₀ : ℝ → Aux} {a : ReducedComponent → HarmonicLp 1}
        {v₀ : ReducedRate → CylinderL2} {V : ReducedComponent → ModeDensity} {G : ReducedRate → ModeDensity}
        (E : CarrierEntranceSlice c Q d a₀),
        selectedCarrierEntrance (S := S) (Q := Q) W d = some (a₀,E.development) →
        E.AgreesOn V G univ →
        CarrierAffineEntrancePrices P M Q (weakScale S) L a v₀ V G →
        ∀ k m, eLpNorm (cylinderWeightedMode m (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure < ∞ := by
  classical
  refine (eventually_carrierStationaryInput_rate_weights c B W.radius).mono
    fun S hRates Q d hd L a₀ a v₀ V G E hSelect hTrace hPrice k m => ?_
  have hs : Nonempty (CarrierStationaryInput c B W.radius S Q
      W.valueBudget W.rateBudget W.slowBudget d) := by
    by_contra h
    simp [selectedCarrierEntrance,h] at hSelect
  let X := W.chooseInput hs
  have hDev : X.slice.development = E.development :=
    congrArg Prod.snd (Option.some.inj ((W.selected_eq hs).symm.trans hSelect))
  have hX₁ : modeSourceNorm 45 1 (X.rates k) < ∞ :=
    (X.rate_price k 1 (Or.inl rfl)).trans_lt
      (ENNReal.mul_lt_top W.rate_finite (initialRateBudget_lt_top c B W.radius S))
  let v : ModeDensity := fun l ξ => v₀ k (l,ξ)
  have hv (l) : Measurable (v l) :=
    (Lp.stronglyMeasurable (v₀ k)).measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨H,hH,hHolder⟩ := exists_carrierRootMode_one_le_cylinderWeighted
  have hV₂ : eLpNorm (cylinderWeightedMode 2 v) 2 phaseFrequencyMeasure < ∞ := by
    rw [← carrierRescaledNorm_one_eq_weighted]
    exact (hPrice.ratePrice 1 zero_le_one le_rfl (m := 2) (by decide) k).trans_lt ENNReal.ofReal_lt_top
  have hV₁ : modeSourceNorm 0 1 v < ∞ := by
    rw [← eLpNorm_cylinderMode_L1_eq _ hv]
    have hZero : carrierRootMode 1 0 (v₀ k) = ⇑(v₀ k) := by
      funext p
      simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
    simp only [v,Prod.eta]
    rw [← hZero]
    exact (hHolder 0 2 (by decide) _ (Lp.stronglyMeasurable (v₀ k)).measurable).trans_lt
      (ENNReal.mul_lt_top hH hV₂)
  have hEq := evalMode_injective_ae Q hv (X.rate_measurable k) hV₁ hX₁
    fun θ x => by
      rw [evalMode_congr_ae Q θ x (cylinder_ae_section (hPrice.rateRep k)),
        (hTrace θ).2 k x (mem_univ _),(X.jet θ).2 k x (mem_univ _),hDev]
  have hw := cylinder_ae_of_mode hv (X.rate_measurable k) hEq
  have hw' : cylinderWeightedMode m v =ᵐ[phaseFrequencyMeasure] cylinderWeightedMode m (X.rates k) :=
    hw.mono fun p hp => by
      change v p.1 p.2 = X.rates k p.1 p.2 at hp
      simp only [cylinderWeightedMode,hp]
  rw [eLpNorm_congr_ae hw']
  exact (cylinderL2_le_modeSourceNorm_two m (X.rate_measurable k)).trans_lt
    (hRates Q d hd W.rate_finite X k (2*m))

end QG.Scalar.Geometry.AuxiliaryPrice
