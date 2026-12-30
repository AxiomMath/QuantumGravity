import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferWeakReopen
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferCubicBall
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierGlobalOffer
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxMetricDeterminant
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseRegularity

/-! Cubic reopening at the actual phasewise offer of the whole-space first wait. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private rateCoefficient_series_substitutions from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationarySeed

set_option maxRecDepth 6500
set_option maxHeartbeats 6000000

/-- The solved constraint and gauge residual at the actual offer, tested
against arbitrary compact smooth auxiliary variations. -/
def CarrierOfferWeakResidual (c : Constants) (v : CarrierData)
    (Z : ℝ → Development) (t : ℝ) (A : ℝ → Aux) : Prop :=
  ∀ θ, (∀ x, 1 / 2 < (reopenedOfferValues c v (Z θ) t (A θ) x).metric.det) ∧
    ∀ test : Aux, QG.ScalarModel.variation test →
      let changeDensity (x : Space3) :=
        fderiv ℝ (densityAtJet c (reopenedOfferValues c v (Z θ) t (A θ) x)
          (reopenedOfferRates c v (Z θ) t (A θ) x)) 0 (auxiliaryJetAt test x) -
        fderiv ℝ (densityAtJet c (offerDensityValues (Z θ) (t,x))
          (offerDensityRates c (Z θ) (t,x))) 0 (auxiliaryJetAt test x)
      Integrable changeDensity ∧ (∫ x, changeDensity x) = 0

def CarrierOfferWeakReopened (c : Constants) (S Q κ : ℝ) (v : CarrierData)
    (Z : ℝ → Development) (t : ℝ) : Prop :=
  ∃ A : ℝ → Aux, auxPrice Q 20 A (weakScale S^3 * S^κ) ∧
    CarrierOfferWeakResidual c v Z t A

/-- Finite spatial regularity of the actual fixed-point witness. -/
def CarrierOfferRegularWeakReopened (c : Constants) (S Q κ : ℝ) (v : CarrierData)
    (Z : ℝ → Development) (t : ℝ) : Prop :=
  ∃ A : ℝ → Aux, auxPrice Q 20 A (weakScale S^3 * S^κ) ∧
    (∀ θ j, ContDiff ℝ 20 (auxiliarySlot (A θ) j)) ∧ CarrierOfferWeakResidual c v Z t A

theorem CarrierOfferRegularWeakReopened.weak {c : Constants} {S Q κ : ℝ}
    {v : CarrierData} {Z : ℝ → Development} {t : ℝ}
    (h : CarrierOfferRegularWeakReopened c S Q κ v Z t) :
    CarrierOfferWeakReopened c S Q κ v Z t := by
  obtain ⟨A,hPrice,_,hWeak⟩ := h
  exact ⟨A,hPrice,hWeak⟩

/-- The Taylor series and bounds chosen before the scale and the offer. -/
structure CarrierReopenChart (c : Constants) where
  series : CoefficientSeries
  radius : ℝ≥0
  bound : ℝ≥0∞
  radius_pos : 0 < radius
  radius_inside : ∀ j, (radius : ℝ≥0∞) < (series j).radius
  bound_finite : bound < ∞
  substitution : ∀ j, ModeSubstitutionAt 20 (rateCoefficient c j) radius bound
    (coordinateTaylorCoefficient (series j))

def carrierReopenChart (c : Constants) : CarrierReopenChart c :=
  Classical.choice (by
    obtain ⟨P,r,hr,hR,K,hK,ha⟩ := rateCoefficient_series_substitutions 20 c
    exact ⟨⟨P,r,K,hr,hR,hK,ha⟩⟩)

/-- The compact residual, end estimates and harmonic entrance use one
auxiliary solution and the same old Fourier representatives. -/
structure CarrierOfferFourierReopening (c : Constants) (S Q η κ : ℝ)
    (J : ℝ≥0∞) (v : CarrierData) (Z : ℝ → Development) (t : ℝ) where
  values : ValueIndex → ModeDensity
  rates : RateIndex → ModeDensity
  values_measurable : ∀ i l, Measurable (values i l)
  rates_measurable : ∀ i l, Measurable (rates i l)
  values_real : ∀ i, ModeConjugateSymmetric (values i)
  rates_real : ∀ i, ModeConjugateSymmetric (rates i)
  values_bound : ∀ i, modeSourceNorm 20 1 (values i) ≤ carrierOfferValueBudget J S η
  rates_one_bound : ∀ i, modeSourceNorm 20 1 (rates i) ≤ carrierOfferRateBudget J S η
  rates_two_bound : ∀ i, modeSourceNorm 20 2 (rates i) ≤ carrierOfferRateBudget J S η
  values_readout : ∀ θ x i, evalMode Q (values i) θ x =
    (densityValueOffset (offerDensityValues (Z θ) (t,x)) i : ℂ)
  rates_readout : ∀ θ x i, evalMode Q (rates i) θ x =
    ((offerDensityRates c (Z θ) (t,x)).entry i : ℂ)
  graph : AuxiliaryModeGraph Q
  graph_real : graph ∈ RealAuxiliaryModeGraph 20 Q
  graph_bound : ‖graph‖ ≤ carrierReopenRadius S κ
  coefficients : RateCoefficientIndex → TaylorWord ValueIndex → ℝ
  coefficients_analytic : ∃ r : ℝ≥0, ∃ K : ℝ≥0∞, 0 < r ∧ K < ∞ ∧
    ∀ j, ModeSubstitutionAt 20 (rateCoefficient c j) r K (coefficients j)
  coefficients_eq : coefficients = fun j => coordinateTaylorCoefficient ((carrierReopenChart c).series j)
  graph_equation : ∀ j l, graphDensity 20 (graph j) l =ᵐ[volume] residualInverseModes c Q
    (periodicResidualValue c 20 coefficients (changedCarrierValues c v values)
      (changedCarrierRates c v rates) graph - rateValueModes c coefficients values rates)
    (periodicResidualFlux 20 coefficients (changedCarrierValues c v values)
      (changedCarrierRates c v rates) graph - fun i j => rateFluxModes coefficients values rates (j,i)) j l
  auxiliary_price : auxPrice Q 20 (reconstructedAux Q (fun j => graphDensity 20 (graph j)))
    (weakScale S^3 * S^κ)
  residual : CarrierOfferWeakResidual c v Z t (reconstructedAux Q (fun j => graphDensity 20 (graph j)))

namespace CarrierOfferFourierReopening

def auxiliary {c S Q η κ J v Z t} (F : CarrierOfferFourierReopening c S Q η κ J v Z t) :
    ℝ → Aux := reconstructedAux Q (fun j => graphDensity 20 (F.graph j))

theorem auxiliary_regular {c S Q η κ J v Z t} (F : CarrierOfferFourierReopening c S Q η κ J v Z t) :
    ∀ θ j, ContDiff ℝ 20 (auxiliarySlot (F.auxiliary θ) j) :=
  fun θ j => reconstructedAux_graph_slot_contDiff_order Q θ F.graph j

theorem regularWeak {c S Q η κ J v Z t} (F : CarrierOfferFourierReopening c S Q η κ J v Z t) :
    CarrierOfferRegularWeakReopened c S Q κ v Z t :=
  ⟨F.auxiliary, F.auxiliary_price, F.auxiliary_regular, F.residual⟩

end CarrierOfferFourierReopening

/-- Price and solve on a single Fourier pair for the global offer. The
constant, analytic chart and eventual threshold are independent of the
phase, spatial centre, carrier, canonical offer date and restart datum. -/
theorem eventually_carrierDevelopedOffer_fourierReopen (c : Constants) {J : ℝ≥0∞} (hJ : J < ∞)
    {η ξ α κ : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α)
    (hα : 0 ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∀ᶠ S : ℝ in atTop, ∀ Q (Z : ℝ → Development) t,
      CarrierDevelopedOfferSources c Q S η J Z t univ →
      (∀ θ x, 0 < (offerDensityValues (Z θ) (t,x)).metric.det) →
      ∀ v, RestartInput S ξ v → Nonempty (CarrierOfferFourierReopening c S Q η κ J v Z t) := by
  let C := carrierReopenChart c
  let P := C.series
  let r := C.radius
  let K := C.bound
  have hr := C.radius_pos
  have hK := C.bound_finite
  have ha := C.substitution
  obtain ⟨ε,hε,hDet⟩ := affineCarrier_metric_det_margin
  filter_upwards [eventually_carrierReopen_cubicBall c 20 hK hJ hr hε hη hξ hα hgap hκ] with S hSmall
  intro Q Z t hSources hDet₀ v hv
  obtain ⟨H₀,W₀,hH,hW,hHr,hWr,hV,hW₁,hW₂,hReadV,hReadW⟩ := hSources
  let h := carrierOfferValueBudget J S η
  let w := carrierOfferRateBudget J S η
  let b := carrierRestartBudget c S ξ
  let ρ := carrierReopenRadius S κ
  let a := fun j => coordinateTaylorCoefficient (P j)
  have hh : h < ∞ := ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top
  have hw : w < ∞ := ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top
  obtain ⟨hρ,hNear,hEval,hTaylor,hCenter,hSlope⟩ := hSmall
  let q : ℝ≥0 := 1 / 2
  obtain ⟨z,hz,hzρ,hPrice,hGraph⟩ := exists_developedCarrierReopen (s := 20) (by decide)
    c (q := q) hρ.le (by norm_num [q]) hK ha hv H₀ W₀ hH hW hHr hWr hh hw hV hW₁ hW₂
    ⟨hEval,hTaylor,by simpa only [q, h, w, carrierRestartBudget, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hCenter,
      by simpa only [q, h, w, carrierRestartBudget, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using hSlope⟩
  let A := reconstructedAux Q (fun j => graphDensity 20 (z j))
  have hPrice' : auxPrice Q 20 A (weakScale S^3 * S^κ) := by
    have hle : 7 * ρ ≤ weakScale S^3 * S^κ := by
      have h₀ : 0 ≤ ρ := hρ.le
      dsimp only [ρ, carrierReopenRadius] at h₀ ⊢
      linarith
    intro j hj
    obtain ⟨f,hf,F,hF,hCost⟩ := hPrice j hj
    exact ⟨f,hf,F,hF,hCost.trans (ENNReal.ofReal_le_ofReal hle)⟩
  have hV₁ := (RestartInput_freeBudgets (s := 20) (by decide) c hv).1
  have hRead₁ (θ x) := (evalMode_changedCarrier_physical (s := 20) (by decide) c hv H₀ W₀ hH hW
    (fun i => (hV i).trans_lt hh) (fun i => (hW₁ i).trans_lt hw) hz θ x _ _
    (hReadV θ x (mem_univ x)) (hReadW θ x (mem_univ x))).1
  have hDet₁ (θ x) : 1 / 2 < (reopenedOfferValues c v (Z θ) t (A θ) x).metric.det := by
    have hD := hDet (s := 20) (z := z) (b := h + b)
      (fun i l => (hH i l).add (carrierFreeValues_measurable c v i l))
      (fun i => (modeSourceNorm_add_le 20 le_rfl _ _).trans (add_le_add (hV i) (hV₁ i)))
      hzρ hNear (hRead₁ θ x)
    simpa only [perturbValues_densityValueOffset, reopenedOfferValues, A] using hD
  have hTaylor' : normalizedProductConstant 20 * ((Fintype.card ValueIndex : ℝ≥0∞) *
      periodicValueBall (h + b) ρ) ≤ (r : ℝ≥0∞) := by
    apply le_trans _ hTaylor
    rw [mul_assoc]
    exact le_mul_of_one_le_left bot_le (by norm_num)
  refine ⟨⟨H₀,W₀,hH,hW,hHr,hWr,hV,hW₁,hW₂,
    (fun θ x => hReadV θ x (mem_univ x)), (fun θ x => hReadW θ x (mem_univ x)),
    z,hz,hzρ,a,⟨r,K,hr,hK,ha⟩,rfl,hGraph,hPrice',fun θ => ⟨hDet₁ θ,fun test hTest => ?_⟩⟩⟩
  exact carrierOffer_compact_densityDifference (by decide) (by decide) hv hK (a := a) ha
    hH hW hh hw hV hW₁ hW₂ ⟨hEval,hTaylor'⟩ hz hzρ hGraph (Z θ) t θ
    (fun x i => hReadV θ x (mem_univ x) i) (fun x i => hReadW θ x (mem_univ x) i)
    (hDet₀ θ) (fun x => (by norm_num : (0 : ℝ) < 1 / 2).trans (hDet₁ θ x)) hTest

/-- Price and solve on a single Fourier pair for the global offer. The
constant, analytic chart and eventual threshold are independent of the
phase, spatial centre, carrier, canonical offer date and restart datum. -/
theorem eventually_carrierDevelopedOffer_regularWeakReopen (c : Constants) {J : ℝ≥0∞} (hJ : J < ∞)
    {η ξ α κ : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α)
    (hα : 0 ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∀ᶠ S : ℝ in atTop, ∀ Q (Z : ℝ → Development) t,
      CarrierDevelopedOfferSources c Q S η J Z t univ →
      (∀ θ x, 0 < (offerDensityValues (Z θ) (t,x)).metric.det) →
      ∀ v, RestartInput S ξ v → CarrierOfferRegularWeakReopened c S Q κ v Z t := by
  filter_upwards [eventually_carrierDevelopedOffer_fourierReopen c hJ hη hξ hα hgap hκ]
    with S hOffer Q Z t hSources hDet v hv
  obtain ⟨F⟩ := hOffer Q Z t hSources hDet v hv
  exact F.regularWeak

/-- Attach the priced weak reopening to any whole-space first wait from
the chosen common constrained entrance, at the canonical date itself. -/
theorem eventually_carrierDevelopedOffer_weakReopen (c : Constants) {J : ℝ≥0∞} (hJ : J < ∞)
    {η ξ α κ : ℝ} (hη : η ≤ α) (hξ : ξ ≤ α)
    (hα : 0 ≤ α) (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∀ᶠ S : ℝ in atTop, ∀ Q (Z : ℝ → Development) t,
      CarrierDevelopedOfferSources c Q S η J Z t univ →
      (∀ θ x, 0 < (offerDensityValues (Z θ) (t,x)).metric.det) →
      ∀ v, RestartInput S ξ v → CarrierOfferWeakReopened c S Q κ v Z t := by
  filter_upwards [eventually_carrierDevelopedOffer_regularWeakReopen c hJ hη hξ hα hgap hκ]
    with S hSolve Q Z t hSources hDet v hv
  exact (hSolve Q Z t hSources hDet v hv).weak

theorem exists_eventually_carrierWholeSpace_globalRegularWeakReopen (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T α ξ κ : ℝ}
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hρT : ρ < T) (hα : 0 < α) (hξ : ξ ≤ α)
    (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development),
        auxPrice Q 45 a₀ (A*weakScale S^2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        ∀ (G : ℝ → Development), CarrierWholeSpaceSlab c ρ E.development G →
          ∀ t, t+1 ∈ Ioo (-ρ) ρ →
            ∀ v, RestartInput S ξ v →
              CarrierOfferRegularWeakReopened c S Q κ v (fun θ => carrierCanonicalDevelopment (G θ)) t := by
  obtain ⟨A,J,hA,hJ,hOffer⟩ :=
    exists_eventually_carrierWholeSpace_globalOfferSources c P M hB hρ hρT hα (by linarith)
  refine ⟨A,hA,?_⟩
  filter_upwards [hOffer,eventually_carrierDevelopedOffer_regularWeakReopen c hJ le_rfl hξ hα.le hgap hκ]
    with S hOffer hSolve
  intro Q hSQ hQ d hd
  obtain ⟨a₀,E,F,hPrice,hGraph,hSlab,hSources⟩ := hOffer Q hSQ hQ d hd
  refine ⟨a₀,E,F,hPrice,hGraph,hSlab,fun G hG t ht => ?_⟩
  apply hSolve Q _ t (hSources G hG t ht)
  intro θ x
  exact (hG.adm θ (t+1,x) ⟨ht,mem_univ x⟩).1.det_pos

theorem exists_eventually_carrierWholeSpace_globalWeakReopen (c : Constants)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {B ρ T α ξ κ : ℝ}
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hρT : ρ < T) (hα : 0 < α) (hξ : ξ ≤ α)
    (hgap : 3 * α < κ) (hκ : κ < 3 / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ S : ℝ in atTop,
      ∀ Q : ℝ, S ≤ Q → Q ≤ S * Real.log S ^ (1/20 : ℝ) →
      ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a₀ : ℝ → Aux) (E : CarrierEntranceSlice c Q d a₀) (F : ℝ → Development),
        auxPrice Q 45 a₀ (A*weakScale S^2) ∧ CarrierEntranceGraph Q S A a₀ ∧
        CarrierWholeSpaceSlab c ρ E.development F ∧
        ∀ (G : ℝ → Development), CarrierWholeSpaceSlab c ρ E.development G →
          ∀ t, t+1 ∈ Ioo (-ρ) ρ →
            ∀ v, RestartInput S ξ v →
              CarrierOfferWeakReopened c S Q κ v (fun θ => carrierCanonicalDevelopment (G θ)) t := by
  obtain ⟨A,hA,h⟩ :=
    exists_eventually_carrierWholeSpace_globalRegularWeakReopen c P M hB hρ hρT hα hξ hgap hκ
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with S hSolve Q hSQ hQ d hd
  obtain ⟨a₀,E,F,hPrice,hGraph,hSlab,hReopen⟩ := hSolve Q hSQ hQ d hd
  exact ⟨a₀,E,F,hPrice,hGraph,hSlab,fun G hG t ht v hv => (hReopen G hG t ht v hv).weak⟩

end QG.Scalar.Geometry.AuxiliaryPrice
