import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierExtension

/-! Both localized and affine evolutions use the same constrained first jet. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 3000000

/-- Fourier inputs and the corresponding physical entrance. The bounds
use the original phase counting and spatial Lebesgue measures. -/
structure CarrierStationaryInput (c : Constants) (B L S Q : ℝ)
    (K C M : ℝ≥0∞) (u : CarrierData) where
  graph : AuxiliarySlot → ModeGraph Q
  values : ReducedComponent → ModeDensity
  rates : ReducedRate → ModeDensity
  slice : CarrierEntranceSlice c Q u (reconstructedAux Q (fun j => graphDensity 45 (graph j)))
  real : graph ∈ RealAuxiliaryModeGraph 45 Q
  norm : ‖graph‖ ≤ L * weakScale S ^ 2
  price : auxPrice Q 45 (reconstructedAux Q (fun j => graphDensity 45 (graph j)))
    (7 * (L * weakScale S ^ 2))
  envelope : ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph 45 x (graph j))
  value_measurable : ∀ j l, Measurable (values j l)
  rate_measurable : ∀ k l, Measurable (rates k l)
  value_real : ∀ j, ModeConjugateSymmetric (values j)
  rate_real : ∀ k, ModeConjugateSymmetric (rates k)
  value_price : ∀ j, modeSourceNorm 45 1 (values j) ≤ K *
    ((freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
      affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2))
  rate_price : ∀ k p, p = 1 ∨ p = 2 → modeSourceNorm 45 p (rates k) ≤ C *
    (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
      affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))
  rate_sobolev : ∀ k, MemLp (cylinderWeightedMode 22 (rates k)) 2 phaseFrequencyMeasure
  value_high : ∀ j m, modeSourceNorm m 1 (values j) < ⊤
  rate_high : ∀ j m, modeSourceNorm m 2 (rates (0,j)) < ⊤
  rate_slow : ∀ j p, p = 1 ∨ p = 2 →
    CarrierSlowBound Q p (rates (0,j)) (M * initialCarrierSlowPrice c B L S)
  spatial : ∀ i j l, rates (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (values j) l
  jet : slice.AgreesOn values rates Set.univ

structure CarrierStationaryWindow (c : Constants) (B : ℝ) where
  radius : ℝ
  valueBudget : ℝ≥0∞
  rateBudget : ℝ≥0∞
  slowBudget : ℝ≥0∞
  radius_pos : 0 < radius
  value_finite : valueBudget < ⊤
  rate_finite : rateBudget < ⊤
  slow_finite : slowBudget < ⊤
  eventual : ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
    Nonempty (CarrierStationaryInput c B radius S Q valueBudget rateBudget slowBudget u)

/-- Fix the constants and the stationary supply before both cutoff constructions. -/
def carrierStationaryWindow (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    CarrierStationaryWindow c B := Classical.choice (by
  obtain ⟨L,hL,K,C,M,hK,hC,hM,hInput⟩ :=
    exists_initialCarrierReducedCauchy_stationary_with_envelopeOrbit c B hB
  refine ⟨⟨L,K,C,M,hL,hK,hC,hM,?_⟩⟩
  filter_upwards [hInput] with S hS
  intro Q u hu
  obtain ⟨z,hReal,hNorm,hPrice,hOrbit,V,G,hV,hG,hVr,hGr,hVn,hGn,hSob,
    hVh,hGh,hSlow,hSpatial,hFields⟩ := hS Q u hu
  choose y Z hZ hStationary hData hReadV hReadG using hFields
  exact ⟨⟨z,V,G,⟨y,Z,hZ,hStationary,hData⟩,hReal,hNorm,hPrice,hOrbit,hV,hG,hVr,hGr,
    hVn,hGn,hSob,hVh,hGh,hSlow,hSpatial,
    fun θ => ⟨fun j x _ => hReadV θ j x,fun k x _ => hReadG θ k x⟩⟩⟩)

/-- Access the same constrained Fourier input at an admitted parameter. -/
def CarrierStationaryWindow.chooseInput {c : Constants} {B S Q : ℝ} {u : CarrierData}
    (W : CarrierStationaryWindow c B)
    (h : Nonempty (CarrierStationaryInput c B W.radius S Q W.valueBudget W.rateBudget W.slowBudget u)) :
    CarrierStationaryInput c B W.radius S Q W.valueBudget W.rateBudget W.slowBudget u :=
  Classical.choice h

/-- The common physical key is defined at all parameters to let the two
eventual theorems refer to it on their common admissible scales. -/
def selectedCarrierEntrance {c : Constants} {B S Q : ℝ}
    (W : CarrierStationaryWindow c B) (u : CarrierData) : Option ((ℝ → Aux) × (ℝ → Development)) := by
  classical
  exact if h : Nonempty (CarrierStationaryInput c B W.radius S Q W.valueBudget W.rateBudget W.slowBudget u) then
    let Z := W.chooseInput h
    some (reconstructedAux Q (fun j => graphDensity 45 (Z.graph j)), Z.slice.development)
  else none

/-- The actual auxiliary and physical first jet are fixed by one key. -/
theorem CarrierStationaryWindow.selected_eq {c : Constants} {B S Q : ℝ} {u : CarrierData}
    (W : CarrierStationaryWindow c B)
    (h : Nonempty (CarrierStationaryInput c B W.radius S Q W.valueBudget W.rateBudget W.slowBudget u)) :
    let Z := W.chooseInput h
    selectedCarrierEntrance (S := S) (Q := Q) W u =
      some (reconstructedAux Q (fun j => graphDensity 45 (Z.graph j)), Z.slice.development) := by
  classical
  unfold selectedCarrierEntrance
  rw [dite_eq_left h]

end QG.Scalar.Geometry.AuxiliaryPrice
