import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanFourierRows

/-! Pointwise increments of the literal reopening in the ADM coordinates. -/

noncomputable section
open Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

open private valueOffset_shift from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhysicalCoordinates
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private angularModeDerivative_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanFourierRows
open private evalMode_change_carrier from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

private theorem abs_of_evalMode {Q θ : ℝ} {x : Space3} {s : ℕ} {F : ModeDensity}
    {r : ℝ} {L : ℝ≥0∞} (hm : ∀ l, Measurable (F l)) (hF : modeSourceNorm s 1 F ≤ L)
    (hL : L < ∞) (hRead : evalMode Q F θ x = (r : ℂ)) :
    |r| ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * L).toReal := by
  have h := (evalMode_enorm_le (s := s) Q θ x (fun l => (hm l).aestronglyMeasurable)).trans
    (mul_le_mul_right hF _)
  rw [hRead, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top hL).ne h

private theorem reopenedOffer_adm_increment_readouts {s : ℕ} (hs : 1 ≤ s) (hs25 : s ≤ 25)
    (c : Constants) {S Q ξ : ℝ} {v : CarrierData} (hv : RestartInput S ξ v)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    (Z : Development) (t θ : ℝ) (x : Space3) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) θ
    (∀ i, evalMode Q (affineCarrierValues s (carrierFreeValues c v) z i) θ x =
      Complex.ofReal (densityValueOffset (reopenedOfferValues c v Z t a x) i -
        densityValueOffset (offerDensityValues Z (t,x)) i)) ∧
    ∀ i, evalMode Q (affineCarrierRates s (carrierFreeRates c 0 v) z i) θ x =
      Complex.ofReal ((reopenedOfferRates c v Z t a x).entry i - (offerDensityRates c Z (t,x)).entry i) := by
  intro a
  let b := carrierRestartBudget c S ξ
  obtain ⟨hFreeV,hFreeR⟩ := RestartInput_freeModes_physical c hv Q θ x
  obtain ⟨hV,hR,_⟩ := RestartInput_freeBudgets hs25 c hv
  have hb : b < ∞ := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  let V := flatValues.shiftBy (restartFreeValueIncrement c v x) 1
  have hVRead (i : ValueIndex) :
      evalMode Q (carrierFreeValues c v i) θ x = (densityValueOffset V i : ℂ) := by
    rw [hFreeV]
    rcases i with ⟨j,k⟩ | ⟨⟩ | j
    · simp [V, flatValues, DensityValues.shiftBy, restartFreeValueIncrement, densityValueOffset,
        Matrix.one_apply, kr]
    · simp [V, flatValues, DensityValues.shiftBy, restartFreeValueIncrement, densityValueOffset]
    · simp [V, flatValues, DensityValues.shiftBy, restartFreeValueIncrement, densityValueOffset]
  have hRRead (i : RateIndex) :
      evalMode Q (carrierFreeRates c 0 v i) θ x = ((restartFreeRateIncrement c v x).entry i : ℂ) := by
    rw [hFreeR]
    rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> rfl
  constructor
  · intro i
    have hVA := evalMode_affineCarrierValues_physical hs hz θ x i
      (carrierFreeValues_measurable c v i) ((hV i).trans_lt hb) (hVRead i)
    have hVOffset :
        densityValueOffset (V.shiftBy (valuesOfJet (auxiliaryJetAt a x)) 1) i =
        densityValueOffset (reopenedOfferValues c v Z t a x) i -
          densityValueOffset (offerDensityValues Z (t,x)) i := by
      rw [reopenedOfferValues, valueOffset_shift, valueOffset_shift]
      rcases i with ⟨j,k⟩ | ⟨⟩ | j <;>
        simp only [V, flatValues, DensityValues.shiftBy, densityValueOffset,
          Matrix.one_apply, kr, Matrix.add_apply, one_smul, Pi.zero_apply] <;> ring
    change evalMode Q (affineCarrierValues s (carrierFreeValues c v) z i) θ x =
      (densityValueOffset (V.shiftBy (valuesOfJet (auxiliaryJetAt a x)) 1) i : ℂ) at hVA
    simpa only [hVOffset] using hVA
  · intro i
    have hRA := evalMode_affineCarrierRates_physical hs hz θ x i
      (carrierFreeRates_measurable c 0 v i) ((hR i).trans_lt hb) (hRRead i)
    have hREntry :
        ((restartFreeRateIncrement c v x).shiftBy (ratesOfJet (auxiliaryJetAt a x)) 1).entry i =
        (reopenedOfferRates c v Z t a x).entry i - (offerDensityRates c Z (t,x)).entry i := by
      simp only [reopenedOfferRates, DensityRates.entry_shiftBy, one_mul]
      ring
    change evalMode Q (affineCarrierRates s (carrierFreeRates c 0 v) z i) θ x =
      (((restartFreeRateIncrement c v x).shiftBy (ratesOfJet (auxiliaryJetAt a x)) 1).entry i : ℂ) at hRA
    simpa only [hREntry] using hRA

/-- Only the free restart and solved auxiliary graph contribute to the
pointwise increments. Their weighted L¹ prices use counting in phase
frequency and Lebesgue measure in spatial frequency. -/
theorem reopenedOffer_pointwise_adm_increments {s : ℕ} (hs : 1 ≤ s) (hs25 : s ≤ 25)
    (c : Constants) {S Q ξ : ℝ} {v : CarrierData} (hv : RestartInput S ξ v)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    (Z : Development) (t θ : ℝ) (x : Space3) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) θ
    let b := carrierRestartBudget c S ξ
    (∀ i, |densityValueOffset (reopenedOfferValues c v Z t a x) i -
        densityValueOffset (offerDensityValues Z (t,x)) i| ≤
        (‖(auxFourierNormalization : ℂ)‖ₑ * (b + affineValueConstant * ‖z‖ₑ)).toReal) ∧
    (∀ i, |(reopenedOfferRates c v Z t a x).entry i - (offerDensityRates c Z (t,x)).entry i| ≤
        (‖(auxFourierNormalization : ℂ)‖ₑ * (b + affineRateConstant * ‖z‖ₑ)).toReal) := by
  intro a b
  have hb : b < ∞ := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  obtain ⟨hV,hR,_⟩ := RestartInput_freeBudgets hs25 c hv
  have hValue (i : ValueIndex) := (affineCarrierValues_bound z i).trans (add_le_add (hV i) le_rfl)
  have hRate (i : RateIndex) := (affineCarrierRates_bound z i (Or.inl rfl)).trans (add_le_add (hR i) le_rfl)
  obtain ⟨hReadV,hReadR⟩ := reopenedOffer_adm_increment_readouts hs hs25 c hv hz Z t θ x
  exact ⟨fun i => abs_of_evalMode (affineCarrierValues_measurable (carrierFreeValues_measurable c v) z i)
      (hValue i) (ENNReal.add_lt_top.mpr ⟨hb,ENNReal.mul_lt_top affineValueConstant_lt_top enorm_lt_top⟩)
      (hReadV i),
    fun i => abs_of_evalMode (affineCarrierRates_measurable (carrierFreeRates_measurable c 0 v) z i)
      (hRate i) (ENNReal.add_lt_top.mpr ⟨hb,ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top⟩)
      (hReadR i)⟩

private theorem hasDerivAt_evalMode_re_le {s : ℕ} (hs : 1 ≤ s) {Q θ : ℝ} {x : Space3}
    {f : ModeDensity} {L : ℝ≥0∞} (hMeas : ∀ l, Measurable (f l))
    (hBound : modeSourceNorm s 1 f ≤ L) (hL : L < ∞) :
    ∃ D : ℝ, HasDerivAt (fun φ => (evalMode Q f φ x).re) D θ ∧
      |D| ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * L).toReal := by
  have hOne := (modeSourceNorm_order_mono hs 1 f).trans hBound
  have hD := (hasDerivAt_evalMode_angular_re hMeas (hOne.trans_lt hL) (θ + Q*x 2) x).comp θ
    ((hasDerivAt_id θ).add_const (Q*x 2))
  have hEval (φ : ℝ) : evalMode 0 f (φ + Q*x 2) x = evalMode Q f φ x := by
    simpa only [zero_mul, sub_zero] using evalMode_change_carrier 0 Q φ x f
  let D := evalMode 0 (angularModeDerivative f) (θ + Q*x 2) x
  refine ⟨D.re,?_,?_⟩
  · simpa only [D, Function.comp_def, hEval, mul_one, id_eq] using hD
  · have hN := (evalMode_enorm_le (s := 0) 0 (θ + Q*x 2) x
        (fun l => (angularModeDerivative_measurable hMeas l).aestronglyMeasurable)).trans
      (mul_le_mul_right ((modeSourceNorm_angularModeDerivative_le hMeas).trans hOne) _)
    have hPrice := ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top hL).ne hN
    exact (Complex.abs_re_le_norm D).trans (by simpa only [D,toReal_enorm] using hPrice)

/-- One angular derivative of each literal ADM increment has the same
pointwise budget as its value. -/
theorem reopenedOffer_angular_adm_increments {s : ℕ} (hs : 1 ≤ s) (hs25 : s ≤ 25)
    (c : Constants) {S Q ξ : ℝ} {v : CarrierData} (hv : RestartInput S ξ v)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    (Z : ℝ → Development) (t θ : ℝ) (x : Space3) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j))
    let b := carrierRestartBudget c S ξ
    (∀ i, ∃ D : ℝ, HasDerivAt (fun φ =>
        densityValueOffset (reopenedOfferValues c v (Z φ) t (a φ) x) i -
          densityValueOffset (offerDensityValues (Z φ) (t,x)) i) D θ ∧
        |D| ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * (b + affineValueConstant * ‖z‖ₑ)).toReal) ∧
    ∀ i, ∃ D : ℝ, HasDerivAt (fun φ =>
        (reopenedOfferRates c v (Z φ) t (a φ) x).entry i -
          (offerDensityRates c (Z φ) (t,x)).entry i) D θ ∧
        |D| ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * (b + affineRateConstant * ‖z‖ₑ)).toReal := by
  intro a b
  have hb : b < ∞ := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  obtain ⟨hV,hR,_⟩ := RestartInput_freeBudgets hs25 c hv
  have hValue (i : ValueIndex) := (affineCarrierValues_bound z i).trans (add_le_add (hV i) le_rfl)
  have hRate (i : RateIndex) := (affineCarrierRates_bound z i (Or.inl rfl)).trans (add_le_add (hR i) le_rfl)
  have hRead (φ : ℝ) := reopenedOffer_adm_increment_readouts hs hs25 c hv hz (Z φ) t φ x
  constructor
  · intro i
    obtain ⟨D,hD,hPrice⟩ := hasDerivAt_evalMode_re_le (Q := Q) (θ := θ) (x := x) hs
      (affineCarrierValues_measurable (carrierFreeValues_measurable c v) z i) (hValue i)
      (ENNReal.add_lt_top.mpr ⟨hb,ENNReal.mul_lt_top affineValueConstant_lt_top enorm_lt_top⟩)
    have hEq := funext fun φ => congrArg Complex.re ((hRead φ).1 i)
    exact ⟨D, by simpa only [hEq, Complex.ofReal_re] using hD, hPrice⟩
  · intro i
    obtain ⟨D,hD,hPrice⟩ := hasDerivAt_evalMode_re_le (Q := Q) (θ := θ) (x := x) hs
      (affineCarrierRates_measurable (carrierFreeRates_measurable c 0 v) z i) (hRate i)
      (ENNReal.add_lt_top.mpr ⟨hb,ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top⟩)
    have hEq := funext fun φ => congrArg Complex.re ((hRead φ).2 i)
    exact ⟨D, by simpa only [hEq, Complex.ofReal_re] using hD, hPrice⟩

/-- The ratio of each increment bound to the weak scale tends to zero
under the stated free-data and graph-radius exponents. -/
theorem eventually_reopenedOffer_pointwise_adm_increments (c : Constants)
    {ξ κ ε : ℝ} (hξ : ξ < 1/2) (hκ : κ < 1) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop,
      ∀ {Q t θ : ℝ} {v : CarrierData} (_hv : RestartInput S ξ v)
        {z : AuxiliaryModeGraph Q} (_hz : z ∈ RealAuxiliaryModeGraph 20 Q)
        (_hzρ : ‖z‖ ≤ carrierReopenRadius S κ) (Z : Development) (x : Space3),
        let a := reconstructedAux Q (fun j => graphDensity 20 (z j)) θ
        (∀ i, |densityValueOffset (reopenedOfferValues c v Z t a x) i -
          densityValueOffset (offerDensityValues Z (t,x)) i| ≤ ε * weakScale S) ∧
        (∀ i, |(reopenedOfferRates c v Z t a x).entry i - (offerDensityRates c Z (t,x)).entry i| ≤
          ε * weakScale S) := by
  let N := ‖(auxFourierNormalization : ℂ)‖
  let F := (freeCarrierConstant c).toReal
  let A := (max affineValueConstant affineRateConstant).toReal
  have hA (D : ℝ≥0∞) (hD : D ≤ max affineValueConstant affineRateConstant) : D.toReal ≤ A :=
    ENNReal.toReal_mono (max_lt affineValueConstant_lt_top affineRateConstant_lt_top).ne hD
  have hT : Tendsto (fun S : ℝ =>
      N * (F * (S ^ ξ * weakScale S) + A * (S ^ κ * weakScale S ^ 2 / 14))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div, add_zero] using
      (((tendsto_weakScale_power hξ).const_mul F).add
        (((tendsto_carrierOffer_quadratic hκ).div_const 14).const_mul A)).const_mul N
  filter_upwards [eventually_ge_atTop (1 : ℝ),hT.eventually_le_const hε] with S hS hSmall
  intro Q t θ v hv z hz hzρ Z x a
  have hμ := weakScale_nonneg hS
  have hP : 0 ≤ weakScale S ^ 2 * S ^ ξ :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hS) _)
  have hScale (D : ℝ≥0∞) (hD : D < ∞)
      (hDA : D ≤ max affineValueConstant affineRateConstant) :
      (‖(auxFourierNormalization : ℂ)‖ₑ * (carrierRestartBudget c S ξ + D * ‖z‖ₑ)).toReal ≤
        ε * weakScale S := by
    rw [carrierRestartBudget, ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top).ne
      (ENNReal.mul_lt_top hD (enorm_lt_top (x := z))).ne]
    simp only [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal hP]
    change N * (F * (weakScale S ^ 2 * S ^ ξ) + D.toReal * ‖z‖) ≤ _
    calc
      _ ≤ N * (F * (weakScale S ^ 2 * S ^ ξ) + A * carrierReopenRadius S κ) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul (hA D hDA) hzρ (norm_nonneg _) ENNReal.toReal_nonneg)) (norm_nonneg _)
      _ = N * (F * (S ^ ξ * weakScale S) + A * (S ^ κ * weakScale S ^ 2 / 14)) * weakScale S := by
        unfold carrierReopenRadius
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hμ
  obtain ⟨hV,hR⟩ := reopenedOffer_pointwise_adm_increments (s := 20) (by decide) (by decide) c hv hz Z t θ x
  exact ⟨fun i => (hV i).trans (hScale _ affineValueConstant_lt_top (le_max_left _ _)),
    fun i => (hR i).trans (hScale _ affineRateConstant_lt_top (le_max_right _ _))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
