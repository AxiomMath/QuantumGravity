import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierChangedSliceReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenWeakDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSource
import QG.Canonical.CarrierLabels
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualTrace

/-! The compact first-variation identity at the actual developed offer slice. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private modeNorm_sub_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve

set_option maxRecDepth 4500
set_option maxHeartbeats 4500000

def reopenedOfferValues (c : Constants) (v : CarrierData) (Z : Development) (t : ℝ)
    (a : Aux) (x : Space3) : DensityValues :=
  ((offerDensityValues Z (t,x)).shiftBy (restartFreeValueIncrement c v x) 1).shiftBy
    (valuesOfJet (auxiliaryJetAt a x)) 1

def reopenedOfferRates (c : Constants) (v : CarrierData) (Z : Development) (t : ℝ)
    (a : Aux) (x : Space3) : DensityRates :=
  ((offerDensityRates c Z (t,x)).shiftBy (restartFreeRateIncrement c v x) 1).shiftBy
    (ratesOfJet (auxiliaryJetAt a x)) 1

private theorem evalMode_sub_of_norm {s : ℕ} {Q θ : ℝ} (x : Space3)
    {f g : ModeDensity} (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (hfN : modeSourceNorm s 1 f < ∞) (hgN : modeSourceNorm s 1 g < ∞) :
    evalMode Q (f - g) θ x = evalMode Q f θ x - evalMode Q g θ x := by
  have hh : evalMode Q ((f - g) + g) θ x = evalMode Q (f - g) θ x + evalMode Q g θ x :=
    evalMode_add Q θ x (fun l => ((hf l).sub (hg l)).aestronglyMeasurable)
      (fun l => (hg l).aestronglyMeasurable)
      ((modeNorm_sub_le s le_rfl f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hfN,hgN⟩)) hgN
  rw [sub_add_cancel] at hh
  exact eq_sub_of_add_eq hh.symm

private theorem restartFreeRates_eq_base {c : Constants} {v : CarrierData} {y : Amp}
    (hy : SmoothEnergy y)
    (h : ∀ i, position y i = v.q i 0 ∧ velocity y i = v.p i 0) (x : Space3) :
    restartFreeRateIncrement c v x = baseDensityRates c y 0 x := by
  unfold restartFreeRateIncrement baseDensityRates densityRates
  rw [Energy.metric_data, Energy.momentum_data]
  congr 1
  · funext k i j
    unfold entryD
    have hm : (fun r => spatialMetric c y 0 r i j) =
        (fun r => kr i j + c.kappa * position y (tt i j) r) := by
      funext r
      simp [spatialMetric]
    rw [hm, (h (tt i j)).1]
    have hdiff := ((Energy.position_smooth hy (tt i j)).differentiable (by decide) x)
    rw [(h (tt i j)).1] at hdiff
    simp only [partialD, fderiv_const_add, fderiv_const_mul hdiff,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  · ext i j
    simp [spatialMomentum, (h (tt i j)).2, div_eq_mul_inv, mul_comm]
  · exact congrFun (h sc).2.symm x
  · funext i
    change partialD (v.q sc 0) i x = partialD (position y sc) i x
    rw [(h sc).1]
  · funext i
    exact (congrFun (partialD_zero i) x).symm
  · funext i j
    exact (congrFun (partialD_zero i) x).symm

/-- With one pair of ADM densities on both sides, the solved Fourier
difference is the compact first variation on the changed physical slice. -/
theorem carrierOffer_compact_densityDifference {s : ℕ} (hs : 1 ≤ s) (hs₂₅ : s ≤ 25)
    {c : Constants} {Q S δ ρ : ℝ} {v : CarrierData} (hv : RestartInput S δ v)
    {r : ℝ≥0} {K : ℝ≥0∞} (hK : K < ∞)
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H₀ : ValueIndex → ModeDensity} {W₀ : RateIndex → ModeDensity} {h w : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H₀ i l)) (hW : ∀ i l, Measurable (W₀ i l))
    (hh : h < ∞) (hw : w < ∞)
    (hV : ∀ i, modeSourceNorm s 1 (H₀ i) ≤ h)
    (hW₁ : ∀ i, modeSourceNorm s 1 (W₀ i) ≤ w)
    (hW₂ : ∀ i, modeSourceNorm s 2 (W₀ i) ≤ w)
    (hSmall :
      let b := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ δ)
      let B := periodicValueBall (h + b) ρ
      ‖(auxFourierNormalization : ℂ)‖ₑ * B ≤ (r : ℝ≥0∞) ∧
      normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * B) ≤ (r : ℝ≥0∞))
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q) (hzρ : ‖z‖ ≤ ρ)
    (hGraph : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q
      (periodicResidualValue c s a (changedCarrierValues c v H₀) (changedCarrierRates c v W₀) z -
        rateValueModes c a H₀ W₀)
      (periodicResidualFlux s a (changedCarrierValues c v H₀) (changedCarrierRates c v W₀) z -
        fun i j => rateFluxModes a H₀ W₀ (j,i)) j l)
    (Z : Development) (t θ : ℝ)
    (hReadV : ∀ x i, evalMode Q (H₀ i) θ x = (densityValueOffset (offerDensityValues Z (t,x)) i : ℂ))
    (hReadW : ∀ x i, evalMode Q (W₀ i) θ x = ((offerDensityRates c Z (t,x)).entry i : ℂ))
    (hDet₀ : ∀ x, 0 < (offerDensityValues Z (t,x)).metric.det)
    (hDet₁ : ∀ x, 0 < (reopenedOfferValues c v Z t
      (reconstructedAux Q (fun j => graphDensity s (z j)) θ) x).metric.det)
    {test : Aux} (hTest : QG.ScalarModel.variation test) :
    let b := reconstructedAux Q (fun j => graphDensity s (z j)) θ
    let changeDensity (x : Space3) :=
      fderiv ℝ (densityAtJet c (reopenedOfferValues c v Z t b x) (reopenedOfferRates c v Z t b x))
        0 (auxiliaryJetAt test x) -
      fderiv ℝ (densityAtJet c (offerDensityValues Z (t,x)) (offerDensityRates c Z (t,x)))
        0 (auxiliaryJetAt test x)
    Integrable changeDensity ∧ (∫ x, changeDensity x) = 0 := by
  intro b changeDensity
  let H := changedCarrierValues c v H₀
  let W := changedCarrierRates c v W₀
  let hFree := freeCarrierConstant c * ENNReal.ofReal (weakScale S ^ 2 * S ^ δ)
  let B := periodicValueBall (h + hFree) ρ
  let C := periodicRateBall (w + hFree) ρ
  let G₁ := periodicResidualValue c s a H W z
  let G₀ := rateValueModes c a H₀ W₀
  let F₁ := periodicResidualFlux s a H W z
  let F₀ : FluxModes := fun i j => rateFluxModes a H₀ W₀ (j,i)
  obtain ⟨hEval,hTaylor⟩ := hSmall
  have hbudget := RestartInput_freeBudgets hs₂₅ c hv
  have hFreef : hFree < ∞ := ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
  have hVf : h + hFree < ∞ := ENNReal.add_lt_top.mpr ⟨hh,hFreef⟩
  have hWf : w + hFree < ∞ := ENNReal.add_lt_top.mpr ⟨hw,hFreef⟩
  have hBf : B < ∞ := ENNReal.add_lt_top.mpr
    ⟨hVf, ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hCf : C < ∞ := ENNReal.add_lt_top.mpr
    ⟨hWf, ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hH₁ (i l) : Measurable (H i l) := (hH i l).add (carrierFreeValues_measurable c v i l)
  have hWm₁ (i l) : Measurable (W i l) := (hW i l).add (carrierFreeRates_measurable c 0 v i l)
  have hVm (i) : modeSourceNorm s 1 (H i) ≤ h + hFree :=
    (modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add (hV i) (hbudget.1 i))
  have hWm {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) (i) : modeSourceNorm s p (W i) ≤ w + hFree := by
    rcases hp with rfl | rfl
    · exact (modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add (hW₁ i) (hbudget.2.1 i))
    · exact (modeSourceNorm_add_le s (by norm_num) _ _).trans (add_le_add (hW₂ i) (hbudget.2.2 i))
  have hVm' (i) : modeSourceNorm s 1 (affineCarrierValues s H z i) ≤ B :=
    (affineCarrierValues_bound z i).trans (add_le_add (hVm i) (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hzρ) _))
  have hWm' {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) (i) : modeSourceNorm s p (affineCarrierRates s W z i) ≤ C :=
    (affineCarrierRates_bound z i hp).trans (add_le_add (hWm hp i) (mul_le_mul_right
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hzρ) _))
  have hOldV : h ≤ B := (show h ≤ h + hFree from le_self_add).trans le_self_add
  have hEval₀ := (mul_le_mul_right hOldV ‖(auxFourierNormalization : ℂ)‖ₑ).trans hEval
  have hTaylor₀ := (mul_le_mul_right (mul_le_mul_right hOldV _) _).trans hTaylor
  have hCoeff (i : RateCoefficientIndex) :
      modeSourceNorm s 1 (modeTaylorSeries (a i) H₀) ≤ K * h :=
    ((ha i).1 H₀ h hH hV hh hEval₀ hTaylor₀).2.1
  have hCoeffFinite (i : RateCoefficientIndex) := (hCoeff i).trans_lt (ENNReal.mul_lt_top hK hh)
  have hOld (x : Space3) :
      (∀ j, evalMode Q (G₀ j) θ x = (valueSource c (offerDensityValues Z (t,x))
        (offerDensityRates c Z (t,x)) (offerDensityRates c Z (t,x)) j : ℂ)) ∧
      (∀ i j, evalMode Q (F₀ i j) θ x = (fluxSource c (offerDensityValues Z (t,x))
        (offerDensityRates c Z (t,x)) (j,i) : ℂ)) := by
    have hT (i : RateCoefficientIndex) :=
      ((ha i).1 H₀ h hH hV hh hEval₀ hTaylor₀).2.2 Q θ x
        (densityValueOffset (offerDensityValues Z (t,x))) (hReadV x)
    constructor
    · intro j
      exact evalMode_rateValueModes c a j Q θ x
        (densityValueOffset (offerDensityValues Z (t,x))) (offerDensityRates c Z (t,x)) hH hW
        (fun i k => hCoeffFinite (.inr (j,i,k))) (fun i => (hW₁ i).trans_lt hw)
        (fun i k => by simpa only [rateCoefficient, map_zero, perturbValues_zero,
          perturbValues_densityValueOffset] using hT (.inr (j,i,k))) (hReadW x) |>.trans
        (by rw [perturbValues_densityValueOffset])
    · intro i j
      exact evalMode_rateFluxModes c a (j,i) Q θ x
        (densityValueOffset (offerDensityValues Z (t,x))) (offerDensityRates c Z (t,x)) hH hW
        (fun m n => hCoeffFinite (.inl (m,n))) (fun i => (hW₁ i).trans_lt hw)
        (fun m n => by
          simpa only [rateCoefficient, map_zero, perturbValues_zero, sub_self,
            Complex.ofReal_zero, zero_add, perturbValues_densityValueOffset] using hT (.inl (m,n)))
        (hReadW x) |>.trans (by rw [perturbValues_densityValueOffset])
  have hNew (x : Space3) :
      (∀ j, evalMode Q (G₁ j) θ x = (valueSource c (reopenedOfferValues c v Z t b x)
        (reopenedOfferRates c v Z t b x) (reopenedOfferRates c v Z t b x) j : ℂ)) ∧
      (∀ i j, evalMode Q (F₁ i j) θ x = (fluxSource c (reopenedOfferValues c v Z t b x)
        (reopenedOfferRates c v Z t b x) (j,i) : ℂ)) := by
    obtain ⟨hRead₁,hRate₁⟩ := evalMode_changedCarrier_physical hs c hv H₀ W₀ hH hW
      (fun i => (hV i).trans_lt hh) (fun i => (hW₁ i).trans_lt hw) hz θ x _ _ (hReadV x) (hReadW x)
    have hNew := evalMode_periodicResidual_of_rateTraces c hK ha
      hH₁ hWm₁ hVf hWf hVm (hWm (Or.inl rfl)) hEval hTaylor hzρ θ x hRead₁ hRate₁
    simpa only [perturbValues_densityValueOffset, G₁, F₁, b, reopenedOfferValues, reopenedOfferRates]
      using hNew
  have measV := affineCarrierValues_measurable (s := s) hH₁ z
  have measW := affineCarrierRates_measurable (s := s) hWm₁ z
  have measG₁ := rateValueModes_measurable c a measV measW
  have measG₀ := rateValueModes_measurable c a hH hW
  have measF₁ (i j l) : Measurable (F₁ i j l) := rateFluxModes_measurable a measV measW (j,i) l
  have measF₀ (i j l) : Measurable (F₀ i j l) := rateFluxModes_measurable a hH hW (j,i) l
  have hbud₁ := rateResidualBudgets c ha measV measW hVm' hBf hEval hTaylor
    (hWm' (Or.inl rfl)) (hWm' (Or.inr rfl))
  have hbud₀ := rateResidualBudgets c ha hH hW hV hh hEval₀ hTaylor₀ hW₁ hW₂
  have valueFinite {V : ValueIndex → ModeDensity} {D : RateIndex → ModeDensity} {J L : ℝ≥0∞}
      (hVm : ∀ i l, Measurable (V i l)) (hDm : ∀ i l, Measurable (D i l))
      (hJ : J < ∞) (hL : L < ∞)
      (hCo : ∀ i, modeSourceNorm s 1 (modeTaylorSeries (a i) V) ≤ J)
      (hR : ∀ i, modeSourceNorm s 1 (D i) ≤ L) (j : AuxiliarySlot) :
      modeSourceNorm s 1 (rateValueModes c a V D j) < ∞ := by
    apply (rateValueModes_bound le_rfl (normalizedModeYoung_L1 s) (normalizedModeYoung_L1 s)
      c a j hVm hDm (fun i k => hCo (.inr (j,i,k))) hR hR).trans_lt
    have hn : normalizedProductConstant s < ∞ := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
    exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun k _ =>
      ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨by simp,ENNReal.mul_lt_top hn hJ⟩)
        (ENNReal.mul_lt_top hn (ENNReal.mul_lt_top hL hL))
  have hG₁ := valueFinite measV measW (ENNReal.mul_lt_top hK hBf) hCf
    (fun i => ((ha i).1 _ B measV hVm' hBf hEval hTaylor).2.1) (hWm' (Or.inl rfl))
  have hG₀ := valueFinite hH hW (ENNReal.mul_lt_top hK hh) hw hCoeff hW₁
  let p₁ := fluxResidualConstant s * (K * B * C)
  let p₀ := fluxResidualConstant s * (K * h * w)
  have hp₁ : p₁ < ∞ := ENNReal.mul_lt_top (fluxResidualConstant_lt_top s)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hBf) hCf)
  have hp₀ : p₀ < ∞ := ENNReal.mul_lt_top (fluxResidualConstant_lt_top s)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hh) hw)
  have hF₁ (i j) : modeSourceNorm s 1 (F₁ i j) ≤ p₁ :=
    (modeSourceNorm_fluxMode_le measF₁ i j).trans hbud₁.2.2.2.1
  have hF₀ (i j) : modeSourceNorm s 1 (F₀ i j) ≤ p₀ :=
    (modeSourceNorm_fluxMode_le measF₀ i j).trans hbud₀.2.2.2.1
  have hF (i j l) : Measurable ((F₁ - F₀) i j l) := (measF₁ i j l).sub (measF₀ i j l)
  have hMass : modeSourceNorm s 1 (fluxSourceMass (F₁ - F₀)) < ∞ :=
    (modeSourceNorm_fluxSourceMass_le le_rfl (fun i j l => (hF i j l).aestronglyMeasurable)
      (fun i j => (modeNorm_sub_le s le_rfl _ _).trans (add_le_add (hF₁ i j) (hF₀ i j)))).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hp₁,hp₀⟩))
  obtain ⟨label,hy,hyRead⟩ := QG.Canonical.CarrierLabels.lowEnergy c hv
  let y := energyData c label
  have hqTT := physicalTT (fun i => (v.regular i).1) hv.1.1 0
  have hpTT := physicalTT (fun i => (v.regular i).2) hv.1.2.1 0
  have hqEq (i) : alongCarrier 0 0 (v.q i) = position y i := by
    funext x
    simpa only [alongCarrier, zero_mul, add_zero] using congrFun (hyRead i 0).1.symm x
  have hpEq (i) : alongCarrier 0 0 (v.p i) = velocity y i := by
    funext x
    simpa only [alongCarrier, zero_mul, add_zero] using congrFun (hyRead i 0).2.symm x
  have hqTrace : (∑ i, position y (tt i i)) = 0 := by
    simpa only [hqEq] using hqTT.2.1
  have hqDiv (j x) : ∑ i, partialD (position y (tt i j)) i x = 0 := by
    simpa only [hqEq, Finset.sum_apply, Pi.zero_apply] using congrFun (hqTT.2.2 j) x
  have hpTrace (x) : ∑ i, velocity y (tt i i) x = 0 := by
    simpa only [hpEq, Finset.sum_apply, Pi.zero_apply] using congrFun hpTT.2.1 x
  have hpDiv (j x) : ∑ i, partialD (velocity y (tt i j)) i x = 0 := by
    simpa only [hpEq, Finset.sum_apply, Pi.zero_apply] using congrFun (hpTT.2.2 j) x
  have hqTraceD (k x) : ∑ i, partialD (position y (tt i i)) k x = 0 := by
    have hd (i : Axis) : DifferentiableAt ℝ (position y (tt i i)) x :=
      (Energy.position_smooth hy (tt i i)).differentiable (by decide) x
    simp only [partialD]
    rw [← sum_apply, ← fderiv_sum (fun i _ => hd i), hqTrace, fderiv_zero]
    rfl
  dsimp only [changeDensity]
  refine carrierReopen_compact_densityDifference (θ := θ) hs hz hGraph hF hMass
    (fun x => offerDensityValues Z (t,x)) (reopenedOfferValues c v Z t b)
    (fun x => offerDensityRates c Z (t,x)) (reopenedOfferRates c v Z t b)
    hDet₀ hDet₁ hy hqTraceD hqDiv hpTrace hpDiv (fun x => ?_) (fun j x => ?_)
    (fun i j x => ?_) hTest
  · unfold reopenedOfferRates
    rw [restartFreeRates_eq_base hy (fun i => hyRead i 0)]
  · change (evalMode Q (G₁ j - G₀ j) θ x).re = _
    rw [evalMode_sub_of_norm (Q := Q) (θ := θ) (f := G₁ j) (g := G₀ j) x (measG₁ j) (measG₀ j) (hG₁ j) (hG₀ j),
      (hNew x).1, (hOld x).1, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  · change (evalMode Q (F₁ i j - F₀ i j) θ x).re = _
    rw [evalMode_sub_of_norm (Q := Q) (θ := θ) (f := F₁ i j) (g := F₀ i j) x (measF₁ i j) (measF₀ i j) ((hF₁ i j).trans_lt hp₁)
      ((hF₀ i j).trans_lt hp₀), (hNew x).2, (hOld x).2,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]

end QG.Scalar.Geometry.AuxiliaryPrice
