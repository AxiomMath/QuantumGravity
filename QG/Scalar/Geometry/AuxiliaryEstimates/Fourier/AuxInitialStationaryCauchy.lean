import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationaryAction
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeCauchyValues

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

open private carrierField_smooth partialD_slice_eq rate_eq_modulated from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

/-- The same priced reduced Cauchy data and harmonic first jet now carry
the complete zero-source stationary certificate at every phase. -/
theorem exists_initialCarrierReducedCauchy_stationary_with_envelopeOrbit (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ K C Cslow : ℝ≥0∞, K < ⊤ ∧ C < ⊤ ∧ Cslow < ⊤ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph 45 x (z j)) ∧
        ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
          (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
          (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
          (∀ j, modeSourceNorm 45 1 (V j) ≤ K *
            ((freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
              affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
          (∀ k p, p = 1 ∨ p = 2 → modeSourceNorm 45 p (G k) ≤ C *
            (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
              affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
          (∀ k, MemLp (cylinderWeightedMode 22 (G k)) 2 phaseFrequencyMeasure) ∧
          (∀ j m, modeSourceNorm m 1 (V j) < ⊤) ∧
          (∀ j m, modeSourceNorm m 2 (G (0,j)) < ⊤) ∧
          (∀ j p, p = 1 ∨ p = 2 → CarrierSlowBound Q p (G (0,j)) (Cslow * initialCarrierSlowPrice c B L S)) ∧
          (∀ i j l, G (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (V j) l) ∧
          ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a t) y Z ∧ Energy.Stationary c y 0 (a t) ∧
            (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
            (∀ j x, evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
            (∀ (k : ReducedRate) x, evalMode Q (G k) t x =
              (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) := by
  obtain ⟨L, hL, hZ⟩ := exists_initialCarrierFourierADM_stationary_with_envelopeOrbit
    (s := 45) (by decide) (by decide) c B hB
  obtain ⟨K, hK, hV⟩ := eventually_carrierReducedValues_with_envelopeMoments c B L
  obtain ⟨C, hC, hG⟩ := eventually_carrierReducedRates c B L
  obtain ⟨Cslow, hCslow, hSlow⟩ := eventually_carrierReducedVelocitySlowBound c B L
  have hHigh := eventually_carrierReducedVelocity_with_envelopeMoments c B L
  refine ⟨L, hL, K, C, Cslow, hK, hC, hCslow, ?_⟩
  filter_upwards [hZ, hV, hG, hSlow, hHigh] with S hZS hVS hGS hSlowS hHighS
  intro Q u hu
  obtain ⟨z, hReal, hnorm, hprice, hOrbit, ht⟩ := hZS Q u hu
  obtain ⟨V, hVmeas, hVreal, hVnorm, hVhigh, hVread⟩ := hVS Q u hu z hReal hnorm hOrbit
  obtain ⟨G, hGmeas, hGnorm, hGSob, hGread⟩ := hGS Q u hu z hReal hnorm
  let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
  have hPhase (t : ℝ) : ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a t) y Z ∧ Energy.Stationary c y 0 (a t) ∧
      (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
      (∀ j x, evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
      (∀ (k : ReducedRate) x, evalMode Q (G k) t x =
        (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) := by
    obtain ⟨y, hy, hRead, hdet, hStationary⟩ := ht t
    have hm (x : Space3) : 1 / 2 < (baseDensityValues c y (a t) x).metric.det ∧
        (spatialMetric c y (a t) x).PosDef ∧ 0 < 1 + (a t).2.1 x ∧
        (spatialBlock (liftMetric c y (a t) x + (0 : Space3 → Tensor) x)).PosDef ∧
        (liftMetric c y (a t) x + (0 : Space3 → Tensor) x).det < 0 :=
      ⟨hdet x, hStationary.margins x⟩
    have hReg (f : Function3) (hf : f ∈ auxFields (a t)) :
        ContDiff ℝ 45 f ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
        (∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume :=
      let h := hStationary.regular f hf
      ⟨h.1 45, h.2.1, h.2.2, hStationary.dirichlet f hf⟩
    obtain ⟨Z, hz, hg, hSym, hSmooth, hScalar, _, _, hMetricJet, hTimeScalar⟩ :=
      exists_harmonicCauchyExtension_with_metricJet (n := 44) (by decide) c y (a t) (-1) hy
        (fun f hf => (hReg f hf).1) (fun x => ⟨(hm x).2.1, (hm x).2.2.1⟩)
    refine ⟨y, Z, ⟨hy, hz, hStationary.critical, hReg, hm, hStationary.defined, hg, hSym, hSmooth, hScalar⟩, hStationary, hRead, ?_, ?_⟩
    · rintro (⟨i,j⟩ | ⟨⟩) x
      · exact ((hVread t y hy hRead x).1 i j).trans
          (congrArg Complex.ofReal (congrArg (fun H : Tensor => H i j - flat4 i j) (hz x).1.symm))
      · exact (hVread t y hy hRead x).2.trans (congrArg Complex.ofReal (hz x).2.1.symm)
    · rintro ⟨k, ⟨i,j⟩ | ⟨⟩⟩ x
      · rw [(hGread t y hy hRead x).1 k i j, ← hMetricJet x k i j]
        simp only [carrierField, Sum.elim_inl, d4, fderiv_sub_const]
      · rw [(hGread t y hy hRead x).2 k]
        congr 1
        induction k using Fin.cases with
        | zero => exact (hTimeScalar x).symm
        | succ i =>
          change partialD (position y sc) i x = d4 Z.2 i.succ (-1,x)
          rw [← partialD_slice_eq (hScalar.differentiable (by decide) _) i]
          exact congrArg (fun f => partialD f i x) (funext fun r => (hz r).2.1.symm)
  have hVfinite (j : ReducedComponent) := (hVnorm j).trans_lt
    (ENNReal.mul_lt_top hK (initialValueBudget_lt_top c B L S))
  have hGfinite (k : ReducedRate) := (hGnorm k 1 (Or.inl rfl)).trans_lt
    (ENNReal.mul_lt_top hC (initialRateBudget_lt_top c B L S))
  have hGslow := hSlowS Q u hu z hReal hnorm G (fun j => hGmeas (0,j)) (fun j => hGfinite (0,j))
    (fun t y hy ht x => ⟨fun i j => (hGread t y hy ht x).1 0 i j, (hGread t y hy ht x).2 0⟩)
  have hGhigh := hHighS Q u hu z hReal hnorm hOrbit G (fun j => hGmeas (0,j))
    (fun j => hGfinite (0,j))
    (fun t y hy ht x => ⟨fun i j => (hGread t y hy ht x).1 0 i j, (hGread t y hy ht x).2 0⟩)
  refine ⟨z, hReal, hnorm, hprice, hOrbit, V, G, hVmeas, hGmeas, hVreal, ?_, hVnorm, hGnorm,
    hGSob, hVhigh, hGhigh, hGslow, ?_, hPhase⟩
  · intro k
    refine modeConjugateSymmetric_of_real_evalMode Q (hGmeas k) (hGfinite k) fun t x => ?_
    obtain ⟨_, _, _, _, _, _, hRead⟩ := hPhase t
    rw [hRead k x, Complex.star_def, Complex.conj_ofReal]
  · intro i j
    refine rate_eq_modulated i (hVmeas j) (hGmeas (i.succ,j)) (hVfinite j) (hGfinite (i.succ,j)) ?_
    intro t
    obtain ⟨_, Z, h, _, _, hVt, hGt⟩ := hPhase t
    refine ⟨carrierField Z j, (carrierField_smooth h j).of_le (by decide), hVt j, hGt (i.succ,j)⟩

/-- The same priced reduced Cauchy data and harmonic first jet now carry
the complete zero-source stationary certificate at every phase. -/
theorem exists_initialCarrierReducedCauchy_stationary_with_translationOrbit (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ K C Cslow : ℝ≥0∞, K < ⊤ ∧ C < ⊤ ∧ Cslow < ⊤ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        ContDiff ℝ (∞ : ℕ∞ω) (fun x j => physicalTranslateModeGraph 45 x (z j)) ∧
        ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
          (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
          (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
          (∀ j, modeSourceNorm 45 1 (V j) ≤ K *
            ((freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
              affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
          (∀ k p, p = 1 ∨ p = 2 → modeSourceNorm 45 p (G k) ≤ C *
            (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
              affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
          (∀ k, MemLp (cylinderWeightedMode 22 (G k)) 2 phaseFrequencyMeasure) ∧
          (∀ j p, p = 1 ∨ p = 2 → CarrierSlowBound Q p (G (0,j)) (Cslow * initialCarrierSlowPrice c B L S)) ∧
          (∀ i j l, G (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (V j) l) ∧
          ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a t) y Z ∧ Energy.Stationary c y 0 (a t) ∧
            (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
            (∀ j x, evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
            (∀ (k : ReducedRate) x, evalMode Q (G k) t x =
              (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) := by
  obtain ⟨L,hL,K,C,M,hK,hC,hM,hSolve⟩ :=
    exists_initialCarrierReducedCauchy_stationary_with_envelopeOrbit c B hB
  refine ⟨L,hL,K,C,M,hK,hC,hM,hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z, hReal, hn, hPrice, hOrbit, V, G, hV, hG, hVr, hGr, hVn, hGn, hSob,
    _, _, hSlow, hComp, hRead⟩ := hS Q u hu
  exact ⟨z, hReal, hn, hPrice, contDiff_physicalOrbit_of_envelopeOrbit hOrbit,
    V, G, hV, hG, hVr, hGr, hVn, hGn, hSob, hSlow, hComp, hRead⟩

theorem exists_initialCarrierReducedCauchy_stationary (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ K C Cslow : ℝ≥0∞, K < ⊤ ∧ C < ⊤ ∧ Cslow < ⊤ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∃ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 ∧
        let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
        auxPrice Q 45 a (7 * (L * weakScale S ^ 2)) ∧
        ∃ V : ReducedComponent → ModeDensity, ∃ G : ReducedRate → ModeDensity,
          (∀ j l, Measurable (V j l)) ∧ (∀ k l, Measurable (G k l)) ∧
          (∀ j, ModeConjugateSymmetric (V j)) ∧ (∀ k, ModeConjugateSymmetric (G k)) ∧
          (∀ j, modeSourceNorm 45 1 (V j) ≤ K *
            ((freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
              affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
          (∀ k p, p = 1 ∨ p = 2 → modeSourceNorm 45 p (G k) ≤ C *
            (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
              affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
          (∀ k, MemLp (cylinderWeightedMode 22 (G k)) 2 phaseFrequencyMeasure) ∧
          (∀ j p, p = 1 ∨ p = 2 → CarrierSlowBound Q p (G (0,j)) (Cslow * initialCarrierSlowPrice c B L S)) ∧
          (∀ i j l, G (i.succ,j) l =ᵐ[volume] phaseModeDerivative Q i (V j) l) ∧
          ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a t) y Z ∧ Energy.Stationary c y 0 (a t) ∧
            (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
            (∀ j x, evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
            (∀ (k : ReducedRate) x, evalMode Q (G k) t x =
              (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) := by
  obtain ⟨L,hL,K,C,M,hK,hC,hM,hSolve⟩ :=
    exists_initialCarrierReducedCauchy_stationary_with_translationOrbit c B hB
  refine ⟨L,hL,K,C,M,hK,hC,hM,hSolve.mono ?_⟩
  intro S hS Q u hu
  obtain ⟨z,hReal,hn,hPrice,_,hRead⟩ := hS Q u hu
  exact ⟨z,hReal,hn,hPrice,hRead⟩

end QG.Scalar.Geometry.AuxiliaryPrice
