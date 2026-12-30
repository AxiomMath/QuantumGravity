import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

/-! The actual priced Cauchy data for cylindrical reduced evolution. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

def carrierField (Z : Development) (j : ReducedComponent) : Function4 :=
  j.elim (fun ij p => Z.1 p ij.1 ij.2 - flat4 ij.1 ij.2) (fun _ => Z.2)

/-- Slice readouts attached to the very same compact-critical Cauchy data
as the harmonic first jet. -/
structure CylinderInitialSlice (c : Constants) (a : Aux) (y : Amp) (Z : Development) : Prop where
  smooth : SmoothEnergy y
  develops : developsFrom Z (-1) c y a
  critical : ∀ v : Aux, QG.ScalarModel.variation v →
    HasDerivAt (fun p : ℝ => Energy.action c y 0 (a + p • v)) 0 0
  regular : ∀ f ∈ auxFields a, ContDiff ℝ 45 f ∧ Tendsto f (Bornology.cobounded _) (𝓝 0) ∧
    (∀ i, MemLp (partialD f i) 2 volume) ∧ MemLp f 6 volume
  margin : ∀ x, 1 / 2 < (baseDensityValues c y a x).metric.det ∧
    (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x ∧
    (spatialBlock (liftMetric c y a x + (0 : Space3 → Tensor) x)).PosDef ∧
    (liftMetric c y a x + (0 : Space3 → Tensor) x).det < 0
  finite : Energy.finite c y 0 a
  gauge : ∀ x, waveGauge Z.1 (-1, x)
  symmetric : ∀ p, (Z.1 p).IsSymm
  metricSmooth : ∀ i j, ContDiff ℝ 44 (fun p => Z.1 p i j)
  scalarSmooth : ContDiff ℝ 44 Z.2

private theorem carrierField_smooth {c a y Z} (h : CylinderInitialSlice c a y Z)
    (j : ReducedComponent) : ContDiff ℝ 44 (carrierField Z j) := by
  rcases j with ⟨i,j⟩ | ⟨⟩
  · exact (h.metricSmooth i j).sub contDiff_const
  · exact h.scalarSmooth

private theorem partialD_slice_eq {f : Function4} {τ : ℝ} {x : Space3}
    (hf : DifferentiableAt ℝ f (τ,x)) (i : Axis) :
    partialD (fun r => f (τ,r)) i x = d4 f i.succ (τ,x) := by
  have hs : HasFDerivAt (fun r : Space3 => (τ,r))
      (ContinuousLinearMap.inr ℝ ℝ Space3) x :=
    (hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)
  have hd : HasFDerivAt (fun r => f (τ,r))
      (fderiv ℝ f (τ,x) ∘SL ContinuousLinearMap.inr ℝ ℝ Space3) x :=
    hf.hasFDerivAt.comp x hs
  rw [partialD, hd.fderiv]
  rfl

private theorem rate_eq_modulated {V G : ModeDensity} {Q : ℝ} (i : Axis)
    (hV : ∀ l, Measurable (V l)) (hG : ∀ l, Measurable (G l))
    (hVn : modeSourceNorm 45 1 V < ∞) (hGn : modeSourceNorm 45 1 G < ∞)
    (h : ∀ t, ∃ f : Function4, ContDiff ℝ 1 f ∧
      (∀ x, evalMode Q V t x = (f (-1,x) : ℂ)) ∧
      (∀ x, evalMode Q G t x = (d4 f i.succ (-1,x) : ℂ))) :
    ∀ l, G l =ᵐ[volume] phaseModeDerivative Q i V l := by
  have hmod := phaseModeDerivative_measurable Q i hV
  have hmodN := (modeSourceNorm_phaseModeDerivative_le Q i 44 hV).trans_lt
    (ENNReal.mul_lt_top enorm_lt_top hVn)
  refine evalMode_injective_ae Q hG hmod hGn hmodN (fun t x => ?_)
  obtain ⟨f, hf, hValue, hRate⟩ := h t
  have hEq : evalMode Q V t = fun r => (f (-1,r) : ℂ) := funext hValue
  have hs : HasFDerivAt (fun r : Space3 => (-1,r))
      (ContinuousLinearMap.inr ℝ ℝ Space3) x :=
    (hasFDerivAt_const (-1 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hd : HasFDerivAt (fun r => (f (-1,r) : ℂ))
      (Complex.ofRealCLM ∘SL fderiv ℝ f (-1,x) ∘SL ContinuousLinearMap.inr ℝ ℝ Space3) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hf.differentiable one_ne_zero _).hasFDerivAt.comp x hs)
  rw [hRate x, ← fderiv_evalMode_apply_axis Q t x i hV (phaseFrequencyIntegrable_of_modeNorm hV hVn)
    (phaseFrequency_firstMoment Q hV ((modeSourceNorm_order_mono (by decide : 1 ≤ 45) 1 V).trans_lt hVn)),
    hEq, hd.fderiv]
  rfl

/-- On each phase of the same priced initial graph, the full harmonic
Cauchy data give the reduced configuration and rate densities. Their
initial spatial rates are the modulated derivatives of the configuration
in every Fourier mode. Both the divided velocity and its periodic mean
have the quadratic weak-scale price on this same real density. -/
theorem exists_initialCarrierReducedCauchy (c : Constants) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > 0, ∃ K C Cslow : ℝ≥0∞, K < ∞ ∧ C < ∞ ∧ Cslow < ∞ ∧ ∀ᶠ S in atTop,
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
          ∀ t, ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a t) y Z ∧
            (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
            (∀ j x, evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
            (∀ (k : ReducedRate) x, evalMode Q (G k) t x =
              (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) := by
  obtain ⟨L, hL, hZ⟩ := exists_initialCarrierFourierADM_action
    (s := 45) (by decide) (by decide) c B hB
  obtain ⟨K, hK, hV⟩ := eventually_carrierReducedValues c B L
  obtain ⟨C, hC, hG⟩ := eventually_carrierReducedRates c B L
  obtain ⟨Cslow, hCslow, hSlow⟩ := eventually_carrierReducedVelocitySlowBound c B L
  refine ⟨L, hL, K, C, Cslow, hK, hC, hCslow, ?_⟩
  filter_upwards [hZ, hV, hG, hSlow] with S hZS hVS hGS hSlowS
  intro Q u hu
  obtain ⟨z, hReal, hnorm, hprice, ht⟩ := hZS Q u hu
  obtain ⟨V, hVmeas, hVreal, hVnorm, hVread⟩ := hVS Q u hu z hReal hnorm
  obtain ⟨G, hGmeas, hGnorm, hGSob, hGread⟩ := hGS Q u hu z hReal hnorm
  let a := reconstructedAux Q (fun j => graphDensity 45 (z j))
  have hPhase (t : ℝ) : ∃ y : Amp, ∃ Z : Development, CylinderInitialSlice c (a t) y Z ∧
      (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) ∧
      (∀ j x, evalMode Q (V j) t x = (carrierField Z j (-1,x) : ℂ)) ∧
      (∀ (k : ReducedRate) x, evalMode Q (G k) t x =
        (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) := by
    obtain ⟨y, hy, hRead, hReg, hm, hf, hCrit, _⟩ := ht t
    obtain ⟨Z, hz, hg, hSym, hSmooth, hScalar, _, _, hMetricJet, hTimeScalar⟩ :=
      exists_harmonicCauchyExtension_with_metricJet (n := 44) (by decide) c y (a t) (-1) hy
        (fun f hf => (hReg f hf).1) (fun x => ⟨(hm x).2.1, (hm x).2.2.1⟩)
    refine ⟨y, Z, ⟨hy, hz, hCrit, hReg, hm, hf, hg, hSym, hSmooth, hScalar⟩, hRead, ?_, ?_⟩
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
  refine ⟨z, hReal, hnorm, hprice, V, G, hVmeas, hGmeas, hVreal, ?_, hVnorm, hGnorm, hGSob, hGslow, ?_, hPhase⟩
  · intro k
    refine modeConjugateSymmetric_of_real_evalMode Q (hGmeas k) (hGfinite k) fun t x => ?_
    obtain ⟨_, _, _, _, _, hRead⟩ := hPhase t
    rw [hRead k x, Complex.star_def, Complex.conj_ofReal]
  · intro i j
    refine rate_eq_modulated i (hVmeas j) (hGmeas (i.succ,j)) (hVfinite j) (hGfinite (i.succ,j)) ?_
    intro t
    obtain ⟨_, Z, h, _, hVt, hGt⟩ := hPhase t
    refine ⟨carrierField Z j, (carrierField_smooth h j).of_le (by decide), hVt j, hGt (i.succ,j)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
