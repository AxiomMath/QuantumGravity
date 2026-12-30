import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierAnalyticHighReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout

/-! The high L² price of the carrier derivative of the actual time
coefficient, identified by the Fourier readout rather than by its
high weighted Fourier L¹ norm. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private cylinderMassTail_eval from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private gradientArgument from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierAnalyticHighReadout
open private modeConjugateSymmetric_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

private theorem hasDerivAt_evalMode_lifted_axis {f : ModeDensity} (Q t : ℝ)
    (x : Space3) (i : Axis) (hf : ∀ l, Measurable (f l)) (h₁ : modeSourceNorm 1 1 f < ∞) :
    HasDerivAt (fun r : ℝ => evalMode Q f t (x + r • axis i))
      (evalMode Q (phaseModeDerivative Q i f) t x) 0 := by
  have hI := phaseFrequencyIntegrable_of_modeNorm hf h₁
  have hM := phaseFrequency_firstMoment Q hf h₁
  have hD := ((contDiff_one_evalMode Q t hf hI hM).differentiable one_ne_zero x).hasFDerivAt
  simpa only [HasLineDerivAt, fderiv_evalMode_apply_axis Q t x i hf hI hM] using
    hD.hasLineDerivAt (axis i)

private theorem modeSourceNorm_lifted_axis_finite {f : ModeDensity} (Q : ℝ)
    (i : Axis) (hf : ∀ l, Measurable (f l)) (h₁ : modeSourceNorm 1 1 f < ∞) :
    modeSourceNorm 0 1 (phaseModeDerivative Q i f) < ∞ := by
  rw [← eLpNorm_cylinderMode_L1_eq _ (phaseModeDerivative_measurable Q i hf)]
  exact (memLp_one_iff_integrable.mpr
    (phaseFrequencyIntegrable_modeDerivative Q i hf (phaseFrequency_firstMoment Q hf h₁))).eLpNorm_lt_top

set_option maxHeartbeats 2000000 in
/-- The actual normalized mass coefficient has a lifted spatial
derivative with high rescaled Fourier L² norm bounded by the joint
configuration/compatible gradient input. The low Fourier radius is
unweighted and the constant is independent of the carrier and spatial
rescaling. The first moments here justify the physical readout identity. -/
theorem exists_carrierMassSource_liftedGradient_high {s : ℕ} (hs : 1 ≤ s)
    (M : ReducedMassTaylor) (m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
      ∀ (ε Q : ℝ) (i : Axis) (A : ReducedComponent → HarmonicLp 1) {h H : ℝ≥0∞},
      M.Fits s A → h ≤ δ → H < ∞ →
      let f (j : ReducedComponent) := sourceDensity s (A j)
      let D (j : ReducedComponent) := phaseModeDerivative Q i (f j)
      let L := cylinderMassSource M s A
      (∀ t x, ∃ z : ReducedComponent → ℝ, z ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧
        ∀ j, evalMode Q (f j) t x = (z j : ℂ)) →
      (∀ j, modeSourceNorm 0 1 (f j) ≤ h ∧ modeSourceNorm 0 1 (D j) ≤ h) →
      (∀ j, carrierRescaledNorm ε m (f j) ≤ H ∧ carrierRescaledNorm ε m (D j) ≤ H) →
      ∃ dL : CylinderL1, ⇑dL =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i L ∧
        ModeConjugateSymmetric (fun l k => dL (l,k)) ∧
        carrierRescaledNorm ε m (fun l k => dL (l,k)) ≤ K * H := by
  obtain ⟨δ,K,hδ,hK,hAnalytic⟩ := exists_analyticMode_rescaled_high_readout
    analyticAt_carrierMassDirectional carrierMassDirectional_zero m
  let C : ℂ := auxFourierNormalization
  refine ⟨δ, ‖C‖ₑ * K,hδ,ENNReal.mul_lt_top enorm_lt_top hK,?_⟩
  intro ε Q i A h H hFit hδh hH f D L hRead hLow hHigh
  let F (k : Bool × ReducedComponent) := if k.1 then D k.2 else f k.2
  have hf (j : ReducedComponent) (l : ℤ) : Measurable (f j l) :=
    sourceDensity_measurable s (A j) l
  have hDF (j : ReducedComponent) (l : ℤ) : Measurable (D j l) :=
    phaseModeDerivative_measurable Q i (hf j) l
  have hF (k : Bool × ReducedComponent) (l : ℤ) : Measurable (F k l) := by
    rcases k with ⟨b,j⟩
    cases b <;> simp [F, hf, hDF]
  have hF₁ (k : Bool × ReducedComponent) : modeSourceNorm 0 1 (F k) ≤ h := by
    rcases k with ⟨b,j⟩
    cases b
    · exact (hLow j).1
    · exact (hLow j).2
  have hF₂ (k : Bool × ReducedComponent) : carrierRescaledNorm ε m (F k) ≤ H := by
    rcases k with ⟨b,j⟩
    cases b
    · exact (hHigh j).1
    · exact (hHigh j).2
  obtain ⟨G,hG,hG₁,hG₂,hEval⟩ := hAnalytic ε F hδh hH hF hF₁ hF₂
  let b : ModeDensity := fun l k => L (l,k)
  let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum A
  let d := phaseModeDerivative Q i b
  let G' : ModeDensity := fun l k => C * G l k
  have hb (l : ℤ) : Measurable (b l) :=
    (Lp.stronglyMeasurable L).measurable.comp (measurable_const.prodMk measurable_id)
  have hbEq (l : ℤ) : b l =ᵐ[volume] fun k => C * sourceDensity s B l k :=
    cylinder_ae_section (normalizedCylinderCoefficient_ae s B) l
  have hb₁ : modeSourceNorm 1 1 b < ∞ := by
    rw [modeSourceNorm_congr_ae hbEq, modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top ((modeSourceNorm_order_mono hs 1 _).trans_lt
      ((modeSourceNorm_sourceDensity s B).trans_lt enorm_lt_top))
  have hd := phaseModeDerivative_measurable Q i hb
  have hd₁ := modeSourceNorm_lifted_axis_finite Q i hb hb₁
  have hG' (l : ℤ) : Measurable (G' l) := measurable_const.mul (hG l)
  have hG'₁ : modeSourceNorm 0 1 G' < ∞ := by
    rw [show G' = (fun l k => C * G l k) by rfl, modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top hG₁
  let z (t : ℝ) (x : Space3) (j : ReducedComponent) := (evalMode Q (f j) t x).re
  let v (t : ℝ) (x : Space3) (j : ReducedComponent) := (evalMode Q (D j) t x).re
  have hz (t : ℝ) (x : Space3) :
      z t x ∈ eball (0 : ReducedComponent → ℝ) M.radius ∧
        ∀ j, evalMode Q (f j) t x = (z t x j : ℂ) := by
    obtain ⟨y,hy,he⟩ := hRead t x
    have he' : z t x = y := funext fun j => by simp [z,he j]
    rw [he']
    exact ⟨hy,he⟩
  have hbEval (t : ℝ) (x : Space3) :
      evalMode Q b t x = (C * (reducedMassPerturbation (z t x) : ℂ)) := by
    rw [evalMode_congr_ae Q t x hbEq, evalMode_const_mul]
    exact congrArg (C * ·) (cylinderMassTail_eval M s Q t x hFit (z t x) (hz t x).2 (hz t x).1)
  have hIdentity (t : ℝ) (x : Space3) :
      evalMode Q d t x = evalMode Q G' t x ∧ star (evalMode Q d t x) = evalMode Q d t x := by
    let line (r : ℝ) := x + r • axis i
    have hRealDeriv (j : ReducedComponent) :
        HasDerivAt (fun r : ℝ => z t (line r) j) (v t x j) 0 := by
      have hf₁ : modeSourceNorm 1 1 (f j) < ∞ :=
        (modeSourceNorm_order_mono hs 1 _).trans_lt ((modeSourceNorm_sourceDensity s (A j)).trans_lt enorm_lt_top)
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_evalMode_lifted_axis Q t x i (hf j) hf₁)
    have hVEval (j : ReducedComponent) : evalMode Q (D j) t x = (v t x j : ℂ) := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hRealDeriv j)
      change HasDerivAt (fun r : ℝ => (z t (line r) j : ℂ)) (v t x j : ℂ) 0 at h
      simp_rw [← (hz t _).2 j] at h
      have hf₁ : modeSourceNorm 1 1 (f j) < ∞ :=
        (modeSourceNorm_order_mono hs 1 _).trans_lt ((modeSourceNorm_sourceDensity s (A j)).trans_lt enorm_lt_top)
      exact (hasDerivAt_evalMode_lifted_axis Q t x i (hf j) hf₁).unique h
    have hZ : HasDerivAt (fun r : ℝ => z t (line r)) (v t x) 0 :=
      hasDerivAt_pi.mpr hRealDeriv
    have hline : line 0 = x := by simp [line]
    have hg : HasFDerivAt reducedMassPerturbation (fderiv ℝ reducedMassPerturbation (z t (line 0)))
        (z t (line 0)) := ((M.hasSeries.analyticAt_of_mem (hz t (line 0)).1).differentiableAt).hasFDerivAt
    have hDir := hg.comp_hasDerivAt 0 hZ
    rw [hline] at hDir
    have hComplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hDir
    have hExact := hComplex.const_mul C
    change HasDerivAt (fun r : ℝ => C * (reducedMassPerturbation (z t (line r)) : ℂ))
      (C * (fderiv ℝ reducedMassPerturbation (z t x) (v t x) : ℂ)) 0 at hExact
    simp_rw [← hbEval] at hExact
    have hD : evalMode Q d t x = C * (fderiv ℝ reducedMassPerturbation (z t x) (v t x) : ℂ) :=
      (hasDerivAt_evalMode_lifted_axis Q t x i hb hb₁).unique hExact
    let w (k : Bool × ReducedComponent) := if k.1 then v t x k.2 else z t x k.2
    have hw (k : Bool × ReducedComponent) : evalMode Q (F k) t x = (w k : ℂ) := by
      rcases k with ⟨a,j⟩
      cases a
      · exact (hz t x).2 j
      · exact hVEval j
    have hgEval := hEval Q t x w hw
    change evalMode Q G t x = (fderiv ℝ reducedMassPerturbation (z t x) (v t x) : ℂ) at hgEval
    constructor
    · rw [hD, show G' = (fun l k => C * G l k) by rfl, evalMode_const_mul, hgEval]
    · simp [hD, C, Complex.conj_ofReal]
  have hEq := cylinder_ae_of_mode hd hG'
    (evalMode_injective_ae Q hd hG' hd₁ hG'₁ (fun t x => (hIdentity t x).1))
  have hdLp : MemLp (fun p : PhaseFrequency => d p.1 p.2) 1 phaseFrequencyMeasure :=
    memLp_one_iff_integrable.mpr
      (phaseFrequencyIntegrable_modeDerivative Q i hb (phaseFrequency_firstMoment Q hb hb₁))
  let dL := hdLp.toLp _
  have hdAE : ⇑dL =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i L := hdLp.coeFn_toLp
  refine ⟨dL,hdAE,?_,?_⟩
  · have hReality := modeConjugateSymmetric_of_real_evalMode Q hd hd₁
      (fun t x => (hIdentity t x).2)
    exact modeConjugateSymmetric_congr (cylinder_ae_section hdAE) hReality
  · have hEq' := hdAE.trans hEq
    change carrierRescaledNorm ε m (fun l k => dL (l,k)) ≤ (‖C‖ₑ * K) * H
    calc
      _ = carrierRescaledNorm ε m G' :=
        eLpNorm_congr_ae (hEq'.mono fun p hp => by simp only [cylinderRescaledMode, hp])
      _ ≤ _ := by
        rw [show G' = (fun l k => C * G l k) by rfl, carrierRescaledNorm_const_mul, mul_assoc]
        exact mul_le_mul' le_rfl hG₂

end QG.Scalar.Geometry.AuxiliaryPrice
