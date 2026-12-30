import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCoefficientGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassGradientHigh

/-! A shared lifted-gradient estimate for analytic scalar coefficients and the
actual mass coefficient in the divided time block. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private coefficientDirectional analyticAt_coefficientDirectional coefficientDirectional_zero
  hasDerivAt_evalMode_lifted_axis_generic from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCoefficientGradientHigh
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private cylinderL1_readout_measurable cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private phaseModeDerivative_reality from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial

set_option maxHeartbeats 1400000 in
private theorem evalMode_analyticTailDirectional
    {g : (ReducedComponent → ℝ) → ℝ}
    {p : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ} {R : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p 0 R) {s : ℕ} (hs : 0 < s) (Q : ℝ) (i : Axis)
    (A : ReducedComponent → HarmonicLp 1) (T : HarmonicLp 1)
    (hReal : ∀ j, ModeConjugateSymmetric (sourceDensity s (A j)))
    (hBall : ∀ t x, (fun j => (evalMode Q (sourceDensity s (A j)) t x).re) ∈
      eball (0 : ReducedComponent → ℝ) R)
    (hTail : ∀ t x, evalMode Q (sourceDensity s T) t x =
      ((g (fun j => (evalMode Q (sourceDensity s (A j)) t x).re) - g 0 : ℝ) : ℂ))
    (t : ℝ) (x : Space3) :
    let f := liftedCoefficientInputs s Q i A
    let w (k : Bool × ReducedComponent) := (evalMode Q (f k) t x).re
    (∀ k, evalMode Q (f k) t x = (w k : ℂ)) ∧
      evalMode Q (fun l ξ => normalizedCylinderCoefficientDerivative s hs Q i
        T (l,ξ)) t x =
        (auxFourierNormalization : ℂ) * (coefficientDirectional g w : ℂ) := by
  intro F w
  let f (j : ReducedComponent) := sourceDensity s (A j)
  let D (j : ReducedComponent) := phaseModeDerivative Q i (f j)
  let z (y : Space3) (j : ReducedComponent) := (evalMode Q (f j) t y).re
  let v (j : ReducedComponent) := (evalMode Q (D j) t x).re
  let L := normalizedCylinderCoefficient s T
  let dL := normalizedCylinderCoefficientDerivative s hs Q i T
  let C : ℂ := auxFourierNormalization
  have hLe (y : Space3) : evalMode Q (fun l ξ => L (l,ξ)) t y =
      C * ((g (z y) - g 0 : ℝ) : ℂ) := by
    rw [evalMode_congr_ae Q t y (cylinder_ae_section (normalizedCylinderCoefficient_ae s T)),
      evalMode_const_mul, hTail]
  have hL₁ : modeSourceNorm 1 1 (fun l ξ => L (l,ξ)) < ∞ := by
    rw [modeSourceNorm_congr_ae (cylinder_ae_section (normalizedCylinderCoefficient_ae s
      T)), modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top ((modeSourceNorm_order_mono hs 1 _).trans_lt
      ((modeSourceNorm_sourceDensity s T).trans_lt enorm_lt_top))
  let line (r : ℝ) := x + r • axis i
  have hRealDeriv (j : ReducedComponent) :
      HasDerivAt (fun r : ℝ => z (line r) j) (v j) 0 := by
    have hf₁ : modeSourceNorm 1 1 (f j) < ∞ :=
      (modeSourceNorm_order_mono hs 1 _).trans_lt ((modeSourceNorm_sourceDensity s (A j)).trans_lt enorm_lt_top)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_evalMode_lifted_axis_generic Q t x i (sourceDensity_measurable s (A j)) hf₁)
  have hZ : HasDerivAt (fun r : ℝ => z (line r)) v 0 := hasDerivAt_pi.mpr hRealDeriv
  have hline : line 0 = x := by simp [line]
  have hgDiff : HasFDerivAt g (fderiv ℝ g (z (line 0))) (z (line 0)) :=
    ((hg.analyticAt_of_mem (hBall t (line 0))).differentiableAt).hasFDerivAt
  have hDir := (hgDiff.comp_hasDerivAt 0 hZ).sub_const (g 0)
  rw [hline] at hDir
  have hExact := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hDir).const_mul C
  change HasDerivAt (fun r : ℝ => C * ((g (z (line r)) - g 0 : ℝ) : ℂ))
    (C * (fderiv ℝ g (z x) v : ℂ)) 0 at hExact
  simp_rw [← hLe] at hExact
  have hD : evalMode Q (phaseModeDerivative Q i (fun l ξ => L (l,ξ))) t x =
      C * (fderiv ℝ g (z x) v : ℂ) :=
    (hasDerivAt_evalMode_lifted_axis_generic Q t x i (cylinderL1_readout_measurable L) hL₁).unique hExact
  constructor
  · rintro ⟨b,j⟩
    cases b
    · exact evalMode_eq_ofReal_re (hReal j) t x
    · exact evalMode_eq_ofReal_re (phaseModeDerivative_reality (hReal j) Q i) t x
  · rw [evalMode_congr_ae Q t x (cylinder_ae_section
      (normalizedCylinderCoefficientDerivative_ae s hs Q i T))]
    exact hD

set_option maxHeartbeats 2200000 in
theorem exists_normalizedAnalyticTailDerivative_frozen_split
    {g : (ReducedComponent → ℝ) → ℝ}
    {p : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ} {R : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p 0 R) (m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
      ∀ {ε : ℝ}, |ε| ≤ 1 → ∀ {s : ℕ} (hs : 0 < s) (Q : ℝ) (i : Axis)
        (Z a : ReducedComponent → HarmonicLp 1) (TZ Ta : HarmonicLp 1)
        {h h₀ D : ℝ≥0∞},
      h ≤ δ → h₀ ≤ h → D < ∞ →
      (∀ t x, evalMode Q (sourceDensity s TZ) t x =
        ((g (fun j => (evalMode Q (sourceDensity s (Z j)) t x).re) - g 0 : ℝ) : ℂ)) →
      (∀ t x, evalMode Q (sourceDensity s Ta) t x =
        ((g (fun j => (evalMode Q (sourceDensity s (a j)) t x).re) - g 0 : ℝ) : ℂ)) →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (Z j))) →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      (∀ t x, (fun j => (evalMode Q (sourceDensity s (Z j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) R) →
      (∀ t x, (fun j => (evalMode Q (sourceDensity s (a j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) R) →
      let f := liftedCoefficientInputs s Q i Z
      let b := liftedCoefficientInputs s Q i a
      (∀ k, modeSourceNorm 0 1 (f k) ≤ h) →
      (∀ k, modeSourceNorm (2*m) 1 (b k) ≤ h₀) →
      (∀ k, carrierRescaledNorm ε m (f k - b k) ≤ D) →
      let dC := normalizedCylinderCoefficientDerivative s hs Q i TZ
      let dA := normalizedCylinderCoefficientDerivative s hs Q i Ta
      ModeConjugateSymmetric (fun l ξ => dC (l,ξ)) ∧
      ModeConjugateSymmetric (fun l ξ => dA (l,ξ)) ∧
      eLpNorm (cylinderRescaledMode ε m (fun l ξ => dA (l,ξ))) 1 phaseFrequencyMeasure ≤ K*h₀ ∧
      carrierRescaledNorm ε m (fun l ξ => (dC-dA) (l,ξ)) ≤ K*D := by
  obtain ⟨δ,K,hδ,hδfin,hK,hSplit⟩ := exists_analyticMode_frozen_split_readout
    (analyticAt_coefficientDirectional hg.hasFPowerSeriesAt.analyticAt)
    (coefficientDirectional_zero g) m
  let C : ℂ := auxFourierNormalization
  refine ⟨δ,‖C‖ₑ*K,hδ,ENNReal.mul_lt_top enorm_lt_top hK,?_⟩
  intro ε hε s hs Q i Z a TZ Ta h h₀ D hδ' hh₀ hD hZ ha hZr har hZball haball f b hF hA hDiff dC dA
  have hMeas (X : ReducedComponent → HarmonicLp 1) (k : Bool × ReducedComponent) (l : ℤ) :
      Measurable (liftedCoefficientInputs s Q i X k l) := by
    rcases k with ⟨k,j⟩
    cases k
    · exact sourceDensity_measurable s (X j) l
    · exact phaseModeDerivative_measurable Q i (sourceDensity_measurable s (X j)) l
  obtain ⟨F,A,hFm,hAm,hF₁,hAW,hFD,hFe,hAe⟩ :=
    hSplit hε f b hδ' hh₀ hD (hMeas Z) (hMeas a) hF hA hDiff
  have hh₀fin := hh₀.trans_lt (hδ'.trans_lt hδfin)
  have hLink (X : ReducedComponent → HarmonicLp 1) (T : HarmonicLp 1)
      (hX : ∀ t x, evalMode Q (sourceDensity s T) t x =
        ((g (fun j => (evalMode Q (sourceDensity s (X j)) t x).re) - g 0 : ℝ) : ℂ))
      (hXr : ∀ j, ModeConjugateSymmetric (sourceDensity s (X j)))
      (hXball : ∀ t x, (fun j => (evalMode Q (sourceDensity s (X j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) R)
      (B : ModeDensity) (hBm : ∀ l, Measurable (B l)) (hB₁ : modeSourceNorm 0 1 B < ∞)
      (hBe : ∀ t x (z : (Bool × ReducedComponent) → ℝ),
        (∀ k, evalMode Q (liftedCoefficientInputs s Q i X k) t x = (z k : ℂ)) →
        evalMode Q B t x = (coefficientDirectional g z : ℂ)) :
      let d := normalizedCylinderCoefficientDerivative s hs Q i T
      ModeConjugateSymmetric (fun l ξ => d (l,ξ)) ∧
        ⇑d =ᵐ[phaseFrequencyMeasure] fun p => C * B p.1 p.2 := by
    intro d
    have hd₁ := (cylinderL1_readout_modeNorm d).trans_lt enorm_lt_top
    have hCB₁ : modeSourceNorm 0 1 (fun l ξ => C * B l ξ) < ∞ := by
      rw [modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top hB₁
    have hRead t x := evalMode_analyticTailDirectional hg hs Q i X T hXr hXball hX t x
    refine ⟨modeConjugateSymmetric_of_real_evalMode Q (cylinderL1_readout_measurable d) hd₁
      (fun t x => ?_), cylinder_ae_of_mode (cylinderL1_readout_measurable d)
      (fun l => measurable_const.mul (hBm l))
      (evalMode_injective_ae Q (cylinderL1_readout_measurable d)
        (fun l => measurable_const.mul (hBm l)) hd₁ hCB₁ (fun t x => ?_))⟩
    · rw [(hRead t x).2]
      simp [Complex.conj_ofReal]
    · change evalMode Q (fun l ξ => d (l,ξ)) t x = evalMode Q (fun l ξ => C * B l ξ) t x
      rw [evalMode_const_mul, hBe t x _ (hRead t x).1]
      exact (hRead t x).2
  have hA₁ := (modeSourceNorm_order_mono (Nat.zero_le (2*m)) 1 A).trans_lt
    (hAW.trans_lt (ENNReal.mul_lt_top hK hh₀fin))
  obtain ⟨hCReal,hCAe⟩ := hLink Z TZ hZ hZr hZball F hFm hF₁ (fun t x => hFe Q t x)
  obtain ⟨hAReal,hAAe⟩ := hLink a Ta ha har haball A hAm hA₁ (fun t x => hAe Q t x)
  refine ⟨hCReal,hAReal,?_,?_⟩
  · have he : cylinderRescaledMode ε m (fun l ξ => dA (l,ξ)) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε m (fun l ξ => C * A l ξ) := hAAe.mono fun p hp => by
      change dA (p.1,p.2) = C * A p.1 p.2 at hp
      simp only [cylinderRescaledMode,hp]
    rw [eLpNorm_congr_ae he]
    refine (eLpNorm_cylinderRescaledMode_one_le_modeSourceNorm hε m
      (fun l => measurable_const.mul (hAm l))).trans ?_
    change modeSourceNorm (2*m) 1 (fun l ξ => C * A l ξ) ≤ (‖C‖ₑ * K) * h₀
    rw [modeSourceNorm_const_mul, mul_assoc]
    exact mul_le_mul' le_rfl hAW
  · rw [carrierRescaledNorm_sub_coefficient_eq]
    have he : (fun p : PhaseFrequency => dC p - dA p) =ᵐ[phaseFrequencyMeasure]
        fun p => C * (F-A) p.1 p.2 := by
      filter_upwards [hCAe,hAAe] with p hcp hap
      change dC p = C * F p.1 p.2 at hcp
      change dA p = C * A p.1 p.2 at hap
      simp only [hcp,hap,Pi.sub_apply,mul_sub]
    rw [show carrierRescaledNorm ε m (fun l ξ => dC (l,ξ) - dA (l,ξ)) =
      carrierRescaledNorm ε m (fun l ξ => C * (F-A) l ξ) from
      eLpNorm_congr_ae (he.mono fun p hp => by simp only [cylinderRescaledMode,hp]),
      carrierRescaledNorm_const_mul, mul_assoc]
    exact mul_le_mul' le_rfl hFD

end QG.Scalar.Geometry.AuxiliaryPrice
