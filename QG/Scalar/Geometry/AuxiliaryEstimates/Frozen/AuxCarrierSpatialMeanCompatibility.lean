import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCompressedMean

/-! Ordinary configuration gradients on the actual signed carrier. The
phase primitive separates the physical mean rate from a derivative
controlled by longitudinal compatibility. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

open private fderiv_realEnvelopeMode_apply_space from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private periodic_evalMode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalMeanForcing
open private cutDensity_measurable cutPrice_finite from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

private theorem angularModeDerivative_weighted_le {f : ModeDensity} (n : ℕ)
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm n 1 (angularModeDerivative f) ≤ modeSourceNorm (n+1) 1 f := by
  apply ENNReal.tsum_le_tsum
  intro l
  refine eLpNorm_mono (weightedMode_measurable
    ((measurable_const.mul (hf l)).aestronglyMeasurable :
      AEStronglyMeasurable (angularModeDerivative f l) volume)) fun k => ?_
  rw [norm_weightedMode,norm_weightedMode]
  have hl : |(l : ℝ)| ≤ Real.sqrt (1 + (l : ℝ)^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hW : |(l : ℝ)| ≤ auxModeWeight 1 l k := by
    rw [auxModeWeight, pow_one]
    exact hl.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (QG.Geometry.one_le_bracket k))
  simp only [angularModeDerivative,norm_mul,Complex.norm_I,one_mul,← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ auxModeWeight n l k * (auxModeWeight 1 l k * ‖f l k‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) (auxModeWeight_nonneg _ _ _)
    _ = _ := by simp only [auxModeWeight,pow_succ]; ring

private theorem angular_spatial_commute (i : Axis) (f : ModeDensity) :
    phaseModeDerivative 0 i (angularModeDerivative f) =
      angularModeDerivative (phaseModeDerivative 0 i f) := by
  funext l k
  simp only [phaseModeDerivative,angularModeDerivative]
  ring

/-- The actual longitudinal compatibility may be differentiated in an
ordinary envelope direction. The same unprojected entrance correction
then pays for one ordinary derivative of the angular configuration jet. -/
theorem carrierReachedMean_spatialAngular_compatibility (s n : ℕ) (hs : 2 ≤ s)
    (Q : ℝ) (p : Space3 × ℝ) (i : Axis)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) (v₀ : CylinderL2)
    (hFlow : u (.inr (((2 : Axis).succ),j)) =
      cylinderCut n v₀ + cylinderCutDerivative Q n 2 (u (.inl j))) :
    let Z := sourceDensity s (configurationSources s n a u j)
    let D := fun l ξ => cylinderCut n (u (.inr (((2 : Axis).succ),j))) (l,ξ)
    let R (q : Space3 × ℝ) :=
      realEnvelopeMode (phaseModeDerivative Q 2 (sourceDensity s (a j))) q -
        (cylinderCutReadout n 0 q.2 q.1 v₀).re
    DifferentiableAt ℝ R p →
    Q * realEnvelopeMode (angularModeDerivative (phaseModeDerivative 0 i Z)) p =
      realEnvelopeMode (phaseModeDerivative 0 i D) p -
        realEnvelopeMode (phaseModeDerivative 0 i (phaseModeDerivative 0 2 Z)) p +
        envelopeLineD R p i := by
  intro Z D R hR
  have hZ := sourceDensity_measurable s (configurationSources s n a u j)
  have hZ₂ : modeSourceNorm 2 1 Z < (∞ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 Z).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u j))).trans_lt enorm_lt_top
  have hθ (l : ℤ) : Measurable (angularModeDerivative Z l) := measurable_const.mul (hZ l)
  have hθ₁ := (angularModeDerivative_weighted_le 1 hZ).trans_lt hZ₂
  have hX := phaseModeDerivative_measurable 0 2 hZ
  have hX₁ := modeSourceNorm_phaseModeDerivative_lt_top 0 2 1 hZ hZ₂
  have hD : ∀ l, Measurable (D l) := cutDensity_measurable n (u (.inr (((2 : Axis).succ),j)))
  have hD₁ : modeSourceNorm 1 1 D < (∞ : ℝ≥0∞) :=
    (cutPrice_finite 1 n (u (.inr (((2 : Axis).succ),j)))).1
  let θZ := realEnvelopeMode (angularModeDerivative Z)
  let X := realEnvelopeMode (phaseModeDerivative 0 2 Z)
  let W := realEnvelopeMode D
  have he (q : Space3 × ℝ) : Q * θZ q = W q - X q + R q := by
    have h := carrierReachedMean_angular_compatibility s n (by omega) Q q.2 q.1 a u j v₀ hFlow
    have hh : Q * θZ q = W q - (X q - R q) := by
      simpa only [θZ, W, X, R, D, Z, realEnvelopeMode, cylinderCutReadout_apply] using h
    linarith only [hh]
  have hLeft := ((contDiff_realEnvelopeMode 1 hθ hθ₁).differentiable one_ne_zero p).hasFDerivAt.const_mul Q
  have hRight := (((contDiff_realEnvelopeMode 1 hD hD₁).differentiable one_ne_zero p).hasFDerivAt.sub
    ((contDiff_realEnvelopeMode 1 hX hX₁).differentiable one_ne_zero p).hasFDerivAt).add hR.hasFDerivAt
  have hEq : (fun q => Q * θZ q) = W - X + R := funext he
  change HasFDerivAt (fun q => Q * θZ q) _ p at hLeft
  rw [hEq] at hLeft
  have hDfun := hLeft.unique hRight
  have hR' := congrArg (fun L : Space3 × ℝ →L[ℝ] ℝ => L (axis i,0)) hDfun
  change Q * envelopeLineD θZ p i =
    envelopeLineD W p i - envelopeLineD X p i + envelopeLineD R p i at hR'
  rw [fderiv_realEnvelopeMode_apply_space hθ hθ₁, fderiv_realEnvelopeMode_apply_space hD hD₁,
    fderiv_realEnvelopeMode_apply_space hX hX₁, angular_spatial_commute] at hR'
  exact hR'

private theorem abs_reachedConfigSpatialMean_le (s n : ℕ) (hs : 2 ≤ s)
    (Q : ℝ) (x : Space3) (i : Axis) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) (v₀ : CylinderL2)
    (hFlow : u (.inr (i.succ,j)) = cylinderCut n v₀ + cylinderCutDerivative Q n i (u (.inl j)))
    {R₀ : ℝ} (_hR₀ : 0 ≤ R₀)
    (hR : ∀ φ, |realEnvelopeMode (phaseModeDerivative Q i (sourceDensity s (a j))) (x,φ) -
      (cylinderCutReadout n 0 φ x v₀).re| ≤ R₀) :
    let Z := sourceDensity s (configurationSources s n a u j)
    |carrierPhaseMean (2 * Real.pi) (fun φ => realEnvelopeMode (phaseModeDerivative 0 i Z) (x,φ))| ≤
      carrierReachedMeanRate n u + R₀ := by
  dsimp only
  let Z := sourceDensity s (configurationSources s n a u j)
  let f φ := realEnvelopeMode (phaseModeDerivative 0 i Z) (x,φ)
  let g φ := (cylinderCutReadout n 0 φ x (u (.inr (i.succ,j)))).re
  let R φ := realEnvelopeMode (phaseModeDerivative Q i (sourceDensity s (a j))) (x,φ) -
    (cylinderCutReadout n 0 φ x v₀).re
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  have hZ := sourceDensity_measurable s (configurationSources s n a u j)
  have hZ₂ : modeSourceNorm 2 1 Z < (∞ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 Z).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u j))).trans_lt enorm_lt_top
  have hZ₁ := (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 Z).trans_lt hZ₂
  have ha₁ := ((modeSourceNorm_order_mono (show 1 ≤ s by omega) 1 (sourceDensity s (a j))).trans_eq
      (modeSourceNorm_sourceDensity s (a j))).trans_lt enorm_lt_top
  have hf₁ := modeSourceNorm_phaseModeDerivative_lt_top 0 i 1 hZ hZ₂
  have hf := phaseModeDerivative_measurable 0 i hZ
  have hLift (φ : ℝ) : (evalMode 0 (phaseModeDerivative Q i Z) φ x).re = g φ + R φ := by
    let ψ := φ - Q * x 2
    have hShift (e : ModeDensity) : evalMode Q e ψ x = evalMode 0 e φ x := by
      simpa only [ψ,zero_mul,add_zero] using evalMode_change_carrier Q 0 φ x e
    have hi := phaseFrequencyIntegrable_of_modeNorm hZ hZ₁
    have hMom := phaseFrequency_firstMoment Q hZ hZ₁
    have h := ((contDiff_one_evalMode Q ψ hZ hi hMom).differentiable one_ne_zero x).hasFDerivAt
    have hLine := (Complex.reCLM.hasFDerivAt.comp x h).hasLineDerivAt (v := axis i)
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      fderiv_evalMode_apply_axis Q ψ x i hZ hi hMom] at hLine
    have hExact := hasLineDerivAt_reachedConfigurationReadout s n Q ψ x a u i j v₀ ha₁ hFlow
    simpa only [g,R,realEnvelopeMode,cylinderCutReadout_apply,hShift] using hLine.unique hExact
  have hLiftMean : carrierPhaseMean P (fun φ => (evalMode 0 (phaseModeDerivative Q i Z) φ x).re) =
      carrierPhaseMean P f := by
    have hq := carrierPhaseMean_evalMode 0 (phaseModeDerivative Q i Z) x
      (fun l => (phaseModeDerivative_measurable Q i hZ l).aestronglyMeasurable)
      ((modeSourceNorm_order_mono (Nat.zero_le 1) 1 _).trans_lt
        (modeSourceNorm_phaseModeDerivative_lt_top Q i 1 hZ hZ₂))
    have h0 : carrierPhaseMean P f = (carrierMeanReadout (phaseModeDerivative 0 i Z) x).re :=
      carrierPhaseMean_evalMode 0 (phaseModeDerivative 0 i Z) x
        (fun l => (hf l).aestronglyMeasurable) ((modeSourceNorm_order_mono (Nat.zero_le 1) 1 _).trans_lt hf₁)
    have he : phaseModeDerivative Q i Z 0 =ᵐ[volume] phaseModeDerivative 0 i Z 0 :=
      Filter.Eventually.of_forall fun ξ => by
        simp only [phaseModeDerivative, auxModeMultiplier, Int.cast_zero, mul_zero, zero_mul, add_zero]
    exact hq.trans ((congrArg Complex.re (carrierMeanReadout_congr he x)).trans h0.symm)
  have hgC : Continuous g := by
    let F : ModeDensity := fun l k => cylinderCut n (u (.inr (i.succ,j))) (l,k)
    have hFm : ∀ l, Measurable (F l) := cutDensity_measurable n (u (.inr (i.succ,j)))
    have hF₁ : modeSourceNorm 1 1 F < (∞ : ℝ≥0∞) := (cutPrice_finite 1 n (u (.inr (i.succ,j)))).1
    have hPath : Continuous (fun φ : ℝ => (x,φ)) := continuous_const.prodMk continuous_id
    have h : Continuous (fun φ => realEnvelopeMode F (x,φ)) :=
      (contDiff_realEnvelopeMode 1 hFm hF₁).continuous.comp hPath
    simpa only [g,cylinderCutReadout_apply,realEnvelopeMode,F] using h
  have hLiftC : Continuous (fun φ => (evalMode 0 (phaseModeDerivative Q i Z) φ x).re) := by
    let F := phaseModeDerivative Q i Z
    have hPath : Continuous (fun φ : ℝ => (x,φ)) := continuous_const.prodMk continuous_id
    have hF : ∀ l, Measurable (F l) := phaseModeDerivative_measurable Q i hZ
    have hF₁ : modeSourceNorm 1 1 F < (∞ : ℝ≥0∞) :=
      modeSourceNorm_phaseModeDerivative_lt_top Q i 1 hZ hZ₂
    change Continuous (fun φ => realEnvelopeMode F (x,φ))
    exact (contDiff_realEnvelopeMode 1 hF hF₁).continuous.comp hPath
  have hRC : Continuous R := by
    have hEq (φ : ℝ) : R φ = (evalMode 0 (phaseModeDerivative Q i Z) φ x).re - g φ := by
      rw [hLift φ, add_sub_cancel_left]
    rw [funext hEq]
    exact hLiftC.sub hgC
  have hMean : carrierPhaseMean P f = carrierPhaseMean P g + carrierPhaseMean P R := by
    rw [← hLiftMean, funext hLift]
    unfold carrierPhaseMean
    rw [intervalIntegral.integral_add (hgC.intervalIntegrable _ _) (hRC.intervalIntegrable _ _), add_div]
  have hgMean : |carrierPhaseMean P g| ≤ carrierReachedMeanRate n u := by
    let w := u (.inr (i.succ,j))
    have he (φ : ℝ) : g φ = (evalMode 0 (fun l k => cylinderCut n w (l,k)) φ x).re :=
      congrArg Complex.re (cylinderCutReadout_apply n 0 φ x w)
    have hEq : carrierPhaseMean P g = (carrierCutMeanReadout n x w).re := by
      rw [funext he]
      exact carrierPhaseMean_evalMode_cylinderCut 0 n w x
    rw [hEq]
    exact abs_carrierCutMeanReadout_le_carrierReachedMeanRate n u (i.succ,j) x
  have hRMean : |carrierPhaseMean P R| ≤ R₀ := by
    change |(∫ φ in 0..P, R φ) / P| ≤ R₀
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P)
      (C := R₀) (f := R) (fun φ _ => by simpa only [Real.norm_eq_abs] using hR φ)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hP] using h
  change |carrierPhaseMean P f| ≤ _
  rw [hMean]
  exact (abs_add_le _ _).trans (add_le_add hgMean hRMean)

/-- At fixed position the ordinary configuration derivative has its mean
plus a longitudinally controlled oscillation. The mean is the physical
phase mean of the corresponding rate plus the discarded entrance mean. -/
theorem abs_reachedConfigSpatial_le_mean_and_angular (s n : ℕ) (hs : 2 ≤ s)
    (Q : ℝ) (hQ : 0 < Q) (x : Space3) (θ : ℝ) (i : Axis)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) (v₀ : CylinderL2)
    (hFlow : u (.inr (i.succ,j)) = cylinderCut n v₀ + cylinderCutDerivative Q n i (u (.inl j)))
    {R₀ M : ℝ} (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M)
    (hR : ∀ φ, |realEnvelopeMode (phaseModeDerivative Q i (sourceDensity s (a j))) (x,φ) -
      (cylinderCutReadout n 0 φ x v₀).re| ≤ R₀)
    (hAngle : ∀ φ, |Q * realEnvelopeMode (angularModeDerivative
      (phaseModeDerivative 0 i (sourceDensity s (configurationSources s n a u j)))) (x,φ)| ≤ M) :
    |realEnvelopeMode (phaseModeDerivative 0 i (sourceDensity s (configurationSources s n a u j))) (x,θ)| ≤
      carrierReachedMeanRate n u + R₀ + (M / Q) * (2 * Real.pi) := by
  let Z := sourceDensity s (configurationSources s n a u j)
  let f φ := realEnvelopeMode (phaseModeDerivative 0 i Z) (x,φ)
  let df φ := realEnvelopeMode (angularModeDerivative (phaseModeDerivative 0 i Z)) (x,φ)
  let P := 2 * Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  have hZ := sourceDensity_measurable s (configurationSources s n a u j)
  have hZ₂ : modeSourceNorm 2 1 Z < (∞ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 Z).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u j))).trans_lt enorm_lt_top
  have hf₁ := modeSourceNorm_phaseModeDerivative_lt_top 0 i 1 hZ hZ₂
  have hf := phaseModeDerivative_measurable 0 i hZ
  have hdf φ : HasDerivAt f (df φ) φ := hasDerivAt_evalMode_angular_re hf hf₁ φ x
  have hfper : Function.Periodic f P := fun φ =>
    congrArg Complex.re (periodic_evalMode 0 (phaseModeDerivative 0 i Z) x φ)
  have hOsc := abs_sub_carrierPhaseMean_le hP (show 0 ≤ M / Q by positivity)
    hfper hdf (fun φ => (le_div_iff₀ hQ).mpr (by
      rw [mul_comm, ← abs_of_pos hQ, ← abs_mul]
      exact hAngle φ)) θ
  have hMean := abs_reachedConfigSpatialMean_le s n hs Q x i a u j v₀ hFlow hR₀ hR
  calc
    |f θ| ≤ |f θ - carrierPhaseMean P f| + |carrierPhaseMean P f| := by
      simpa only [sub_add_cancel] using abs_add_le (f θ - carrierPhaseMean P f) (carrierPhaseMean P f)
    _ ≤ M / Q * P + (carrierReachedMeanRate n u + R₀) := by
      exact add_le_add hOsc hMean
    _ = _ := by dsimp only [P]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
