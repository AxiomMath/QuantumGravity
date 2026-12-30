import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalMeanBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierEnvelopeMultiplierPrices

/-! Ordinary and angular rows of the same unshifted carrier readout. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private cutPrice_finite cutDensity_measurable from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private hasDerivAt_evalMode_angular from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierEnvelopeMultiplierPrices

/-- The ordinary phase derivative has only the integer angular frequency. -/
def angularModeDerivative (f : ModeDensity) : ModeDensity :=
  fun l k => (Complex.I * (l : ℂ)) * f l k

private theorem angularModeDerivative_measurable {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (l : ℤ) : Measurable (angularModeDerivative f l) :=
  measurable_const.mul (hf l)

theorem modeSourceNorm_angularModeDerivative_le {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm 0 1 (angularModeDerivative f) ≤ modeSourceNorm 1 1 f := by
  apply ENNReal.tsum_le_tsum
  intro l
  refine eLpNorm_mono (weightedMode_measurable
    (angularModeDerivative_measurable hf l).aestronglyMeasurable) fun k => ?_
  rw [norm_weightedMode,norm_weightedMode]
  simp only [angularModeDerivative,norm_mul,Complex.norm_I,one_mul,← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs,auxModeWeight,pow_zero,pow_one,one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hl : |(l : ℝ)| ≤ Real.sqrt (1 + (l : ℝ)^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  exact hl.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (QG.Geometry.one_le_bracket _))

theorem phaseModeDerivative_lifted_eq (Q : ℝ) (i : Axis) (f : ModeDensity) :
    phaseModeDerivative Q i f = phaseModeDerivative 0 i f +
      (fun l k => ((if i = 2 then Q else 0 : ℝ) : ℂ) * angularModeDerivative f l k) := by
  funext l k
  simp only [phaseModeDerivative,auxModeMultiplier_eq_shifted,angularModeDerivative,
    Pi.add_apply,shiftedFrequency,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,zero_mul]
  by_cases h : i = 2
  · simp [h,axis]
    ring
  · simp [h,axis]

/-- The unshifted Fourier synthesis of the lifted rate derivative is
the ordinary spatial row plus the longitudinal angular row. -/
theorem evalMode_liftedDerivative_unshifted_eq {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₁ : modeSourceNorm 1 1 f < ∞) (Q θ : ℝ) (x : Space3) (i : Axis) :
    evalMode 0 (phaseModeDerivative Q i f) θ x =
      evalMode 0 (phaseModeDerivative 0 i f) θ x +
        ((if i = 2 then Q else 0 : ℝ) : ℂ) * evalMode 0 (angularModeDerivative f) θ x := by
  let c : ℂ := ((if i = 2 then Q else 0 : ℝ) : ℂ)
  let g : ModeDensity := fun l k => c * angularModeDerivative f l k
  have hg l : Measurable (g l) := measurable_const.mul (angularModeDerivative_measurable hf l)
  have h0 := (modeSourceNorm_phaseModeDerivative_le 0 i 0 hf).trans_lt
    (ENNReal.mul_lt_top enorm_lt_top h₁)
  have hG : modeSourceNorm 0 1 g < ∞ := by
    rw [modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top ((modeSourceNorm_angularModeDerivative_le hf).trans_lt h₁)
  rw [phaseModeDerivative_lifted_eq, evalMode_add 0 θ x
    (fun l => (phaseModeDerivative_measurable 0 i hf l).aestronglyMeasurable)
    (fun l => (hg l).aestronglyMeasurable) h0 hG, evalMode_const_mul]

/-- The lifted rate density in the exact uncompressed acceleration is
the sum of the ordinary derivative of the original cutoff rate
and the angular derivative multiplied by the carrier. -/
theorem evalMode_sourceRateDerivative_unshifted_eq (s n : ℕ) (Q θ : ℝ) (x : Space3)
    (u : CylinderReducedState) (i : Axis) (k : ReducedRate) :
    let f : ModeDensity := fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)
    evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u i k)) θ x =
      evalMode 0 (phaseModeDerivative 0 i f) θ x +
        ((if i = 2 then Q else 0 : ℝ) : ℂ) * evalMode 0 (angularModeDerivative f) θ x := by
  intro f
  unfold sourceRateDerivative
  rw [evalMode_congr_ae 0 θ x (fun l => (cylinderCutToRate_density s n
    (cylinderCutDerivative Q n i (u (.inr k))) l)),
    ← cylinderCutReadout_apply, cylinderCutReadout_cutDerivative]
  exact evalMode_liftedDerivative_unshifted_eq (cutDensity_measurable n (u (.inr k)))
    (cutPrice_finite 1 n (u (.inr k))).1 Q θ x i

/-- The angular derivative in the unshifted forcing proof is the
ordinary derivative of the real Fourier synthesis in its phase input. -/
theorem hasDerivAt_evalMode_angular_re {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₁ : modeSourceNorm 1 1 f < ∞) (θ : ℝ) (x : Space3) :
    HasDerivAt (fun φ => (evalMode 0 f φ x).re) (evalMode 0 (angularModeDerivative f) θ x).re θ :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_evalMode_angular hf h₁ θ x)

open private modeConjugateSymmetric_configurationSources modeConjugateSymmetric_rate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

/-- All pointwise value and angular derivative identities in the mean
forcing come from the same real reached configuration and cutoff rates. -/
theorem carrierReachedMean_envelopeRows (s n : ℕ) (hs : 0 < s) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (hA : ∀ k, ModeConjugateSymmetric (sourceDensity s (a k))) (hu : u.FourierReal) :
    let Z := fun k => sourceDensity s (configurationSources s n a u k)
    let U := fun (k : ReducedRate) (l : ℤ) (ξ : Space3) => cylinderCut n (u (.inr k)) (l,ξ)
    let z := fun (y : Space3) (θ : ℝ) k => (evalMode 0 (Z k) θ y).re
    let dz := fun (y : Space3) (θ : ℝ) k => (evalMode 0 (angularModeDerivative (Z k)) θ y).re
    let w := fun (y : Space3) (θ : ℝ) k => (evalMode 0 (U k) θ y).re
    let m := fun (y : Space3) (θ : ℝ) i b => (evalMode 0 (phaseModeDerivative 0 i (U (b,j))) θ y).re
    let dw := fun (y : Space3) (θ : ℝ) b => (evalMode 0 (angularModeDerivative (U (b,j))) θ y).re
    (∀ y θ k, evalMode 0 (Z k) θ y = (z y θ k : ℂ)) ∧
    (∀ y θ k, evalMode 0 (intersectionDensity s (sourceRate s n u k)) θ y = (w y θ k : ℂ)) ∧
    (∀ y θ i b, evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ y =
      ((m y θ i b + if i = 2 then Q * dw y θ b else 0 : ℝ) : ℂ)) ∧
    (∀ y θ, HasDerivAt (z y) (dz y θ) θ) ∧
    (∀ y θ b, HasDerivAt (fun φ => w y φ (b,j)) (dw y θ b) θ) := by
  intro Z U z dz w m dw
  have hZ (y : Space3) (θ : ℝ) (k : ReducedComponent) : evalMode 0 (Z k) θ y = (z y θ k : ℂ) :=
    evalMode_eq_ofReal_re (modeConjugateSymmetric_configurationSources s n a hA u hu k) θ y
  have hW (y : Space3) (θ : ℝ) (k : ReducedRate) :
      evalMode 0 (intersectionDensity s (sourceRate s n u k)) θ y = (w y θ k : ℂ) := by
    have h := evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n (u (.inr k)) (hu _)) (Q := 0) θ y
    exact h.trans (congrArg (fun g : ℂ => (g.re : ℂ))
      (evalMode_congr_ae 0 θ y (cylinderCutToRate_density s n (u (.inr k)))))
  have hLift (y : Space3) (θ : ℝ) (i : Axis) (b : Index) :
      evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ y =
      ((m y θ i b + if i = 2 then Q * dw y θ b else 0 : ℝ) : ℂ) := by
    let d := cylinderCutDerivative Q n i
    let v := u (.inr (b,j))
    have hd : cylinderRealityReflection (d v) = d v :=
      (cylinderRealityReflection_cutDerivative Q n i v).trans (congrArg d (hu (.inr (b,j))))
    refine (evalMode_eq_ofReal_re (modeConjugateSymmetric_rate s n (d v) hd) (Q := 0) θ y).trans ?_
    apply congrArg Complex.ofReal
    have hr := congrArg Complex.re (evalMode_sourceRateDerivative_unshifted_eq s n Q θ y u i (b,j))
    change (evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ y).re =
      m y θ i b + if i = 2 then Q * dw y θ b else 0
    rw [hr]
    by_cases h : i = 2 <;> simp [h,m,dw,U,Complex.mul_re]
  refine ⟨hZ,hW,hLift,fun y θ => hasDerivAt_pi.mpr ?_,fun y θ b => ?_⟩
  · intro k
    have hf := sourceDensity_measurable s (configurationSources s n a u k)
    have h₁ := ((modeSourceNorm_order_mono hs 1 (Z k)).trans_eq
      (modeSourceNorm_sourceDensity s (configurationSources s n a u k))).trans_lt enorm_lt_top
    exact hasDerivAt_evalMode_angular_re hf h₁ θ y
  · exact hasDerivAt_evalMode_angular_re (cutDensity_measurable n (u (.inr (b,j))))
      (cutPrice_finite 1 n (u (.inr (b,j)))).1 θ y

end QG.Scalar.Geometry.AuxiliaryPrice
