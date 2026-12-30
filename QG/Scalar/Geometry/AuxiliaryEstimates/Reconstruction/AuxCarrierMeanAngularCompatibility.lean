import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanFourierRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout

/-! Exact angular compatibility with the unprojected entrance in the
physical mean forcing calculation. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

/-- The angular jet of the actual reached configuration is the projected
physical longitudinal rate minus its ordinary spatial derivative, plus
the discarded entrance derivative. The same cutoff and entrance are
used on both sides. -/
theorem carrierReachedMean_angular_compatibility (s n : ℕ) (hs : 0 < s)
    (Q θ : ℝ) (x : Space3) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (j : ReducedComponent) (v₀ : CylinderL2)
    (hFlow : u (.inr (((2 : Axis).succ),j)) =
      cylinderCut n v₀ + cylinderCutDerivative Q n 2 (u (.inl j))) :
    let Z := sourceDensity s (configurationSources s n a u j)
    let G := (cylinderCutReadout n 0 θ x (u (.inr (((2 : Axis).succ),j)))).re
    let X := (evalMode 0 (phaseModeDerivative 0 2 Z) θ x).re
    let R := (evalMode 0 (phaseModeDerivative Q 2 (sourceDensity s (a j))) θ x).re -
      (cylinderCutReadout n 0 θ x v₀).re
    Q * (evalMode 0 (angularModeDerivative Z) θ x).re = G - (X - R) := by
  intro Z G X R
  let φ := θ - Q * x 2
  have hShift (f : ModeDensity) : evalMode Q f φ x = evalMode 0 f θ x := by
    simpa only [φ,zero_mul,add_zero] using evalMode_change_carrier Q 0 θ x f
  have hA := ((modeSourceNorm_order_mono hs 1 (sourceDensity s (a j))).trans_eq
    (modeSourceNorm_sourceDensity s (a j))).trans_lt enorm_lt_top
  have hZ := ((modeSourceNorm_order_mono hs 1 Z).trans_eq
    (modeSourceNorm_sourceDensity s (configurationSources s n a u j))).trans_lt enorm_lt_top
  have hm := sourceDensity_measurable s (configurationSources s n a u j)
  have hi := phaseFrequencyIntegrable_of_modeNorm hm ((modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 Z).trans_lt hZ)
  have hMom := phaseFrequency_firstMoment Q hm hZ
  have hz := ((contDiff_one_evalMode Q φ hm hi hMom).differentiable one_ne_zero x).hasFDerivAt
  have hLine := (Complex.reCLM.hasFDerivAt.comp x hz).hasLineDerivAt (v := axis 2)
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    fderiv_evalMode_apply_axis Q φ x 2 hm hi hMom] at hLine
  have hExact := hasLineDerivAt_reachedConfigurationReadout s n Q φ x a u 2 j v₀ hA hFlow
  have hEq := hLine.unique hExact
  simp only [cylinderCutReadout_apply, hShift] at hEq
  have hRate : (evalMode 0 (phaseModeDerivative Q 2 Z) θ x).re = G + R := by
    simpa only [G,R,cylinderCutReadout_apply] using hEq
  have hSplit := congrArg Complex.re (evalMode_liftedDerivative_unshifted_eq hm hZ Q θ x (2 : Axis))
  have hOrd : (evalMode 0 (phaseModeDerivative Q 2 Z) θ x).re =
      X + Q * (evalMode 0 (angularModeDerivative Z) θ x).re := by
    simpa only [X, eq_self, ite_true, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hSplit
  linarith only [hRate,hOrd]

end QG.Scalar.Geometry.AuxiliaryPrice
