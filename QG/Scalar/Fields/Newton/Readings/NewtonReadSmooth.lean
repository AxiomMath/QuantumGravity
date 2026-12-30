import QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Smoothness of the ordered readouts on the five additive coordinates. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open Scattering
open private orderedVector from QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

private theorem newtonRead_coordinate_smooth (i : Fin 5) :
    ContDiff ℝ ∞ (fun p : Fin 5 → ℝ => p i) :=
  contDiff_apply ℝ ℝ i

private theorem newtonRead_momentum_sq_smooth :
    ContDiff ℝ ∞ (fun p => (newtonOrderedPoint p).2.1 ^ 2) := by
  have hSq (p : Fin 5 → ℝ) :
      (newtonOrderedPoint p).2.1 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
    change ‖orderedVector p‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rfl
  simp only [hSq]
  exact (((newtonRead_coordinate_smooth 1).pow 2).add
    ((newtonRead_coordinate_smooth 2).pow 2)).add ((newtonRead_coordinate_smooth 3).pow 2)

private theorem newtonRead_deficit_smooth (a : ℝ) :
    ContDiff ℝ ∞ (fun p : Fin 5 → ℝ =>
      (p 0 ^ 2 - (newtonOrderedPoint p).2.1 ^ 2) / a ^ 2) :=
  (((newtonRead_coordinate_smooth 0).pow 2).sub newtonRead_momentum_sq_smooth).div_const _

private theorem newtonRead_angle_smooth (a : ℝ) :
    ContDiff ℝ ∞ (trialOrderedMeasuredAngle a ∘ newtonOrderedPoint) := by
  unfold Function.comp trialOrderedMeasuredAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (newtonRead_deficit_smooth a)).sub contDiff_const))

/-- The sine uses the polynomial squared momentum, so it is smooth
also at zero momentum. -/
theorem newton_ordered_sine_smooth (a : ℝ) :
    ContDiff ℝ ∞ (trialOrderedSineSymbol a ∘ newtonOrderedPoint) :=
  Real.contDiff_sin.comp (newtonRead_angle_smooth a)

/-- The cosine of the same ordered angle is smooth on all five coordinates. -/
theorem newton_ordered_cosine_smooth (a : ℝ) :
    ContDiff ℝ ∞ (trialOrderedCosineSymbol a ∘ newtonOrderedPoint) :=
  Real.contDiff_cos.comp (newtonRead_angle_smooth a)

/-- The ordered defect is a smooth transition of the polynomial deficit. -/
theorem newton_ordered_defect_smooth (a h : ℝ) :
    ContDiff ℝ ∞ (trialOrderedDefectSymbol a h ∘ newtonOrderedPoint) := by
  unfold Function.comp trialOrderedDefectSymbol
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (newtonRead_deficit_smooth a)).sub contDiff_const)

/-- The subtraction readout depends smoothly on the reserve coordinate. -/
theorem newton_ordered_subtraction_smooth (a : ℝ) :
    ContDiff ℝ ∞ (trialOrderedSubtractionSymbol a ∘ newtonOrderedPoint) := by
  unfold Function.comp trialOrderedSubtractionSymbol softLambda
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (newtonRead_coordinate_smooth 4)).div_const a).sub contDiff_const)

/-- The length readout uses the squared momentum and a strictly positive
floor under its square root. -/
theorem newton_ordered_length_smooth {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ContDiff ℝ ∞ (trialOrderedLengthSymbol a h ∘ newtonOrderedPoint) := by
  let b (p : Fin 5 → ℝ) := 1 - Real.smoothTransition (p 0 / (4 * a) - 1)
  let v (p : Fin 5 → ℝ) := b p * p 0
  let Q (p : Fin 5 → ℝ) := b p ^ 2 * (newtonOrderedPoint p).2.1 ^ 2 + (a / h ^ 2) ^ 2
  have hb : ContDiff ℝ ∞ b := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((newtonRead_coordinate_smooth 0).div_const (4 * a)).sub contDiff_const))
  have hv : ContDiff ℝ ∞ v := hb.mul (newtonRead_coordinate_smooth 0)
  have hQ : ContDiff ℝ ∞ Q := ((hb.pow 2).mul newtonRead_momentum_sq_smooth).add contDiff_const
  have hPositive (p : Fin 5 → ℝ) : 0 < Q p :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (pow_pos (div_pos ha (pow_pos hh 2)) 2)
  have he : trialOrderedLengthSymbol a h ∘ newtonOrderedPoint =
      fun p => v p ^ 2 * (v p - Real.sqrt (Q p)) := by
    funext p
    change v p ^ 2 * (v p - Real.sqrt ((b p * (newtonOrderedPoint p).2.1) ^ 2 + (a / h ^ 2) ^ 2)) = _
    simp only [Q, mul_pow]
  rw [he]
  exact (hv.pow 2).mul (hv.sub (hQ.sqrt (fun p => (hPositive p).ne')))

end QG.Scalar.Fields
