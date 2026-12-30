import QG.ScalarModel.Oscillators

/-! A variable-width Gaussian on the output frequency plane.
Changing the width deforms the mass by a spatial divergence. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

def flightFrameTimeWidth (ξ : Space3) : ℝ :=
  Real.sqrt (Real.sqrt (1+‖ξ‖^2))

def flightFrameTimeScale (t : ℝ) (ξ : Space3) : ℝ :=
  1 + t * (flightFrameTimeWidth ξ - 1)

def flightFrameTimeGrad (ξ : Space3) (i : Axis) : ℝ :=
  ξ i / (2 * (flightFrameTimeWidth ξ)^3)

def flightFrameTimeBell (k : Space3) (t : ℝ) (ξ : Space3) : ℝ :=
  let s := flightFrameTimeScale t ξ
  Real.exp (-‖k-ξ‖^2 / (2*s^2)) / s^3

def flightFrameTimeMass (k : Space3) (t : ℝ) (ξ : Space3) : ℝ :=
  let s := flightFrameTimeScale t ξ
  let a := ∑ i : Axis, flightFrameTimeGrad ξ i * (k-ξ) i
  flightFrameTimeBell k t ξ * (1 + t*a/s)

def flightFrameTimeFlux (k : Space3) (t : ℝ) (i : Axis) (ξ : Space3) : ℝ :=
  flightFrameTimeBell k t ξ *
    ((flightFrameTimeWidth ξ-1) / flightFrameTimeScale t ξ) * (k-ξ) i

def flightFrameTimeSlope (k : Space3) (t : ℝ) (i : Axis) (ξ : Space3) : ℝ :=
  let s := flightFrameTimeScale t ξ
  let a := (k-ξ) i
  let g := flightFrameTimeGrad ξ i
  let h := (flightFrameTimeWidth ξ-1) / s
  flightFrameTimeBell k t ξ *
    (((a/s^2 + (‖k-ξ‖^2/s^2 - 3)*(t*g/s))*h + g/s^2)*a - h)

theorem flightFrameTimeWidth.one (ξ : Space3) : 1 ≤ flightFrameTimeWidth ξ :=
  Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))

theorem flightFrameTimeScale.one {t : ℝ} (ht : 0 ≤ t) (ξ : Space3) :
    1 ≤ flightFrameTimeScale t ξ :=
  le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (flightFrameTimeWidth.one ξ)))

end QG.Scalar.Fields
