import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadSpeedDilate

/-! The exact kick center and free flight in laboratory amplitudes. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private flight_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private flight_dilate from QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
open private opening_dilate_one from QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadSpeedDilate

set_option autoImplicit false

/-- In laboratory coordinates the kick center is the scale-one center. -/
theorem broad_lab_kick {c : Constants} (A : Shear c) {l : ℝ} (hl : 0 < l) (f : Amp) :
    dilate l (l • responseLargeKickCenterLabel A hl f) =ᵐ[volume]
      responseLargeKickCenterLabel A (show (0:ℝ) < 1 from zero_lt_one) (dilate l (l • f)) := by
  let g := dilate l (l • f)
  let w := (A.form (shift g)).drift (-1 / c.hbar)
  let U := dilationFrame hl
  let I := dilationFrame (L := 1) zero_lt_one
  have hScale : l • responseLargeKickCenterLabel A hl f = l • f + configuration (U.symm w) := by
    change (l : ℂ) • (f + (l⁻¹ : ℂ) • configuration (U.symm w)) =
      (l : ℂ) • f + configuration (U.symm w)
    rw [smul_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne'), one_smul]
  have hDrift := (dilationFrame_configuration hl (U.symm w)).symm
  rw [show dilationFrame hl (U.symm w) = w from U.apply_symm_apply w] at hDrift
  have hUnit := dilationFrame_configuration (L := 1) zero_lt_one (I.symm w)
  rw [show dilationFrame (L := 1) zero_lt_one (I.symm w) = w from I.apply_symm_apply w,
    opening_dilate_one] at hUnit
  have hOne :
      responseLargeKickCenterLabel A (L := 1) zero_lt_one g = g + configuration (I.symm w) := by
    simp only [responseLargeKickCenterLabel, Complex.ofReal_one, inv_one, one_smul,
      opening_dilate_one, I, w]
  change dilate l (l • responseLargeKickCenterLabel A hl f) =ᵐ[volume]
    responseLargeKickCenterLabel A (L := 1) zero_lt_one g
  rw [hScale, dilate_add_amp, hOne]
  filter_upwards [hDrift.trans hUnit] with k hk
  exact congrArg (fun x => g k + x) hk

/-- The duration of a free flight in laboratory coordinates is multiplied by
the dilation factor. -/
theorem broad_lab_flight {l : ℝ} (hl : 0 < l) (t : ℝ) (f : Amp) :
    dilate l (l • freeFlight t f) = freeFlight (l*t) (dilate l (l • f)) := by
  change dilate l ((l : ℂ) • freeFlight t f) = freeFlight (l*t) (dilate l ((l : ℂ) • f))
  rw [← flight_smul, ← flight_dilate hl]

end QG.Scalar.Dynamics.Radiation
