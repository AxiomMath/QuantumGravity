import QG.Scalar.Fields.Newton.Readings.HighFlightDifferential
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedLabel
import QG.Scalar.Geometry.Normalization.Vacuum

/-! A fixed-label norm bound for the conjugated tangent generator. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry (x_smul weighted_amplitude_of_X)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newtonSignedLabel)
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

/-- The square-root energy multiplier maps first-order energy amplitudes
to physical amplitudes, with its Planck factor retained. -/
theorem high_toEnergy_one (c : Constants) {y : Amp} (hy : X 1 y) :
    Amplitude (toEnergy c y) ∧ normAmp (toEnergy c y) ≤ Real.sqrt c.hbar * xNorm 1 y := by
  apply weighted_amplitude_of_X hy (by fun_prop)
  intro k
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le, pow_one]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold bracket
  exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (‖k‖ - 1/2)])

/-- The generator on a fixed smooth probe is controlled by the first-order
size of the energy variation after subtracting its free part. -/
theorem high_tangent_test (c : Constants) {p rate : ℝ} {R : ValidAmp → Amp}
    {x : ValidAmp} {y w : Amp} {δ : ℝ} :
    X 1 y → X 1 w →
    newtonSignedLabel c w =ᵐ[volume]
      rate • newtonSignedLabel c y + R ⟨freeFlight p x.val, freeFlight_valid p x.property⟩ →
    xNorm 1 (w - rate • y) ≤ δ →
    ‖ampLp ((-1/c.hbar : ℝ) • highFlightDirection p R x)‖ ≤
      |-1/c.hbar| * Real.sqrt c.hbar * δ := by
  intro hy hw hR hSmall
  let z := w - rate • y
  let f := R ⟨freeFlight p x.val, freeFlight_valid p x.property⟩
  obtain ⟨hz, hzN⟩ := high_toEnergy_one c (x_sub hw (x_smul rate hy))
  have hCombine : newtonSignedLabel c z = newtonSignedLabel c w - rate • newtonSignedLabel c y := by
    funext k
    change Complex.I • (Real.sqrt (c.hbar * ‖k‖) • (w k - rate • y k)) =
      Complex.I • (Real.sqrt (c.hbar * ‖k‖) • w k) -
        rate • (Complex.I • (Real.sqrt (c.hbar * ‖k‖) • y k))
    rw [smul_sub, smul_sub, smul_comm (Real.sqrt (c.hbar * ‖k‖)) rate,
      smul_comm Complex.I rate]
  have hEq : newtonSignedLabel c z =ᵐ[volume] f := by
    rw [hCombine]
    filter_upwards [hR] with k hk
    change (newtonSignedLabel c w) k = (rate • newtonSignedLabel c y) k + f k at hk
    change (newtonSignedLabel c w) k - (rate • newtonSignedLabel c y) k = f k
    rw [hk, add_sub_cancel_left]
  have hSigned : Amplitude (newtonSignedLabel c z) := amplitude_smul Complex.I hz
  have hDirection : Amplitude (highFlightDirection p R x) :=
    freeFlight_valid (-p) (amplitude_of_ae_eq hSigned hEq)
  have hNorm : normAmp (highFlightDirection p R x) ≤ Real.sqrt c.hbar * δ := by
    change normAmp (freeFlight (-p) f) ≤ _
    rw [normAmp_flight, normAmp_ae_eq hEq.symm]
    change normAmp (Complex.I • toEnergy c z) ≤ _
    rw [← ampLp_norm (amplitude_smul _ hz), ampLp_smul _ hz, norm_smul,
      Complex.norm_I, one_mul, ampLp_norm hz]
    exact hzN.trans (mul_le_mul_of_nonneg_left hSmall (Real.sqrt_nonneg _))
  change ‖ampLp (((-1/c.hbar : ℝ) : ℂ) • highFlightDirection p R x)‖ ≤ _
  rw [ampLp_smul _ hDirection, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    ampLp_norm hDirection, mul_assoc]
  exact mul_le_mul_of_nonneg_left hNorm (abs_nonneg _)

end QG.Scalar.Fields
