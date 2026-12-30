import QG.Scalar.Fields.Flight.Optics.FlightWavePair
import QG.Scalar.Fields.Flight.Optics.FlightRadialCore

/-! The tested wave quadratures assemble into a continuous complex-linear operator. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_wave_linear (c : Constants) (T : Tangent)
    (r : Label → Lp ℂ 2 (volume : Measure ℝ))
    (U V : flightRadialCore → QG.Scalar.Laboratory.FaceOneBody)
    (h : ∀ y : flightRadialCore, FlightWavePair c T (fun w => ⟪r w,y.val⟫_ℂ) (U y) (V y))
    {M : ℝ} (hM : ∀ y, ‖U y‖ ≤ M * ‖y‖ ∧ ‖V y‖ ≤ M * ‖y‖) :
    ∃ K : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] QG.Scalar.Laboratory.FaceOneBody,
      ∀ y : flightRadialCore, K y.val = U y + Complex.I • V y := by
  have hUadd (x y : flightRadialCore) : U (x + y) = U x + U y := by
    apply flight_wave_unique c T
    intro w
    simp only [(h (x + y) w).1, Submodule.coe_add, inner_add_right,
      Complex.add_re, Complex.add_im, mul_add, (h x w).1, (h y w).1]
  have hVadd (x y : flightRadialCore) : V (x + y) = V x + V y := by
    apply flight_wave_unique c T
    intro w
    simp only [(h (x + y) w).2, Submodule.coe_add, inner_add_right,
      Complex.add_im, mul_add, (h x w).2, (h y w).2]
  have hTestSmul (w : Label) (t : ℝ) (X : QG.Scalar.Laboratory.FaceOneBody) :
      (⟪stationWaveTest c T w, (t : ℂ) • X⟫_ℂ).im =
        t * (⟪stationWaveTest c T w, X⟫_ℂ).im := by
    rw [inner_smul_right (stationWaveTest c T w) X (t : ℂ), Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hUsmul (a : ℂ) (y : flightRadialCore) :
      U (a • y) = (a.re : ℂ) • U y - (a.im : ℂ) • V y := by
    apply flight_wave_unique c T
    intro w
    simp only [(h (a • y) w).1, Submodule.coe_smul, inner_smul_right, inner_sub_right,
      Complex.mul_re, Complex.sub_im, hTestSmul]
    linear_combination -a.re * (h y w).1 + a.im * (h y w).2
  have hVsmul (a : ℂ) (y : flightRadialCore) :
      V (a • y) = (a.im : ℂ) • U y + (a.re : ℂ) • V y := by
    apply flight_wave_unique c T
    intro w
    simp only [(h (a • y) w).2, Submodule.coe_smul, inner_smul_right, inner_add_right,
      Complex.add_im, Complex.mul_im, hTestSmul]
    linear_combination -a.im * (h y w).1 - a.re * (h y w).2
  let A : flightRadialCore →ₗ[ℂ] QG.Scalar.Laboratory.FaceOneBody :=
    { toFun := fun y => U y + Complex.I • V y
      map_add' := fun x y => by
        rw [hUadd, hVadd, smul_add, add_add_add_comm]
      map_smul' := fun a y => by
        change U (a • y) + Complex.I • V (a • y) = a • (U y + Complex.I • V y)
        have hRe : (a.re : ℂ) + Complex.I * (a.im : ℂ) = a := by
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        have hIm : -(a.im : ℂ) + Complex.I * (a.re : ℂ) = a * Complex.I := by
          apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
        rw [hUsmul, hVsmul, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          sub_eq_add_neg, ← neg_smul (a.im : ℂ) (V y), add_add_add_comm,
          ← add_smul, ← add_smul, hRe, hIm] }
  apply flight_radial_extend A (M := 2 * M)
  intro y
  change ‖U y + Complex.I • V y‖ ≤ (2 * M) * ‖y‖
  calc
    _ ≤ ‖U y‖ + ‖Complex.I • V y‖ := norm_add_le _ _
    _ = ‖U y‖ + ‖V y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ M * ‖y‖ + M * ‖y‖ := add_le_add (hM y).1 (hM y).2
    _ = (2 * M) * ‖y‖ := by ring

end QG.Scalar.Fields
