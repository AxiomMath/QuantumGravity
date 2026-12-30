import QG.Scalar.Fields.Newton.Spin.NewtonStationaryScale
import QG.Scalar.Integration.Calibration.StationaryScaleDerivative

/-! Uniform order-two ball control along the dilation from one to the active scale. -/

open Set

namespace QG.Scalar.Fields

open ScalarModel QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (dilatedEnergy weighted_amplitude_of_X x_add x_smul xNorm_add_le xNorm_smul)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private xWeight_zero x_zero xWeight_dilatedEnergy_two from QG.Scalar.Integration.Calibration.StationaryScaleDerivative

set_option autoImplicit false

/-- The free-energy bound controls the unweighted term throughout the
dilation interval, while dilation decreases the quadratic Fourier term. -/
theorem newton_scale_ball {c : Constants} {a : ℝ} (ha : 0 < a)
    {y : Amp} (hy : X 2 y) (hY : xNorm 2 y ≤ Real.sqrt (c.mass * a) / 4)
    {s : ℝ} (hs : 1 ≤ s) (hu : s * normAmp y ^ 2 ≤ 2 * (c.mass * a)) :
    ∀ t ∈ Icc 1 s, xNorm 2 (dilatedEnergy t y) ≤ 3 * Real.sqrt (c.mass * a) := by
  have hma : 0 < c.mass * a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  have hyA := (amplitude_norm_of_order hy).1
  let w := xWeight 2 y - y
  have hw : Amplitude w ∧ normAmp w ≤ xNorm 2 y := by
    have hw_eq : w = weightedAmp y (fun k => ‖k‖ ^ 2) := by
      funext k i
      simp only [w, xWeight, weightedAmp, Pi.sub_apply, Pi.smul_apply, bracket,
        Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k‖ ^ 2), Complex.real_smul,
        Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hw_eq]
    have h := weighted_amplitude_of_X hy (w := fun k => ‖k‖ ^ 2) (B := 1) (by fun_prop)
      (fun k => by
        rw [abs_of_nonneg (sq_nonneg _), one_mul, bracket, Real.sq_sqrt (by positivity)]
        exact le_add_of_nonneg_left zero_le_one)
    simpa only [one_mul] using h
  have hfree : Real.sqrt s * normAmp y ≤ 2 * Real.sqrt (c.mass * a) := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hs), mul_pow, Real.sq_sqrt hma.le]
    change s * normAmp y ^ 2 ≤ 2 ^ 2 * (c.mass * a)
    nlinarith only [hu, hma]
  intro t ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht.1
  have hquad : Real.sqrt t * t⁻¹ ^ 2 ≤ 1 := by
    have hroot : Real.sqrt t ≤ t := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) ht₀.le).mp
      rw [Real.sq_sqrt ht₀.le]
      exact le_self_pow₀ ht.1 (by decide)
    calc
      _ ≤ t * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hroot (sq_nonneg _)
      _ = t⁻¹ := by rw [pow_two, ← mul_assoc, mul_inv_cancel₀ ht₀.ne', one_mul]
      _ ≤ 1 := inv_le_one_of_one_le₀ ht.1
  have hdy := x_zero (dilate_valid ht₀ hyA)
  have hdw := x_zero (dilate_valid ht₀ hw.1)
  have hsum := x_add hdy (x_smul (t⁻¹ ^ 2) hdw)
  have hbound : xNorm 0 (dilate t y + t⁻¹ ^ 2 • dilate t w) ≤
      normAmp y + t⁻¹ ^ 2 * normAmp w := by
    calc
      _ ≤ xNorm 0 (dilate t y) + xNorm 0 (t⁻¹ ^ 2 • dilate t w) :=
        xNorm_add_le hdy (x_smul (t⁻¹ ^ 2) hdw)
      _ = _ := by
        rw [xNorm_smul _ hdw, abs_of_nonneg (sq_nonneg _)]
        simp only [xNorm, xWeight_zero, normAmp, dilate_pair ht₀]
  calc
    xNorm 2 (dilatedEnergy t y) = xNorm 0 (Real.sqrt t • (dilate t y + t⁻¹ ^ 2 • dilate t w)) := by
      simp only [xNorm, xWeight_dilatedEnergy_two ht₀, w, xWeight_zero]
    _ ≤ Real.sqrt t * (normAmp y + t⁻¹ ^ 2 * normAmp w) := by
      rw [xNorm_smul _ hsum, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
    _ = Real.sqrt t * normAmp y + (Real.sqrt t * t⁻¹ ^ 2) * normAmp w := by ring
    _ ≤ 2 * Real.sqrt (c.mass * a) + xNorm 2 y :=
      add_le_add ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (Real.sqrt_nonneg _)).trans hfree)
        ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hquad).trans hw.2)
    _ ≤ 3 * Real.sqrt (c.mass * a) := by linarith only [hY, Real.sqrt_nonneg (c.mass * a)]

/-- The small input and free-energy cap suffice to apply stationary scaling
along the entire orbit up to the active scale. -/
theorem newton_stationary_scale_of_bounds {c : Constants} (E : StationaryEnergy c)
    {a : ℝ} (ha : 0 < a) {y : Amp} (hy : SmoothEnergy y)
    (hY : xNorm 2 y ≤ Real.sqrt (c.mass * a) / 4)
    {s : ℝ} (hs : 1 ≤ s) (hu : s * normAmp y ^ 2 ≤ 2 * (c.mass * a))
    (hradius : 3 * Real.sqrt (c.mass * a) < E.radius) :
    E.e (coordinates 2 (dilatedEnergy s y)) = s * E.e (coordinates 2 y) := by
  apply newton_stationary_scale E hy hs
  intro t ht
  exact ⟨(dilatedEnergy_X_of_pos (zero_lt_one.trans_le ht.1) (hy 2)).1,
    (newton_scale_ball (c := c) ha (hy 2) hY hs hu t ht).trans_lt hradius⟩

end QG.Scalar.Fields
