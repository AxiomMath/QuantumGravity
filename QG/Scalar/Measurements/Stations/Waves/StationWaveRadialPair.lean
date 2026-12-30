import QG.Scalar.Measurements.Stations.Waves.StationWaveComplex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The radial imaginary pairing and the two real forcing costs. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The imaginary pairing of the cutoff advanced field against the input
equals the difference of the real cross pairings. Each real forcing cost
is bounded by the squared norm of the original input. -/
theorem stationWaveRadialPair {R : ℝ} (hR : 0 < R) (Y Z χ : ℝ → ℝ)
    (hχ : ∀ x, |χ x| ≤ 1) (hOff : ∀ x, R ≤ x → χ x = 0) (w : ℝ → ℂ)
    (hc : Continuous χ) (hw : Continuous w)
    {U F : Lp ℂ 2 (volume : Measure ℝ)}
    (hU : ⇑U =ᵐ[volume] fun x : ℝ => if 0 < x then
      χ x • ((Y x:ℂ) + Complex.I * (Z x:ℂ)) else 0)
    (hF : ⇑F =ᵐ[volume] w) :
    let f := fun x : ℝ => if 0 < x then χ x * (w x).re else 0
    let g := fun x : ℝ => if 0 < x then χ x * (w x).im else 0
    (⟪U,F⟫_ℂ).im = (∫ x in (0:ℝ)..R, Y x * g x - Z x * f x) ∧
      (∫ x in (0:ℝ)..R, (f x)^2) ≤ ‖F‖^2 ∧ (∫ x in (0:ℝ)..R, (g x)^2) ≤ ‖F‖^2 := by
  intro f g
  constructor
  · have hPair : (fun x : ℝ => (⟪U x,F x⟫_ℂ).im) =ᵐ[volume]
        fun x => Y x * g x - Z x * f x := by
      filter_upwards [hU, hF] with x hUx hFx
      rw [hUx, hFx]
      by_cases hx : 0 < x
      · simp [f, g, hx, RCLike.inner_apply, Complex.real_smul, Complex.mul_im,
          Complex.mul_re, Complex.add_re, Complex.add_im]
        ring
      · simp [f, g, hx]
    rw [L2.inner_def, ← RCLike.im_eq_complex_im, ← integral_im (L2.integrable_inner U F)]
    simp only [RCLike.im_eq_complex_im]
    rw [integral_congr_ae hPair, intervalIntegral.integral_of_le hR.le]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_cases hx₀ : 0 < x
    · have hxR : R ≤ x := le_of_not_ge (fun h => hx ⟨hx₀, h⟩)
      simp [f, g, hOff x hxR]
    · simp [f, g, hx₀]
  · have hMem : MemLp w 2 volume := (Lp.memLp F).ae_eq hF
    have hInt : Integrable (fun x => ‖w x‖^2) volume :=
      (memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).mp hMem
    have hNorm : (∫ x, ‖w x‖^2) = ‖F‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner F F)]
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      rw [← hx]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (F x)
    have hBound (c : ℂ → ℝ) (hCont : Continuous c) (hAbs : ∀ z, |c z| ≤ ‖z‖) :
        (∫ x in (0:ℝ)..R, (if 0 < x then χ x * c (w x) else 0)^2) ≤ ‖F‖^2 := by
      have hLocal : IntervalIntegrable (fun x => (χ x * c (w x))^2) volume 0 R :=
        ((hc.mul (hCont.comp hw)).pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_of_le hR.le, ← hNorm]
      calc
        _ = ∫ x in Ioc (0:ℝ) R, (χ x * c (w x))^2 := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro x hx
          simp only [ite_eq_left hx.1]
        _ ≤ ∫ x in Ioc (0:ℝ) R, ‖w x‖^2 := by
          apply setIntegral_mono_on hLocal.1 hInt.integrableOn measurableSet_Ioc
          intro x _
          rw [sq_le_sq, abs_mul, abs_of_nonneg (norm_nonneg _)]
          exact (mul_le_mul_of_nonneg_right (hχ x) (abs_nonneg _)).trans
            (by simpa only [one_mul] using hAbs (w x))
        _ ≤ _ := setIntegral_le_integral hInt (ae_of_all _ fun x => sq_nonneg ‖w x‖)
    exact ⟨hBound Complex.re Complex.continuous_re Complex.abs_re_le_norm,
      hBound Complex.im Complex.continuous_im Complex.abs_im_le_norm⟩

end QG.Scalar.Measurements.Stations
