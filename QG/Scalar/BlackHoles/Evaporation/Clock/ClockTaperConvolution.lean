import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperKernel
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockAgeRetentionLp
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockDelayConvolution
import Mathlib.Analysis.Fourier.Convolution

/-! The convolution kernel of the literal projection onto the smooth
packing plateau, in the original elapsed-time variable. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic (packingTaper scaledPackingTaper scaledPackingTaper_band)
open scoped FourierTransform InnerProductSpace Convolution ContDiff SchwartzMap
open private Bplus_eq_fourier Bplus_continuous from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

namespace QG.Scalar.Evaporation.ClockTaperConvolution

private abbrev scale : ℝ := 2 * Real.pi
private theorem scale_pos : 0 < scale := by unfold scale; positivity

private abbrev taper (s : IdleLaw.Setting) : Wave := fun ξ => scaledPackingTaper s ξ

/-- The extra inverse square root converts the unitary inverse
transform to the time-convolution normalization. -/
def kernel (s : IdleLaw.Setting) : Wave := fun t => Bplus (taper s) t / Real.sqrt scale

private theorem taper_integrable {s : IdleLaw.Setting} (hs : 0 < reserve s) : Integrable (taper s) :=
  ((scaledPackingTaper_band s hs).1.1 0).continuous.integrable_of_hasCompactSupport
    (scaledPackingTaper_band s hs).1.2.1

theorem kernel_continuous {s : IdleLaw.Setting} (hs : 0 < reserve s) : Continuous (kernel s) :=
  (Bplus_continuous (taper_integrable hs)).div_const _

theorem kernel_integrable {s : IdleLaw.Setting} (hs : 0 < reserve s) : Integrable (kernel s) := by
  have hb : Integrable (fun t => ‖Bplus (taper s) t‖) := by
    simpa only [taper, pow_zero, one_mul] using (ClockTaperKernel.packing_kernel_moment hs 0).1
  have hB := Bplus_continuous (taper_integrable hs)
  have hI := (integrable_norm_iff hB.aestronglyMeasurable).mp hb
  exact hI.div_const _

private theorem kernel_eq_inv (s : IdleLaw.Setting) (t : ℝ) :
    kernel s t = (𝓕⁻ (taper s)) (scale⁻¹ * t) / (scale : ℂ) := by
  have ht : -(scale⁻¹ * t) = -t / scale := by ring
  simp only [kernel, Bplus_eq_fourier, Real.fourierInv_eq_fourier_neg, ht, div_div]
  change 𝓕 (taper s) (-t / scale) / ((Real.sqrt scale : ℂ) * Real.sqrt scale) =
    𝓕 (taper s) (-t / scale) / (scale : ℂ)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt scale_pos.le]

/-- Fourier multiplication by the actual taper. The argument uses
radians per unit physical age, converted from the Fourier library. -/
theorem fourier_kernel {s : IdleLaw.Setting} (hs : 0 < reserve s) (ξ : ℝ) :
    𝓕 (kernel s) ξ = taper s (scale * ξ) := by
  let f := taper s
  let F : 𝓢(ℝ, ℂ) := ((scaledPackingTaper_band s hs).1.2.1 : HasCompactSupport f).toSchwartzMap
      (contDiff_infty.mpr (fun n => (scaledPackingTaper_band s hs).1.1 n))
  have hFourier : Integrable (𝓕 f) := (𝓕 F).integrable
  rw [Real.fourier_real_eq_integral_exp_smul]
  let g (u : ℝ) := Complex.exp ((-scale * u * (scale * ξ) : ℝ) * Complex.I) • (𝓕⁻ f) u
  have hG (t : ℝ) :
      Complex.exp ((-2 * Real.pi * t * ξ : ℝ) * Complex.I) • kernel s t =
        g (scale⁻¹ * t) / (scale : ℂ) := by
    rw [kernel_eq_inv]
    have ht : -scale * (scale⁻¹ * t) * (scale * ξ) = -2 * Real.pi * t * ξ := by
      change -(2 * Real.pi) * ((2 * Real.pi)⁻¹ * t) * (2 * Real.pi * ξ) = _
      field_simp [Real.pi_ne_zero]
    dsimp only [g]
    rw [ht, smul_eq_mul, smul_eq_mul, mul_div_assoc]
  simp_rw [hG, div_eq_mul_inv]
  rw [integral_mul_const, Measure.integral_comp_mul_left, inv_inv, abs_of_pos scale_pos]
  have hg : (∫ u, g u) = 𝓕 (𝓕⁻ f) (scale * ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold g scale
    simp only [neg_mul]
  have hfC : Continuous f := F.continuous
  rw [hg, hfC.fourier_fourierInv_eq (taper_integrable hs) hFourier]
  change (scale : ℂ) * f (scale * ξ) * (scale : ℂ)⁻¹ = f (scale * ξ)
  calc
    _ = f (scale * ξ) * ((scale : ℂ) * (scale : ℂ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr scale_pos.ne'), mul_one]

/-- The absolute mass of the normalized delay kernel is independent
of the physical reserve. -/
theorem kernel_mass {s : IdleLaw.Setting} (hs : 0 < reserve s) :
    (∫ t, ‖kernel s t‖) =
      (Real.sqrt scale)⁻¹ * ∫ t, ‖Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖ := by
  have h (t : ℝ) : ‖kernel s t‖ = (Real.sqrt scale)⁻¹ * ‖Bplus (taper s) t‖ := by
    rw [kernel, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_eq_mul_inv, mul_comm]
  simp_rw [h]
  rw [integral_const_mul]
  congr 1
  simpa only [pow_zero, one_mul] using (ClockTaperKernel.packing_kernel_moment hs 0).2

/-- The far-delay mass of the normalized kernel has the original
flight-margin and reserve-width power, uniformly in the setting. -/
theorem kernel_tail {s : IdleLaw.Setting} (hs : 0 < reserve s) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ t in {t : ℝ | d < |t|}, ‖kernel s t‖) ≤
      (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
        ∫ t, |t| ^ n * ‖Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖) := by
  have h (t : ℝ) : ‖kernel s t‖ = (Real.sqrt scale)⁻¹ * ‖Bplus (taper s) t‖ := by
    rw [kernel, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_eq_mul_inv, mul_comm]
  rw [show (fun t => ‖kernel s t‖) = _ from funext h, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (ClockTaperKernel.packing_kernel_tail hs hd n)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Apply the actual smooth packing kernel to a jointly square-integrable
delay difference. The medium is the original spectator measure, and
only delays longer than the flight margin pay the global allowance. -/
theorem applied_taper_error {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure X} [SFinite μ]
    {s : IdleLaw.Setting} (hs : 0 < reserve s) (v : X × ℝ → E)
    (hv : MemLp v 2 (μ.prod (ClockDelayConvolution.delayMeasure (kernel s))))
    {d : ℝ} (hd : 0 < d) (n : ℕ) {ε M : ℝ} (hM : 0 ≤ M)
    (hNear : ∀ᵐ t ∂(volume.restrict {t : ℝ | |t| ≤ d}), (∫ x, ‖v (x,t)‖ ^ 2 ∂μ) ≤ ε)
    (hFar : ∀ᵐ t ∂(volume.restrict {t : ℝ | d < |t|}), (∫ x, ‖v (x,t)‖ ^ 2 ∂μ) ≤ M) :
    let A := (Real.sqrt scale)⁻¹ * ∫ t, ‖Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖
    let B := (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
      ∫ t, |t| ^ n * ‖Bplus (fun ξ => (packingTaper ξ : ℂ)) t‖)
    (∫ x, ‖∫ t, kernel s t • v (x,t)‖ ^ 2 ∂μ) ≤ A * (A * max 0 ε + B * M) := by
  let S := {t : ℝ | |t| ≤ d}
  have hS : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have hSc : Sᶜ = {t : ℝ | d < |t|} := by
    ext t
    change ¬ |t| ≤ d ↔ d < |t|
    exact not_le
  have hFar' : ∀ᵐ t ∂volume.restrict Sᶜ, (∫ x, ‖v (x,t)‖ ^ 2 ∂μ) ≤ M := hSc ▸ hFar
  have h := ClockDelayConvolution.integrated_kernel_error _ (kernel_integrable hs)
    (kernel_continuous hs).measurable v hv hS hNear hFar'
  have hK := (kernel_integrable hs).norm
  refine h.trans ?_
  rw [← kernel_mass hs]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => norm_nonneg _)
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (le_max_right 0 ε)
      (integral_nonneg fun _ => norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (setIntegral_le_integral hK (ae_of_all _ fun _ => norm_nonneg _))
        (le_max_left (0 : ℝ) ε))
  · exact mul_le_mul_of_nonneg_right (by rw [hSc]; exact kernel_tail hs hd n) hM


open private a halfDensity dilate_ae fourier_ae from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp

private theorem angular_real_ae {H : Hilbert} (u : Lp H.E 2 (volume : Measure ℝ))
    (hu : Integrable (⇑u)) :
    ∀ᵐ ξ ∂volume, ClockAngularFourierLp.angular u ξ =
      halfDensity ℝ a • 𝓕 (⇑u : ℝ → H.E) (a * ξ) := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero scale_pos.ne')).ae (fourier_ae u hu)
  filter_upwards [dilate_ae (inv_pos.mpr scale_pos) (𝓕 u), h] with ξ hD hF
  change ClockAngularFourierLp.angular u ξ = _ at hD
  rw [hD]
  change halfDensity ℝ a • (𝓕 u : Lp H.E 2 volume) (a • ξ) = _
  rw [hF, smul_eq_mul]

private theorem kernel_norm_le (s : IdleLaw.Setting) (t : ℝ) :
    ‖kernel s t‖ ≤ (∫ ξ, ‖taper s ξ‖) / scale := by
  rw [kernel, norm_div, Bplus, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_div, Real.mul_self_sqrt scale_pos.le]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    change ‖cis (t * ξ) * taper s ξ‖ = ‖taper s ξ‖
    rw [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem convolution_memLp {s : IdleLaw.Setting} (hs : 0 < reserve s)
    {H : Hilbert} {u : ℝ → H.E} (hu : Integrable u) :
    MemLp (kernel s ⋆[lsmul ℂ ℂ] u) 2 volume := by
  let v := kernel s ⋆[lsmul ℂ ℂ] u
  let M := ((∫ ξ, ‖taper s ξ‖) / scale) * ∫ t, ‖u t‖
  have hV : Integrable v := (kernel_integrable hs).integrable_convolution (lsmul ℂ ℂ) hu
  have hPoint (t : ℝ) : ‖v t‖ ≤ M := by
    change ‖(kernel s ⋆[lsmul ℂ ℂ] u) t‖ ≤ M
    rw [convolution_def]
    calc
      _ ≤ ∫ δ, ‖kernel s δ • u (t - δ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ δ, ((∫ ξ, ‖taper s ξ‖) / scale) * ‖u (t - δ)‖ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((hu.norm.comp_sub_left t).const_mul _)
        exact ae_of_all _ fun δ => by
          change ‖kernel s δ • u (t - δ)‖ ≤
            ((∫ ξ, ‖taper s ξ‖) / scale) * ‖u (t - δ)‖
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (kernel_norm_le s δ) (norm_nonneg _)
      _ = M := by rw [integral_const_mul,
        integral_sub_left_eq_self (fun y => ‖u y‖) (volume : Measure ℝ) t]
  apply (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mpr
  refine (hV.norm.const_mul M).mono' (hV.aestronglyMeasurable.norm.pow 2) ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hPoint t) (norm_nonneg _)

/-- On the age-supported, integrable L² input the convolution with the
actual delay kernel gives exactly the physical Fourier multiplier.
The result applies to an arbitrary Hilbert spectator. -/
theorem angular_convolution_ae {s : IdleLaw.Setting} (hs : 0 < reserve s)
    {H : Hilbert} (u : Lp H.E 2 (volume : Measure ℝ)) (hu : Integrable (⇑u)) :
    ∃ v : Lp H.E 2 (volume : Measure ℝ),
      (∀ᵐ t ∂volume, v t = ∫ δ, kernel s δ • u (t - δ)) ∧
      ∀ᵐ ξ ∂volume, ClockAngularFourierLp.angular v ξ =
        scaledPackingTaper s ξ • ClockAngularFourierLp.angular u ξ := by
  let C := kernel s ⋆[lsmul ℂ ℂ] (⇑u : ℝ → H.E)
  let h := convolution_memLp hs hu
  let v := h.toLp C
  have hV : (⇑v : ℝ → H.E) =ᵐ[volume] C := h.coeFn_toLp
  have hI : Integrable (⇑v : ℝ → H.E) :=
    ((kernel_integrable hs).integrable_convolution (lsmul ℂ ℂ) hu).congr hV.symm
  refine ⟨v, hV, ?_⟩
  filter_upwards [angular_real_ae v hI, angular_real_ae u hu] with ξ h₁ h₂
  have hc : scale * (a * ξ) = ξ := by
    change scale * (scale⁻¹ * ξ) = ξ
    rw [← mul_assoc, mul_inv_cancel₀ scale_pos.ne', one_mul]
  rw [h₁, h₂, Real.fourier_congr_ae hV, Real.fourier_smul_convolution_eq (kernel_integrable hs) hu,
    fourier_kernel hs, hc, smul_comm]
  rfl

end QG.Scalar.Evaporation.ClockTaperConvolution
