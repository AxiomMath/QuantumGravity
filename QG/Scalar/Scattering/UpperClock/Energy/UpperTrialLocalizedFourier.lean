import QG.Scalar.Scattering.Delay.DelayPairPosition
import QG.Boson.TensorTests.Screen

/-! The position window in the localized upper-trial symbol and its
screened momentum kernel. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open Boson.TensorTests (screenCoordinate measurable_screenCoordinate)
open private cis_add_delay norm_cis_delay measurable_cis_delay from
  QG.Scalar.Scattering.Delay.DelayPairPosition

private def trialFourierScale : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)

/-- The momentum convolution induced by the physical window `g (· - b)`.
The scale is the product of the two unitary Fourier factors. -/
def trialWindowKernel (g : Space3 → ℝ) (b p k : Space3) : ℂ :=
  (trialFourierScale : ℂ)^2 * ∫ y : Space3, (g (y-b) : ℂ) * cis ⟪y,k-p⟫_ℝ

/-- Recentring the output and translating the input removes every
occurrence of the window centre from the kernel. -/
theorem trialWindowKernel_translate (g : Space3 → ℝ) (b p k : Space3) :
    trialWindowKernel g b p k = cis ⟪b,k-p⟫_ℝ * trialWindowKernel g 0 p k := by
  let f : Space3 → ℂ := fun y => (g (y-b) : ℂ) * cis ⟪y,k-p⟫_ℝ
  have he (y : Space3) : f (y+b) = cis ⟪b,k-p⟫_ℝ * ((g y : ℂ) * cis ⟪y,k-p⟫_ℝ) := by
    simp only [f, add_sub_cancel_right, inner_add_left, cis_add_delay]
    ring
  unfold trialWindowKernel
  change (trialFourierScale : ℂ)^2 * (∫ y, f y) = _
  simp only [sub_zero]
  rw [← integral_add_right_eq_self f b, show (fun y => f (y+b)) = _ from funext he,
    integral_const_mul]
  ring

/-- The centre-independent column of the screened annular localization
on the energy variable. Inputs of a Fock coefficient additionally
carry their one-leg square-root energy weights. -/
def trialLocalizedColumn (g : Space3 → ℝ) (θ θ' : Space3 → ℝ)
    (a d : Component) (p k : Space3) : ℂ :=
  (θ' p : ℂ) * screenCoordinate d p a * (trialWindowKernel g 0 p k * (θ k : ℂ))

theorem trialWindowKernel_measurable {g : Space3 → ℝ} (hg : Measurable g) (b : Space3) :
    Measurable (fun z : Space3 × Space3 => trialWindowKernel g b z.1 z.2) := by
  let F (z : (Space3 × Space3) × Space3) :=
    (g (z.2-b) : ℂ) * cis ⟪z.2,z.1.2-z.1.1⟫_ℝ
  have hF : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp (hg.comp (measurable_snd.sub_const b))).mul
      (measurable_cis_delay (by fun_prop))
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

theorem trialLocalizedColumn_measurable {g θ θ' : Space3 → ℝ}
    (hg : Measurable g) (hθ : Measurable θ) (hθ' : Measurable θ') (a d : Component) :
    Measurable (fun z : Space3 × Space3 => trialLocalizedColumn g θ θ' a d z.1 z.2) :=
  ((Complex.continuous_ofReal.measurable.comp (hθ'.comp measurable_fst)).mul
    ((measurable_screenCoordinate d a).comp measurable_fst)).mul
    ((trialWindowKernel_measurable hg 0).mul
      (Complex.continuous_ofReal.measurable.comp (hθ.comp measurable_snd)))

theorem trialLocalizedColumn_input_support (g θ θ' : Space3 → ℝ)
    (a d : Component) {p k : Space3} (h : θ k = 0) :
    trialLocalizedColumn g θ θ' a d p k = 0 := by simp [trialLocalizedColumn, h]

theorem trialLocalizedColumn_output_support (g θ θ' : Space3 → ℝ)
    (a d : Component) {p k : Space3} (h : θ' p = 0) :
    trialLocalizedColumn g θ θ' a d p k = 0 := by simp [trialLocalizedColumn, h]

theorem trialWindowKernel_norm_le (g : Space3 → ℝ) (b p k : Space3) :
    ‖trialWindowKernel g b p k‖ ≤ trialFourierScale ^ 2 * (∫ y, ‖g y‖) := by
  have hscale : 0 ≤ trialFourierScale := by unfold trialFourierScale; positivity
  rw [trialWindowKernel_translate, norm_mul, norm_cis_delay, one_mul, trialWindowKernel,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hscale]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [norm_mul, Complex.norm_real, norm_cis_delay, mul_one, sub_zero] using
    (norm_integral_le_integral_norm (fun y : Space3 => (g (y-0) : ℂ) * cis ⟪y,k-p⟫_ℝ))

/-- The two physical Fourier integrations in the localization agree
with the momentum convolution on each integrable incoming component.
The statement keeps the unitary Fourier scale and the translated window. -/
theorem trialWindowKernel_integral {g : Space3 → ℝ} {v : Space3 → ℂ}
    (hg : Measurable g) (hv : Measurable v) (hgi : Integrable g) (hvi : Integrable v)
    (b p : Space3) :
    (trialFourierScale : ℂ)^2 *
      (∫ y : Space3, (g (y-b) : ℂ) * cis (-⟪y,p⟫_ℝ) *
        (∫ k : Space3, cis ⟪y,k⟫_ℝ * v k)) =
      ∫ k : Space3, trialWindowKernel g b p k * v k := by
  let F (y k : Space3) := ((g (y-b) : ℂ) * cis (-⟪y,p⟫_ℝ)) * (cis ⟪y,k⟫_ℝ * v k)
  have hm : Measurable (Function.uncurry F) :=
    ((Complex.continuous_ofReal.measurable.comp (hg.comp (measurable_fst.sub_const b))).mul
      (measurable_cis_delay (by fun_prop))).mul
      ((measurable_cis_delay (by fun_prop)).mul (hv.comp measurable_snd))
  have hgb : Integrable (fun y => g (y-b)) := by
    simpa only [sub_eq_add_neg] using hgi.comp_add_right (-b)
  have hi : Integrable (Function.uncurry F) ((volume : Measure Space3).prod volume) := by
    refine (hgb.norm.mul_prod hvi.norm).mono hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      simp only [F, Function.uncurry, norm_mul, Complex.norm_real, norm_cis_delay, mul_one, one_mul, norm_norm, le_refl]
  have h (y k : Space3) : F y k = ((g (y-b) : ℂ) * cis ⟪y,k-p⟫_ℝ) * v k := by
    rw [inner_sub_right, sub_eq_add_neg ⟪y,k⟫_ℝ ⟪y,p⟫_ℝ, cis_add_delay]
    unfold F
    ring
  calc
    _ = (trialFourierScale : ℂ)^2 * (∫ y : Space3, ∫ k : Space3, F y k) := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y =>
        (integral_const_mul ((g (y-b) : ℂ) * cis (-⟪y,p⟫_ℝ)) _).symm
    _ = (trialFourierScale : ℂ)^2 * (∫ k : Space3, ∫ y : Space3, F y k) := by
      rw [integral_integral_swap hi]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun k => by
        simp_rw [h]
        rw [integral_mul_const, trialWindowKernel, mul_assoc]

end QG.Scalar.Scattering
