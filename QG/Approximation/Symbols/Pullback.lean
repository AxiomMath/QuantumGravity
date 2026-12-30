import QG.Approximation.Symbols.Change
import QG.Approximation.Symbols.Fourier

/-! Exact Jacobian cancellation and weighted bounds for both independent
Fourier pullbacks. -/

noncomputable section
open Set MeasureTheory
namespace QG.Approximation
open ScalarModel

variable {D : ShapeFlow} {t : Parameter} {f g : Test}

theorem pullback_moment (h : Pullback D t.val f g) (d : ℕ) :
    Integrable (fun k => (1 + ‖D.change t.val k‖)^d * ‖transform g k‖^2) ∧
    (∫ k, (1 + ‖D.change t.val k‖)^d * ‖transform g k‖^2) = moment d f := by
  let F := D.change t.val
  let w (k : Space3) := (1 + ‖k‖)^d * ‖transform f k‖^2
  have he : (fun k => (1 + ‖F k‖)^d * ‖transform g k‖^2) =
      (fun k => |(fderiv ℝ F k).det| • w (F k)) := by
    funext k
    rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (abs_nonneg _), smul_eq_mul]
    exact mul_left_comm _ _ _
  have hf : ∀ x ∈ (univ : Set Space3), HasFDerivWithinAt F (fderiv ℝ F x) univ x :=
    fun x _ => ((D.regular t.val t.property).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn F univ := (change_injective D t).injOn
  have hs : F '' univ = univ := by
    obtain ⟨b, θ, hθ⟩ := as_box t
    change D.change t.val '' univ = univ
    rw [← hθ, image_univ, (change_surjective D θ).range_eq]
  change Integrable (fun k => (1 + ‖F k‖)^d * ‖transform g k‖^2) ∧
    (∫ k, (1 + ‖F k‖)^d * ‖transform g k‖^2) = _
  rw [he]
  have hi' := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (f' := fderiv ℝ F) MeasurableSet.univ hf hi w
  have he' := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f' := fderiv ℝ F) MeasurableSet.univ hf hi w
  rw [hs, integrableOn_univ, integrableOn_univ] at hi'
  rw [hs, setIntegral_univ, setIntegral_univ] at he'
  exact ⟨hi'.mp (moment_integrable f d), he'.symm⟩

theorem pullback_zeroth (h : Pullback D t.val f g) :
    moment 0 g = moment 0 f := by
  simpa only [moment, pow_zero, one_mul] using (pullback_moment (t := t) h 0).2

theorem pullback_bound (h : Pullback D t.val f g) (d : ℕ) {M : ℝ} (hm : 1 ≤ M)
    (hr : ∀ k, ‖k‖ ≤ M * ‖D.change t.val k‖) :
    moment d g ≤ M^d * moment d f := by
  obtain ⟨hi, he⟩ := pullback_moment (t := t) h d
  rw [← he, ← integral_const_mul]
  apply integral_mono (moment_integrable g d) (hi.const_mul _)
  intro k
  dsimp
  rw [← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (sq_nonneg _)
  rw [mul_add, mul_one]
  exact add_le_add hm (hr k)

theorem box_growth (D : ShapeFlow) (b : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : Shape b, ∀ k,
      ‖k‖ ≤ M * ‖D.change (parameter t).val k‖ := by
  obtain ⟨C, hC, hc⟩ := cutoff_bound D
  have hp : 0 ≤ C := zero_le_one.trans hC
  exact ⟨Real.exp (C * (b * Real.exp 1) + b), Real.one_le_exp (by positivity),
    inverse_radius_bound D hC hc⟩

end QG.Approximation
