import QG.Scalar.Measurements.Area.Focusing.AreaProbe
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Symmetric second-order averaging for the actual source-window bump. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.AreaSource
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private areaBump_smooth areaBump_even areaBump_support areaBump_compact
  areaBump_mass areaBump_integrable from QG.Scalar.Measurements.Area.Focusing.AreaProbe

variable {I : Band} {Y : Profile} (A : Window I Y)

private def sourceAverage (δ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s, A.bump δ s * f (t - s)

private theorem sourceAverage_eq (δ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    sourceAverage A δ f t = ∫ u, A.bump δ (t-u) * f u := by
  unfold sourceAverage
  rw [← integral_sub_left_eq_self _ (volume : Measure ℝ) t]
  simp only [sub_sub_cancel]

private theorem areaBump_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    0 ≤ A.bump δ s :=
  mul_nonneg (inv_nonneg.mpr hδ.le) (A.positive _)

private theorem areaBump_mul_integrable {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable (fun s => A.bump δ s * f s) :=
  ((areaBump_smooth A δ).continuous.mul hf).integrable_of_hasCompactSupport
    ((areaBump_compact A hδ).mul_right (f' := f))

private theorem areaBump_firstMoment {δ : ℝ} :
    (∫ s, A.bump δ s * s) = 0 := by
  have h := integral_neg_eq_self (fun s => A.bump δ s * s) (volume : Measure ℝ)
  simp only [show ∀ a, A.bump δ (-a) = A.bump δ a from areaBump_even A δ, mul_neg, integral_neg] at h
  linarith

private theorem sourceAverage_norm_le {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ s, ‖f s‖ ≤ M) (t : ℝ) :
    ‖sourceAverage A δ f t‖ ≤ M := by
  unfold sourceAverage
  have h := norm_integral_le_of_norm_le ((areaBump_integrable A hδ).mul_const M)
    (f := fun s => A.bump δ s * f (t-s)) (ae_of_all _ fun s => by
      rw [norm_mul, Real.norm_of_nonneg (areaBump_nonneg A hδ s)]
      exact mul_le_mul_of_nonneg_left (hf _) (areaBump_nonneg A hδ s))
  simpa only [integral_mul_const, areaBump_mass A hδ, one_mul] using h

private theorem sourceAverage_hasDerivAt {δ : ℝ} (hδ : 0 < δ)
    {f f' : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ t, HasDerivAt f (f' t) t) (hM : ∀ t, ‖f' t‖ ≤ M) (t : ℝ) :
    HasDerivAt (sourceAverage A δ f) (sourceAverage A δ f' t) t := by
  let F (u s : ℝ) := A.bump δ s * f (u-s)
  let F' (u s : ℝ) := A.bump δ s * f' (u-s)
  have hF (u : ℝ) : Continuous (F u) :=
    (areaBump_smooth A δ).continuous.mul (hf.comp (continuous_const.sub continuous_id))
  have hF' (u : ℝ) : Continuous (F' u) :=
    (areaBump_smooth A δ).continuous.mul (hf'.comp (continuous_const.sub continuous_id))
  have hD (u s : ℝ) : HasDerivAt (fun v => F v s) (F' u s) u := by
    have h := (hd (u-s)).comp u ((hasDerivAt_id' u).sub_const s)
    simpa only [F, F', mul_one, Function.comp_apply] using h.const_mul (A.bump δ s)
  have hbound (u s : ℝ) : ‖F' u s‖ ≤ A.bump δ s * M := by
    dsimp only [F']
    rw [norm_mul, Real.norm_of_nonneg (areaBump_nonneg A hδ s)]
    exact mul_le_mul_of_nonneg_left (hM _) (areaBump_nonneg A hδ s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Filter.univ_mem : univ ∈ 𝓝 t)
    (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
    (areaBump_mul_integrable A hδ (hf.comp (continuous_const.sub continuous_id)))
    (hF' t).aestronglyMeasurable (ae_of_all _ fun s u _ => hbound u s)
    ((areaBump_integrable A hδ).mul_const M) (ae_of_all _ fun s u _ => hD u s)).2

private theorem sourceTaylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {δ M : ℝ} (hδ : 0 < δ) (hM : ∀ t, ‖deriv (deriv f) t‖ ≤ M)
    (t : ℝ) {s : ℝ} (hs : s ∈ Icc (-δ) δ) :
    ‖f (t-s) - f t + s * deriv f t‖ ≤ M * δ^2 := by
  have hd := hf.differentiable (by decide : (2 : ℕ∞ω) ≠ 0)
  have hd' := hf.differentiable_deriv_two
  let R := fun u => f (t-u) - f t + u * deriv f t
  have hD (u : ℝ) : HasDerivAt R (deriv f t - deriv f (t-u)) u := by
    have h := ((hd (t-u)).hasDerivAt.comp u ((hasDerivAt_id' u).const_sub t)).sub_const (f t)
    have h' := h.add ((hasDerivAt_id' u).mul_const (deriv f t))
    convert h' using 1
    · rfl
    · ring
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM t)
  have hB (u : ℝ) (hu : u ∈ Icc (-δ) δ) : ‖deriv R u‖ ≤ M * δ := by
    rw [(hD u).deriv]
    have hL := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (f := deriv f) (fun x _ => hd' x) (fun x _ => hM x) convex_univ
      (mem_univ (t-u)) (mem_univ t)
    rw [show t-(t-u) = u by ring, Real.norm_eq_abs] at hL
    exact hL.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hM₀)
  have hL := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hD x).differentiableAt) hB (convex_Icc (-δ) δ)
    (show (0 : ℝ) ∈ Icc (-δ) δ from ⟨by linarith, hδ.le⟩) hs
  have hR : R 0 = 0 := by simp [R]
  rw [hR, sub_zero, sub_zero, Real.norm_eq_abs s] at hL
  exact hL.trans (by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) (mul_nonneg hM₀ hδ.le))

private theorem sourceAverage_error {δ M : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hM : ∀ t, ‖deriv (deriv f) t‖ ≤ M) (t : ℝ) :
    ‖sourceAverage A δ f t - f t‖ ≤ M * δ^2 := by
  let R (s : ℝ) := f (t-s) - f t + s * deriv f t
  have hfCont := hf.continuous.comp (continuous_const.sub continuous_id : Continuous (fun s : ℝ => t-s))
  have haux : (∫ s, A.bump δ s * R s) = sourceAverage A δ f t - f t := by
    unfold R sourceAverage
    simp only [mul_add, mul_sub, ← mul_assoc]
    have hF : Integrable (fun s => A.bump δ s * f (t - s)) := areaBump_mul_integrable A hδ hfCont
    have hC := (areaBump_integrable A hδ).mul_const (f t)
    have hD : Integrable (fun s => A.bump δ s * s * deriv f t) :=
      (areaBump_mul_integrable A hδ continuous_id).mul_const _
    have hAdd := integral_add (hF.sub hC) hD
    have hSub := integral_sub hF hC
    simp only [Pi.sub_apply] at hAdd hSub
    rw [hAdd, hSub, integral_mul_const, integral_mul_const, areaBump_mass A hδ, areaBump_firstMoment A,
      zero_mul, one_mul, add_zero]
  rw [← haux]
  have hDom : ∀ s : ℝ, ‖A.bump δ s * R s‖ ≤ A.bump δ s * (M * δ^2) := by
    intro s
    by_cases hs : s ∈ Icc (-δ) δ
    · rw [norm_mul, Real.norm_of_nonneg (areaBump_nonneg A hδ s)]
      exact mul_le_mul_of_nonneg_left (sourceTaylor_bound hf hδ hM t hs) (areaBump_nonneg A hδ s)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hs (areaBump_support A hδ h)),
        zero_mul, zero_mul, norm_zero]
  simpa only [integral_mul_const, areaBump_mass A hδ, one_mul] using
    norm_integral_le_of_norm_le ((areaBump_integrable A hδ).mul_const (M*δ^2)) (ae_of_all _ hDom)


end QG.Scalar.Laboratory
