import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarPolarChart
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarOscillation
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Spatial Fourier bounds for a radial translate of an annular marked wave. -/

noncomputable section

open Function MeasureTheory Set QG.ScalarModel QG.Recognition
open scoped FourierTransform Interval RealInnerProductSpace ContDiff Topology

namespace QG.Scalar.Binding.ReceiptFarSpatial

open ReceiptFarPolarChart (Cartesian)
open private latitude from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarPolarChart
open ReceiptFarOscillation (meridian meridian_oscillation)

private def axis : Space3 := EuclideanSpace.basisFun (Fin 3) ℝ 2
private def equator (φ : ℝ) : Space3 := WithLp.toLp 2 ![Real.cos φ, Real.sin φ, 0]

private theorem axis_norm : ‖axis‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 2

private theorem equator_norm (φ : ℝ) : ‖equator φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [equator, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]

private theorem meridian_last (t φ : ℝ) : (meridian axis (equator φ) t) 2 = t := by
  simp [meridian, axis, EuclideanSpace.basisFun_apply, EuclideanSpace.single, equator]

private theorem polar_eq (r t φ : ℝ) :
    WithLp.toLp 2 (ReceiptFarPolarChart.chart ![r, t, φ]) =
      r • meridian axis (equator φ) t := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [ReceiptFarPolarChart.chart, latitude, meridian, axis,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single, equator] <;> ring

private theorem meridian_norm (t φ : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖meridian axis (equator φ) t‖ = 1 := by
  have hs : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (by
      have h₁ : 0 ≤ 1 - t := by linarith [ht.2]
      have h₂ : 0 ≤ 1 + t := by linarith [ht.1]
      nlinarith [mul_nonneg h₁ h₂])
  rw [← one_smul ℝ (meridian axis (equator φ) t), ← polar_eq, EuclideanSpace.norm_eq]
  simp only [ReceiptFarPolarChart.chart, latitude,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_mul, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs]
  change Real.sqrt ((Real.sqrt (1 - t ^ 2) * Real.cos φ) ^ 2 +
    (Real.sqrt (1 - t ^ 2) * Real.sin φ) ^ 2 + t ^ 2) = 1
  rw [show (Real.sqrt (1 - t ^ 2) * Real.cos φ) ^ 2 +
    (Real.sqrt (1 - t ^ 2) * Real.sin φ) ^ 2 + t ^ 2 = 1 by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, hs]
      ring, Real.sqrt_one]

private theorem inner_axis (r t φ s : ℝ) :
    ⟪r • meridian axis (equator φ) t, s • axis⟫ = r * s * t := by
  rw [real_inner_smul_left, real_inner_smul_right]
  change r * (s * ⟪meridian axis (equator φ) t, EuclideanSpace.basisFun (Fin 3) ℝ 2⟫) = _
  rw [EuclideanSpace.inner_basisFun_real, meridian_last]
  ring

def marked (T : ℝ) (f : Space3 → ℂ) (k : Space3) : ℂ :=
  wave T ‖k‖ * f k

private theorem annular_integrable {a b : ℝ} {f : Space3 → ℂ} (hf : Continuous f)
    (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0) (T : ℝ) :
    Integrable (marked T f) := by
  have hc : Continuous (marked T f) := by unfold marked wave; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space3) b)
  intro k hk
  have hn : ‖k‖ ∉ Icc a b := by
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hk
    exact fun h => not_le_of_gt hk h.2
  simp [marked, hs _ hn]

private theorem polar_integral {a b : ℝ} (ha : 0 < a) {f : Space3 → ℂ}
    (hf : Continuous f) (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0) (T s : ℝ) :
    𝓕 (marked T f) (s • axis) =
    ∫ r in Icc a b, ∫ φ in Ioo (-Real.pi) Real.pi, ∫ t in Ioo (-1 : ℝ) 1,
      (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) t *
        (wave T r * f (r • meridian axis (equator φ) t))) := by
  let F (x : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪x, s • axis⟫) * Complex.I) • marked T f x
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have he : MeasurePreserving e volume (volume : Measure Space3) := PiLp.volume_preserving_toLp _
  have hF : Integrable F := by
    apply (Real.fourierIntegral_convergent_iff (s • axis)).2 (annular_integrable hf hs T) |>.congr
    exact ae_of_all _ fun x => by
      simp only [F, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul]
  have hFe : Integrable (F ∘ e) := (he.integrable_comp_emb e.measurableEmbedding).2 hF
  rw [Real.fourier_eq']
  change (∫ x, F x) = _
  rw [← he.integral_comp' F]
  change (∫ x, (F ∘ e) x) = _
  rw [ReceiptFarPolarChart.integral_chart, ReceiptFarPolarChart.integral_nested ((ReceiptFarPolarChart.integrableOn_chart_iff _).2 hFe)]
  have hr (r : ℝ) (hr : 0 < r) (t φ : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      (r ^ 2 : ℝ) • (F ∘ e) (ReceiptFarPolarChart.chart ![r, t, φ]) =
        (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) t *
          (wave T r * f (r • meridian axis (equator φ) t))) := by
    have hn : ‖r • meridian axis (equator φ) t‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, meridian_norm t φ ⟨ht.1.le, ht.2.le⟩, mul_one]
    simp only [F, Function.comp_apply, e, MeasurableEquiv.coe_toLp, polar_eq,
      marked, inner_axis, hn, smul_eq_mul, wave]
    congr 3
    push_cast
    ring
  calc
    _ = ∫ r in Ioi (0 : ℝ), ∫ φ in Ioo (-Real.pi) Real.pi, ∫ t in Ioo (-1 : ℝ) 1,
      (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) t *
        (wave T r * f (r • meridian axis (equator φ) t))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr₀
      apply setIntegral_congr_fun measurableSet_Ioo
      intro φ _
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact hr r hr₀ t φ ht
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun r hr => ha.trans_le hr.1)
      intro r hr
      have hz (φ : ℝ) : (∫ t in Ioo (-1 : ℝ) 1, (r ^ 2 : ℝ) •
          (wave (-2 * Real.pi * r * s) t * (wave T r * f (r • meridian axis (equator φ) t)))) = 0 := by
        rw [← integral_zero (μ := (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)) (G := ℂ)]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        change (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) t *
          (wave T r * f (r • meridian axis (equator φ) t))) = 0
        rw [hs (r • meridian axis (equator φ) t) (by
          rw [norm_smul, Real.norm_of_nonneg hr.1.le, meridian_norm t φ ⟨ht.1.le, ht.2.le⟩, mul_one]
          exact hr.2), mul_zero, mul_zero, smul_zero]
      simp only [hz, integral_zero]


private theorem rotate_axis (x : Space3) :
    ∃ U : Space3 ≃ₗᵢ[ℝ] Space3, U (‖x‖ • axis) = x := by
  have hn : ‖‖x‖ • axis‖ = ‖x‖ := by simp [norm_smul, axis_norm]
  exact ⟨Submodule.reflection (ℝ ∙ (‖x‖ • axis - x))ᗮ, Submodule.reflection_sub hn⟩

private theorem marked_comp (U : Space3 ≃ₗᵢ[ℝ] Space3) (T : ℝ) (f : Space3 → ℂ) :
    marked T f ∘ U = marked T (f ∘ U) := by
  ext k
  simp [marked, U.norm_map]

private theorem composed_derivative_bound {f : Space3 → ℂ} (hf : ContDiff ℝ 1 f)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {B : ℝ} (hB : 0 ≤ B) (k : Space3)
    (hk : ‖fderiv ℝ f (U k)‖ ≤ B) :
    ‖fderiv ℝ (f ∘ U) k‖ ≤ B := by
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun v => by simp [A, U.norm_map]
  change ‖fderiv ℝ (f ∘ A) k‖ ≤ B
  rw [fderiv_comp k ((hf.differentiable (by decide)).differentiableAt) A.differentiableAt,
    A.fderiv]
  exact ((fderiv ℝ f (U k)).opNorm_comp_le A).trans <| by
    simpa using mul_le_mul hk hA (norm_nonneg _) hB

/-- The exterior spatial Fourier bound for a radial translate of a smooth
annular wave. It holds in every spatial direction and for any translation time. -/
theorem far_fourier_bound {a b B₀ B₁ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) {f : Space3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0)
    (h₀ : ∀ k, ‖k‖ ∈ Icc a b → ‖f k‖ ≤ B₀)
    (h₁ : ∀ k, ‖k‖ ∈ Icc a b → ‖fderiv ℝ f k‖ ≤ B₁)
    (T : ℝ) {x : Space3} (hx : 0 < ‖x‖) :
    ‖𝓕 (marked T f) x‖ ≤ (b - a) * (2 * Real.pi) * b ^ 2 *
      ((2 * B₀ + 2 * (b * B₁) * Real.pi) / (2 * Real.pi * a * ‖x‖)) := by
  obtain ⟨U, hU⟩ := rotate_axis x
  let g := f ∘ U
  have hg : ContDiff ℝ 1 g := hf.comp U.toContinuousLinearEquiv.contDiff
  have hgs : ∀ k, ‖k‖ ∉ Icc a b → g k = 0 := by
    intro k hk
    exact hs (U k) (by simpa only [U.norm_map] using hk)
  have hg₀ (k : Space3) (hk : ‖k‖ ∈ Icc a b) : ‖g k‖ ≤ B₀ :=
    h₀ (U k) (by simpa only [U.norm_map] using hk)
  have hg₁ (k : Space3) (hk : ‖k‖ ∈ Icc a b) : ‖fderiv ℝ g k‖ ≤ B₁ :=
    composed_derivative_bound hf U hB₁ k (h₁ (U k) (by simpa only [U.norm_map] using hk))
  conv_lhs => rw [← hU]
  rw [← Real.fourier_comp_linearIsometry, marked_comp,
    polar_integral ha hg.continuous hgs T ‖x‖]
  let C := (2 * B₀ + 2 * (b * B₁) * Real.pi) / (2 * Real.pi * a * ‖x‖)
  have hb : 0 ≤ b := ha.le.trans hab
  have hangle (r : ℝ) (hr : r ∈ Icc a b) (φ : ℝ) :
      ‖∫ t in Ioo (-1 : ℝ) 1, (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * ‖x‖) t *
        (wave T r * g (r • meridian axis (equator φ) t)))‖ ≤ b ^ 2 * C := by
    have hr₀ : 0 < r := ha.trans_le hr.1
    let A : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
    have hA (v : Space3) : A v = r • v := rfl
    have hAn : ‖A‖ ≤ r := A.opNorm_le_bound hr₀.le (fun v => by simp [hA, norm_smul, abs_of_nonneg hr₀.le])
    have hk (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖A (meridian axis (equator φ) t)‖ ∈ Icc a b := by
      rwa [hA, norm_smul, Real.norm_of_nonneg hr₀.le, meridian_norm t φ ht, mul_one]
    have he (t : ℝ) (ht : t ∈ ({-1, 1} : Set ℝ)) :
        ‖(g ∘ A) (meridian axis (equator φ) t)‖ ≤ B₀ := by
      apply hg₀
      apply hk
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl <;> norm_num
    have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
        ‖fderiv ℝ (g ∘ A) (meridian axis (equator φ) t)‖ ≤ b * B₁ := by
      rw [fderiv_comp _ ((hg.differentiable (by decide)).differentiableAt) A.differentiableAt,
        A.fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [mul_comm b B₁]
        exact mul_le_mul (hg₁ _ (hk t ⟨ht.1.le, ht.2.le⟩)) (hAn.trans hr.2)
          (norm_nonneg _) hB₁)
    let ξ := -2 * Real.pi * r * ‖x‖
    have hξ : ξ < 0 := by
      have hpos : 0 < 2 * Real.pi * r * ‖x‖ := by positivity
      dsimp [ξ]
      linarith
    have hmon :
        (2 * B₀ + 2 * (b * B₁) * Real.pi) / |ξ| ≤ C := by
      rw [abs_of_neg hξ]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      dsimp [ξ]
      simpa only [neg_mul, neg_neg] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.1 (by positivity : 0 ≤ 2 * Real.pi)) hx.le
    have hm := (meridian_oscillation axis_norm.le (equator_norm φ).le
      (hg.comp A.contDiff) (mul_nonneg (ha.le.trans hab) hB₁) he hd hξ.ne).trans hmon
    rw [integral_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
    have hw :
        (∫ t in Ioo (-1 : ℝ) 1, wave ξ t * (wave T r * g (r • meridian axis (equator φ) t))) =
        wave T r * (∫ t in (-1 : ℝ)..1, wave ξ t * (g ∘ A) (meridian axis (equator φ) t)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
        ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun t => by simp only [Function.comp_apply, hA]; ring
    have hrew :
        ‖∫ t in Ioo (-1 : ℝ) 1, wave (-2 * Real.pi * r * ‖x‖) t *
          (wave T r * g (r • meridian axis (equator φ) t))‖ ≤ C := by
      change ‖∫ t in Ioo (-1 : ℝ) 1, wave ξ t *
          (wave T r * g (r • meridian axis (equator φ) t))‖ ≤ C
      rw [hw, norm_mul, waveNorm, one_mul]
      exact hm
    exact mul_le_mul (pow_le_pow_left₀ hr₀.le hr.2 2) hrew (norm_nonneg _) (sq_nonneg b)
  have hφ (r : ℝ) (hr : r ∈ Icc a b) :
      ‖∫ φ in Ioo (-Real.pi) Real.pi, ∫ t in Ioo (-1 : ℝ) 1,
        (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * ‖x‖) t *
          (wave T r * g (r • meridian axis (equator φ) t)))‖ ≤ (b ^ 2 * C) * (2 * Real.pi) := by
    have hvol : (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    simpa only [hvol] using norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure ℝ)) (s := Ioo (-Real.pi) Real.pi) (by simp) (fun φ _ => hangle r hr φ)
  have hvol : (volume : Measure ℝ).real (Icc a b) = b - a := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  calc
    _ ≤ ((b ^ 2 * C) * (2 * Real.pi)) * (volume : Measure ℝ).real (Icc a b) :=
      norm_setIntegral_le_of_norm_le_const (by simp) hφ
    _ = _ := by rw [hvol]; dsimp [C]; ring


private theorem swap_radial {a b : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
    (hF : Continuous (fun z : ℝ × ℝ × ℝ => F z.1 z.2.1 z.2.2)) :
    (∫ r in Icc a b, ∫ φ in Ioo (-Real.pi) Real.pi, ∫ t in Ioo (-1 : ℝ) 1, F r φ t) =
      ∫ φ in Ioo (-Real.pi) Real.pi, ∫ t in Ioo (-1 : ℝ) 1, ∫ r in Icc a b, F r φ t := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)
  let ρ := (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)
  let P := (Icc a b).prod ((Icc (-Real.pi) Real.pi).prod (Icc (-1 : ℝ) 1))
  have hc : IsCompact P := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hm : (μ.prod (ν.prod ρ)) Pᶜ = 0 := by
    have he : ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)).restrict
        ((Icc a b).prod ((Ioo (-Real.pi) Real.pi).prod (Ioo (-1 : ℝ) 1))) = μ.prod (ν.prod ρ) := by
      simp only [Measure.prod_restrict, μ, ν, ρ]
      rfl
    rw [← he, Measure.restrict_apply hc.isClosed.measurableSet.compl]
    exact measure_mono_null
      (show Pᶜ ∩ (Icc a b).prod ((Ioo (-Real.pi) Real.pi).prod (Ioo (-1 : ℝ) 1))
        ⊆ (∅ : Set (ℝ × ℝ × ℝ)) from
        fun z hz => (hz.1 ⟨hz.2.1, Ioo_subset_Icc_self hz.2.2.1, Ioo_subset_Icc_self hz.2.2.2⟩).elim)
      measure_empty
  have hI : Integrable (fun z : ℝ × ℝ × ℝ => F z.1 z.2.1 z.2.2) (μ.prod (ν.prod ρ)) := by
    have hs := hF.continuousOn.integrableOn_compact (μ := μ.prod (ν.prod ρ)) hc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr hm)] at hs
  change (∫ r, ∫ φ, ∫ t, F r φ t ∂ρ ∂ν ∂μ) = ∫ φ, ∫ t, ∫ r, F r φ t ∂μ ∂ρ ∂ν
  calc
    _ = ∫ r, ∫ y : ℝ × ℝ, F r y.1 y.2 ∂(ν.prod ρ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hI.prod_right_ae] with r hr
      exact (integral_prod _ hr).symm
    _ = ∫ y : ℝ × ℝ, ∫ r, F r y.1 y.2 ∂μ ∂(ν.prod ρ) := integral_integral_swap hI
    _ = _ := integral_prod _ hI.integral_prod_right

/-- Radial density including the Cartesian Jacobian. The zero extension uses
the positive radial half-line of the chart. -/
def radialDensity (f : Space3 → ℂ) (u : Space3) (r : ℝ) : ℂ :=
  if 0 < r then (r ^ 2 : ℝ) • f (r • u) else 0

private theorem radialDensity_smooth {a b : ℝ} (ha : 0 < a) {f : Space3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0)
    {u : Space3} (hu : ‖u‖ = 1) : ContDiff ℝ ∞ (radialDensity f u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : 0 < r
  · have h : radialDensity f u =ᶠ[𝓝 r] fun t => (t ^ 2 : ℝ) • f (t • u) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact ite_eq_left ht
    have hc : ContDiff ℝ ∞ (fun t : ℝ => (t ^ 2 : ℝ) • f (t • u)) :=
      (contDiff_id.pow 2).smul (hf.comp (contDiff_id.smul contDiff_const))
    exact hc.contDiffAt.congr_of_eventuallyEq h
  · have h : radialDensity f u =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ((le_of_not_gt hr).trans_lt ha)] with t ht
      by_cases ht₀ : 0 < t
      · rw [radialDensity, ite_eq_left ht₀, hs _ (by
          rw [norm_smul, Real.norm_of_nonneg ht₀.le, hu, mul_one]
          exact fun H => not_le_of_gt ht H.1), smul_zero]
      · exact ite_eq_right ht₀
    exact contDiffAt_const.congr_of_eventuallyEq h

private theorem radialDensity_support {a b : ℝ} {f : Space3 → ℂ}
    (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0) {u : Space3} (hu : ‖u‖ = 1) :
    support (radialDensity f u) ⊆ Icc a b := by
  intro r hr
  by_contra hn
  apply hr
  by_cases hr₀ : 0 < r
  · rw [radialDensity, ite_eq_left hr₀, hs _ (by rwa [norm_smul, Real.norm_of_nonneg hr₀.le, hu, mul_one]),
      smul_zero]
  · exact ite_eq_right hr₀

private theorem radial_fourier_decay {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℂ}
    (hF : ContDiff ℝ ∞ F) (hs : support F ⊆ Icc a b)
    (B : ℕ → ℝ) (hB : ∀ i, ∀ r ∈ Icc a b, ‖iteratedDeriv i F r‖ ≤ B i)
    (n : ℕ) (ξ : ℝ) :
    |ξ| ^ n * ‖𝓕 F ξ‖ ≤ (2 : ℝ) ^ n * (b - a) * ∑ i ∈ Finset.range (n + 1), B i := by
  let S := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).toSchwartzMap hF
  have hi (i : ℕ) : (∫ r, ‖iteratedFDeriv ℝ i F r‖) ≤ B i * (b - a) := by
    have hz (r : ℝ) (hr : r ∉ Icc a b) : iteratedFDeriv ℝ i F r = 0 :=
      notMem_support.mp (fun H => hr
        (closure_minimal hs isClosed_Icc (support_iteratedFDeriv_subset i H)))
    have hI : Integrable (fun r => ‖iteratedFDeriv ℝ i F r‖) := by
      have H := S.integrable_pow_mul_iteratedFDeriv volume 0 i
      change Integrable (fun r => ‖r‖ ^ (0 : ℕ) * ‖iteratedFDeriv ℝ i F r‖) at H
      simpa only [pow_zero, one_mul] using H
    calc
      _ = ∫ r in Icc a b, ‖iteratedFDeriv ℝ i F r‖ := by
        rw [← integral_indicator measurableSet_Icc]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun r => by
          by_cases hr : r ∈ Icc a b
          · simp [hr]
          · simp [hr, hz r hr]
      _ ≤ ∫ _r in Icc a b, B i :=
        setIntegral_mono_on hI.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
          (fun r hr => by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hB i r hr)
      _ = B i * (b - a) := by
        rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := F)
    (K := 0) (N := ⊤) (k := 0) (n := n) hF
    (fun k l _ _ => S.integrable_pow_mul_iteratedFDeriv volume k l) (by simp) (by simp) ξ
  simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero,
    zero_add, Finset.range_one, Finset.singleton_product, Finset.sum_map] at h
  apply h.trans
  rw [mul_assoc, Finset.mul_sum (s := Finset.range (n + 1)) (f := B)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  change (∫ r, |r| ^ (0 : ℕ) * ‖iteratedFDeriv ℝ i F r‖) ≤ (b - a) * B i
  simpa only [pow_zero, one_mul, mul_comm (b - a)] using hi i


private theorem radialDensity_comp (U : Space3 ≃ₗᵢ[ℝ] Space3) (f : Space3 → ℂ) (u : Space3) :
    radialDensity (f ∘ U) u = radialDensity f (U u) := by
  funext r
  by_cases hr : 0 < r <;> simp [radialDensity, hr]

private theorem radial_integral_fourier {a b : ℝ} (ha : 0 < a) {f : Space3 → ℂ}
    (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0) {u : Space3} (hu : ‖u‖ = 1) (T s t : ℝ) :
    (∫ r in Icc a b, (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) t * (wave T r * f (r • u)))) =
      𝓕 (radialDensity f u) (s * t - T / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let F (r : ℝ) :=
    Complex.exp (↑(-2 * Real.pi * r * (s * t - T / (2 * Real.pi))) * Complex.I) • radialDensity f u r
  change _ = ∫ r, F r
  have hE : (∫ r, F r) = ∫ r in Icc a b, F r := by
    calc
      _ = ∫ r in (Set.univ : Set ℝ), F r := setIntegral_univ.symm
      _ = _ := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (Set.subset_univ _) fun r hr => by
          have hz : radialDensity f u r = 0 :=
            notMem_support.mp (fun h => hr.2 (radialDensity_support hs hu h))
          simp [F, hz]
  rw [hE]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  have hr₀ : 0 < r := ha.trans_le hr.1
  have hphase : wave (-2 * Real.pi * r * s) t * wave T r =
      Complex.exp (↑(-2 * Real.pi * r * (s * t - T / (2 * Real.pi))) * Complex.I) := by
    rw [wave, wave, ← Complex.exp_add]
    congr 1
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  change (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) t * (wave T r * f (r • u))) = F r
  dsimp only [F]
  rw [radialDensity, ite_eq_left hr₀, ← mul_assoc, hphase]
  exact smul_comm (r ^ 2 : ℝ)
    (Complex.exp (↑(-2 * Real.pi * r * (s * t - T / (2 * Real.pi))) * Complex.I)) (f (r • u))

/-- Spatial frequencies within half the travel phase have all orders of
decay. The radial derivative bounds refer to the zero-extended physical
radial density, including its spherical Jacobian. -/
theorem near_fourier_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f) (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hRadial : ∀ u : Space3, ‖u‖ = 1 → ∀ i, ∀ r ∈ Icc a b,
      ‖iteratedDeriv i (radialDensity f u) r‖ ≤ B i)
    (n : ℕ) {T : ℝ} (hT : T ≠ 0) (x : Space3) (hx : 4 * Real.pi * ‖x‖ ≤ |T|) :
    ‖𝓕 (marked T f) x‖ ≤ (2 * Real.pi) * 2 *
      ((2 : ℝ) ^ n * (b - a) * (∑ i ∈ Finset.range (n + 1), B i) / (|T| / (4 * Real.pi)) ^ n) := by
  obtain ⟨U, hU⟩ := rotate_axis x
  let g := f ∘ U
  have hg : ContDiff ℝ ∞ g := hf.comp U.toContinuousLinearEquiv.contDiff
  have hgs : ∀ k, ‖k‖ ∉ Icc a b → g k = 0 := by
    intro k hk
    exact hs (U k) (by simpa only [U.norm_map] using hk)
  conv_lhs => rw [← hU]
  rw [← Real.fourier_comp_linearIsometry, marked_comp,
    polar_integral ha hg.continuous hgs T ‖x‖, swap_radial (by
      unfold wave meridian equator
      fun_prop)]
  let K := (2 : ℝ) ^ n * (b - a) * (∑ i ∈ Finset.range (n + 1), B i)
  let d := |T| / (4 * Real.pi)
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) (Finset.sum_nonneg fun i _ => hB i)
  have hd : 0 < d := by dsimp [d]; positivity
  have hrad (φ t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      ‖∫ r in Icc a b, (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * ‖x‖) t *
        (wave T r * g (r • meridian axis (equator φ) t)))‖ ≤ K / d ^ n := by
    let u := meridian axis (equator φ) t
    have hu : ‖u‖ = 1 := meridian_norm t φ ⟨ht.1.le, ht.2.le⟩
    let ξ := ‖x‖ * t - T / (2 * Real.pi)
    have ht' : |t| ≤ 1 := (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    have hx' : ‖x‖ ≤ d := (le_div_iff₀ (by positivity)).mpr (by
      simpa only [mul_comm ‖x‖] using hx)
    have hξ : d ≤ |ξ| := by
      have htri : |T / (2 * Real.pi)| ≤ |‖x‖ * t| + |ξ| := by
        have he : T / (2 * Real.pi) = ‖x‖ * t - ξ := by dsimp [ξ]; ring
        rw [he]
        exact abs_sub _ _
      have h1 : |‖x‖ * t| ≤ d := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
        exact (mul_le_of_le_one_right (norm_nonneg x) ht').trans hx'
      have h2 : |T / (2 * Real.pi)| = 2 * d := by
        rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        dsimp [d]
        ring
      linarith
    have hRad : ∀ i, ∀ r ∈ Icc a b, ‖iteratedDeriv i (radialDensity g u) r‖ ≤ B i := by
      rw [radialDensity_comp U f u]
      exact hRadial (U u) (by simpa only [U.norm_map] using hu)
    have h := radial_fourier_decay hab (radialDensity_smooth ha hg hgs hu)
      (radialDensity_support hgs hu) B hRad n ξ
    rw [radial_integral_fourier ha hgs hu]
    change ‖𝓕 (radialDensity g u) ξ‖ ≤ K / d ^ n
    exact (le_div_iff₀ (pow_pos hd n)).mpr <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hξ n) (norm_nonneg _)).trans
        (by simpa only [mul_comm ‖𝓕 (radialDensity g u) ξ‖, K] using h)
  have htvol : (volume : Measure ℝ).real (Ioo (-1 : ℝ) 1) = 2 := by
    rw [measureReal_def, Real.volume_Ioo]
    norm_num
  have hφvol : (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hinner (φ : ℝ) := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
    (s := Ioo (-1 : ℝ) 1) (by simp) (hrad φ)
  have houter := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
    (s := Ioo (-Real.pi) Real.pi) (C := K / d ^ n * 2) (by simp)
    (fun φ _ => by simpa only [htvol] using hinner φ)
  rw [hφvol] at houter
  exact houter.trans_eq (by ring)


/-- The supremum used by the convolution operator. The constant is explicit
in the annulus, ambient first jet, and radial first jet. -/
theorem uniform_fourier_bound {a b B₀ B₁ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) {f : Space3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ k, ‖k‖ ∉ Icc a b → f k = 0)
    (h₀ : ∀ k, ‖k‖ ∈ Icc a b → ‖f k‖ ≤ B₀)
    (h₁ : ∀ k, ‖k‖ ∈ Icc a b → ‖fderiv ℝ f k‖ ≤ B₁)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hRadial : ∀ u : Space3, ‖u‖ = 1 → ∀ i, ∀ r ∈ Icc a b,
      ‖iteratedDeriv i (radialDensity f u) r‖ ≤ B i)
    {T : ℝ} (hT : T ≠ 0) (x : Space3) :
    ‖𝓕 (marked T f) x‖ ≤
      max (32 * Real.pi ^ 2 * (b - a) * (B 0 + B 1))
        ((b - a) * b ^ 2 * (2 * B₀ + 2 * (b * B₁) * Real.pi) * (4 * Real.pi / a)) / |T| := by
  let C₁ := 32 * Real.pi ^ 2 * (b - a) * (B 0 + B 1)
  let C₂ := (b - a) * b ^ 2 * (2 * B₀ + 2 * (b * B₁) * Real.pi) * (4 * Real.pi / a)
  have hTabs : 0 < |T| := abs_pos.mpr hT
  have hb : 0 ≤ b := ha.le.trans hab
  by_cases hx : 4 * Real.pi * ‖x‖ ≤ |T|
  · have h := near_fourier_bound ha hab hf hs B hB hRadial 1 hT x hx
    simp only [pow_one, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add] at h
    have he : (2 * Real.pi) * 2 * (2 * (b - a) * (B 0 + B 1) / (|T| / (4 * Real.pi))) =
        C₁ / |T| := by
      dsimp [C₁]
      field_simp
      ring
    rw [he] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left C₁ C₂) hTabs.le)
  · have hpos : 0 < ‖x‖ := by
      have H := lt_of_not_ge hx
      by_contra! hz
      have hprod : 4 * Real.pi * ‖x‖ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
      exact (hTabs.trans (H.trans_le hprod)).false
    have h := far_fourier_bound ha hab hB₀ hB₁ (hf.of_le (by simp)) hs h₀ h₁ T hpos
    have hmin : |T| / (4 * Real.pi) ≤ ‖x‖ := (div_le_iff₀ (by positivity)).mpr
      (by simpa only [mul_comm ‖x‖] using (lt_of_not_ge hx).le)
    have hden : 0 < 2 * Real.pi * a * (|T| / (4 * Real.pi)) := by positivity
    have hq : (2 * B₀ + 2 * (b * B₁) * Real.pi) / (2 * Real.pi * a * ‖x‖) ≤
        (2 * B₀ + 2 * (b * B₁) * Real.pi) / (2 * Real.pi * a * (|T| / (4 * Real.pi))) :=
      div_le_div_of_nonneg_left (by positivity) hden
        (mul_le_mul_of_nonneg_left hmin (by positivity))
    have he : (b - a) * (2 * Real.pi) * b ^ 2 *
        ((2 * B₀ + 2 * (b * B₁) * Real.pi) / (2 * Real.pi * a * (|T| / (4 * Real.pi)))) =
        C₂ / |T| := by
      dsimp [C₂]
      field_simp
    exact h.trans ((mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by positivity)) (sq_nonneg b))).trans
        (he.le.trans (div_le_div_of_nonneg_right (le_max_right C₁ C₂) hTabs.le)))

end QG.Scalar.Binding.ReceiptFarSpatial
