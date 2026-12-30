import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSpatial

/-! The exact radial convolution in the original three-dimensional
Lebesgue measure, using the cosine coordinate of the existing chart. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel hiding axis
open scoped Convolution Interval RealInnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.ReceiptFarPolarChart (Cartesian chart integral_chart integrableOn_chart_iff integral_nested)
open QG.Scalar.Binding.ReceiptFarOscillation (meridian)
open private axis axis_norm equator polar_eq meridian_norm inner_axis rotate_axis
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSpatial

private theorem marker_cosine_integral {G : ℝ → ℝ} (hG : Continuous G) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    (∫ t in Ioo (-1 : ℝ) 1, G (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * t))) =
      (∫ v in |r - s|..r + s, v * G v) / (r * s) := by
  let L (t : ℝ) := Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * t)
  let P (u : ℝ) := ∫ v in (0 : ℝ)..u, v * G v
  have hG' : Continuous (fun v => v * G v) := continuous_id.mul hG
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hP : Continuous P := (intervalIntegral.differentiable_integral_of_continuous hG').continuous
  have hD (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (P ∘ L) (-(r * s) * G (L t)) t := by
    have hpos : 0 < r ^ 2 + s ^ 2 - 2 * r * s * t := by
      nlinarith [mul_pos (mul_pos hr hs) (sub_pos.mpr ht.2), sq_nonneg (r - s)]
    have hInner : HasDerivAt L (-(2 * r * s) / (2 * L t)) t := by
      simpa only [L, Pi.sub_apply, id, mul_one, zero_sub] using ((hasDerivAt_const t (r ^ 2 + s ^ 2)).sub
        ((hasDerivAt_id t).const_mul (2 * r * s))).sqrt hpos.ne'
    have hOuter : HasDerivAt P (L t * G (L t)) (L t) :=
      intervalIntegral.integral_hasDerivAt_right (hG'.intervalIntegrable _ _)
        hG'.aestronglyMeasurable.stronglyMeasurableAtFilter hG'.continuousAt
    have hLt : 0 < L t := Real.sqrt_pos.mpr hpos
    convert hOuter.comp t hInner using 1
    field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (-1 : ℝ) ≤ 1 by norm_num) (hP.comp hL).continuousOn hD
    (((hG.comp hL).const_mul (-(r * s))).intervalIntegrable _ _)
  have hLeft : L (-1) = r + s := by
    unfold L
    rw [show r ^ 2 + s ^ 2 - 2 * r * s * -1 = (r+s)^2 by ring, Real.sqrt_sq (by positivity)]
  have hRight : L 1 = |r-s| := by
    unfold L
    rw [show r ^ 2 + s ^ 2 - 2 * r * s * 1 = (r-s)^2 by ring, Real.sqrt_sq_eq_abs]
  have hSub := intervalIntegral.integral_interval_sub_left
    (hG'.intervalIntegrable (μ := volume) 0 (r+s))
    (hG'.intervalIntegrable 0 |r-s|)
  rw [intervalIntegral.integral_const_mul, Function.comp_apply, Function.comp_apply,
    hRight, hLeft] at hFTC
  change -(r * s) * (∫ t in (-1 : ℝ)..1, G (L t)) =
    (∫ v in (0 : ℝ)..|r-s|, v * G v) - ∫ v in (0 : ℝ)..r+s, v * G v at hFTC
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
    eq_div_iff (mul_pos hr hs).ne']
  nlinarith only [hFTC, hSub]

/-- For radial profiles in three Euclidean dimensions the two radii range
from the difference to the sum. The exact Lebesgue coefficient is `2π/s`
where `s` is the norm of the evaluation point. -/
theorem oneDate_radial_convolution (F G : ℝ → ℝ) (hG : Continuous G) {x : Space3} (hx : x ≠ 0)
    (hi : Integrable (fun y : Space3 => F ‖y‖ * G ‖x - y‖)) :
    (∫ y : Space3, F ‖y‖ * G ‖x - y‖) =
      (2 * Real.pi / ‖x‖) * ∫ r in Ioi (0 : ℝ), r * F r *
        (∫ v in |r - ‖x‖|..r + ‖x‖, v * G v) := by
  let s := ‖x‖
  have hs : 0 < s := norm_pos_iff.mpr hx
  obtain ⟨U, hU⟩ := rotate_axis x
  let H (y : Space3) := F ‖y‖ * G ‖s • axis - y‖
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hM : MeasurePreserving e volume (volume : Measure Space3) := PiLp.volume_preserving_toLp _
  have hEq (y : Space3) : F ‖U y‖ * G ‖x - U y‖ = H y := by
    dsimp only [H]
    rw [← hU, ← map_sub, U.norm_map, U.norm_map]
  have hI : Integrable H := ((U.measurePreserving.integrable_comp_emb
    U.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 hi).congr (.of_forall hEq)
  have hIe := (hM.integrable_comp_emb e.measurableEmbedding).2 hI
  have hPull := U.measurePreserving.integral_comp
    U.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y => F ‖y‖ * G ‖x-y‖)
  rw [← hPull, integral_congr_ae (.of_forall hEq), ← hM.integral_comp' H]
  change (∫ y, (H ∘ e) y) = _
  rw [integral_chart, integral_nested ((integrableOn_chart_iff _).2 hIe), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have hPoint (t φ : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      (r ^ 2 : ℝ) • (H ∘ e) (chart ![r, t, φ]) =
        r ^ 2 * F r * G (Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * t)) := by
    have hv : ‖r • meridian axis (equator φ) t‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr'.le, meridian_norm t φ ⟨ht.1.le, ht.2.le⟩, mul_one]
    have hw : ‖s • axis - r • meridian axis (equator φ) t‖ =
        Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * t) := by
      rw [← Real.sqrt_sq (norm_nonneg (s • axis - r • meridian axis (equator φ) t)),
        norm_sub_sq_real, real_inner_comm, inner_axis, hv, norm_smul,
        Real.norm_of_nonneg hs.le, axis_norm, mul_one]
      congr 1
      ring
    simp only [Function.comp_apply, e, MeasurableEquiv.coe_toLp, polar_eq, H, hv, hw, smul_eq_mul]
    ring
  have hφ (φ : ℝ) :
      (∫ t in Ioo (-1 : ℝ) 1, (r ^ 2 : ℝ) • (H ∘ e) (chart ![r,t,φ])) =
        (r ^ 2 * F r) * ((∫ v in |r - s|..r + s, v * G v) / (r * s)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht => hPoint t φ ht), integral_const_mul,
      marker_cosine_integral hG hr' hs]
  change (∫ φ in Ioo (-Real.pi) Real.pi, ∫ t in Ioo (-1 : ℝ) 1,
    (r ^ 2 : ℝ) • (H ∘ e) (chart ![r,t,φ])) = _
  rw [setIntegral_congr_fun measurableSet_Ioo (fun φ _ => hφ φ), setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
  change (Real.pi - -Real.pi) * (r ^ 2 * F r * ((∫ v in |r-s|..r+s, v * G v)/(r*s))) =
    (2 * Real.pi / s) * (r * F r * ∫ v in |r-s|..r+s, v * G v)
  field_simp
  ring

end QG.Scalar.Laboratory
