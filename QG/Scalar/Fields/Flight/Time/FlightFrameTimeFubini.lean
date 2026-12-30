import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAngular

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Geometry QG.Scalar.Laboratory MeasureTheory Set
open Barriers (modes)
open scoped ContDiff

set_option autoImplicit false

open private crossMatrix_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor
open private coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen

private theorem timeCurl_continuous (m : ModeIndex) (i : Axis) :
    Continuous (fun n : Angle => oddCurl (modes.atMode m) n.val i) := by
  let Y := modes.atMode m
  have hD (j : Axis) : Continuous (partialD Y j) :=
    (partialD_smooth (m := 0) (modes.smooth m.degree m.component 1) j).continuous
  have hPartial (j : Axis) : Continuous (fun x => flatFaceSpherePartial Y j x) :=
    (hD j).sub ((coordinate_smooth j 0).continuous.mul
      (continuous_finsetSum _ fun k _ => (coordinate_smooth k 0).continuous.mul (hD k)))
  have hFormula (n : Angle) : oddCurl Y n.val i =
      ∑ j : Axis, -(crossMatrix n.val i j) * flatFaceSpherePartial Y j n.val := by
    change (∑ j : Axis, (-crossMatrix n.val) i j * sphereGradient Y n.val j) = _
    simp only [Matrix.neg_apply,
      flatFaceSpherePartial_eq_gradient Y _ (mem_sphere_zero_iff_norm.mp n.property)]
  change Continuous (fun n : Angle => oddCurl Y n.val i)
  simp_rw [hFormula]
  exact continuous_finsetSum _ fun j _ =>
    (((crossMatrix_smooth i j).continuous.comp continuous_subtype_val).neg).mul
      ((hPartial j).comp continuous_subtype_val)

theorem flight_frame_time_fubini {l : ℝ} (hl : 0 < l)
    {v : ℝ → Axis → Space3 → ℂ}
    (hv : ∀ i, ContinuousOn (fun p : ℝ × Angle => v p.1 i p.2.val) (Icc 0 l ×ˢ Set.univ))
    (m : ModeIndex) :
    (∫ t in (0:ℝ)..l, ∫ n : Angle, ∑ i : Axis,
      v t i n.val * (oddCurl (modes.atMode m) n.val i : ℂ) ∂solid) =
    (∫ n : Angle, ∑ i : Axis,
      (∫ t in (0:ℝ)..l, v t i n.val) * (oddCurl (modes.atMode m) n.val i : ℂ) ∂solid) := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let C (i : Axis) (n : Angle) := (oddCurl (modes.atMode m) n.val i : ℂ)
  let P (p : ℝ × Angle) := ∑ i : Axis, v p.1 i p.2.val * C i p.2
  have hC (i : Axis) : Continuous (C i) :=
    Complex.continuous_ofReal.comp (timeCurl_continuous m i)
  have hP : ContinuousOn P (Icc 0 l ×ˢ Set.univ) :=
    continuousOn_finsetSum _ fun i _ => (hv i).mul ((hC i).comp continuous_snd).continuousOn
  have hInt : Integrable P ((volume.restrict (uIoc (0:ℝ) l)).prod solid) := by
    rw [uIoc_of_le hl.le, ← Measure.restrict_univ (μ := solid), Measure.prod_restrict]
    exact (hP.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  refine (intervalIntegral_integral_swap (f := fun t n => P (t,n)) hInt).trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun n => ?_
  have hvTime (i : Axis) : IntervalIntegrable (fun t => v t i n.val) volume 0 l :=
    ((hv i).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ n⟩)).intervalIntegrable_of_Icc hl.le
  change (∫ t in (0:ℝ)..l, ∑ i : Axis, v t i n.val * C i n) = _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hvTime i).mul_const (C i n))]
  simp only [intervalIntegral.integral_mul_const, C]

theorem flight_frame_time_complex {v : Axis → Space3 → ℂ}
    (hr : ∀ i, ContDiff ℝ ∞ (fun x => (v i x).re))
    (hi : ∀ i, ContDiff ℝ ∞ (fun x => (v i x).im))
    {M : ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ n : Angle, ‖(angularLaplace^[7])
      (flightFrameTimeDiv (fun i x => (v i x).re)) n.val‖ ≤ M)
    (h₂ : ∀ n : Angle, ‖(angularLaplace^[7])
      (flightFrameTimeDiv (fun i x => (v i x).im)) n.val‖ ≤ M)
    (m : ModeIndex) :
    (angular m)^7 * ‖∫ n : Angle, ∑ i : Axis,
      v i n.val * (oddCurl (modes.atMode m) n.val i : ℂ) ∂solid‖ ≤
      2 * (solid.real Set.univ + 1) * M := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  let C (i : Axis) (n : Angle) := oddCurl (modes.atMode m) n.val i
  let P (n : Angle) := ∑ i : Axis, v i n.val * (C i n : ℂ)
  have hv (i : Axis) : Continuous (v i) := by
    convert ((Complex.continuous_ofReal.comp (hr i).continuous).add
      ((Complex.continuous_ofReal.comp (hi i).continuous).mul continuous_const)) using 1
    exact funext fun x => (Complex.re_add_im (v i x)).symm
  have hP : Continuous P := continuous_finsetSum _ fun i _ =>
    ((hv i).comp continuous_subtype_val).mul
      (Complex.continuous_ofReal.comp (timeCurl_continuous m i))
  have hInt := hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := solid)
  have hRe : (∫ n, P n ∂solid).re = ∫ n : Angle, ∑ i : Axis, (v i n.val).re * C i n ∂solid := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hInt]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun n => by
      simp only [P, RCLike.re_eq_complex_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hIm : (∫ n, P n ∂solid).im = ∫ n : Angle, ∑ i : Axis, (v i n.val).im * C i n ∂solid := by
    rw [← RCLike.im_eq_complex_im, ← integral_im hInt]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun n => by
      simp only [P, RCLike.im_eq_complex_im, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hw : 0 ≤ (ScalarModel.Null.angular m)^7 := by unfold ScalarModel.Null.angular; positivity
  change (ScalarModel.Null.angular m)^7 * ‖∫ n, P n ∂solid‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hw).trans ?_
  rw [mul_add, hRe, hIm]
  exact (add_le_add (flight_frame_time_angular hr hM h₁ m)
    (flight_frame_time_angular hi hM h₂ m)).trans_eq (by ring)

end QG.Scalar.Fields
