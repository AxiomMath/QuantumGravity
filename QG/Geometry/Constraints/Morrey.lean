import QG.Geometry.Constraints.Sphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The scale-invariant point evaluation estimate on balls in Euclidean three-space. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Pointwise
namespace QG.Geometry
open ScalarModel

local notation "vol" => (volume : Measure Space3)

private def ballL4 (g : Function3) (x : Space3) (r : ℝ) : ℝ :=
  (eLpNorm g 4 ((vol).restrict (ball x r))).toReal

private theorem space3_finrank : Module.finrank ℝ Space3 = 3 := by simp [Space3]

private theorem ball_volume_scale (x : Space3) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    (vol).real (ball x (t * r)) = t ^ 3 * (vol).real (ball x r) := by
  rw [(vol).addHaar_real_ball_center x r]
  simp [measureReal_def, (vol).addHaar_ball_mul x ht r, ENNReal.toReal_mul,
    pow_nonneg ht]

private theorem memLp_four_ball {g : Function3} (hg : Continuous g) (x : Space3) (r : ℝ) :
    MemLp g 4 ((vol).restrict (ball x r)) := by
  have : IsFiniteMeasure ((vol).restrict (ball x r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).bddAbove_image hg.norm.continuousOn
  apply MemLp.of_bound hg.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := vol) (measurableSet_ball (x := x) (ε := r))] with y hy
  exact hC ⟨y, ball_subset_closedBall hy, rfl⟩

private theorem integral_norm_ball_le {g : Function3} (hg : Continuous g) (x : Space3) (r : ℝ) :
    (∫ y in ball x r, ‖g y‖) ≤ ((vol).real (ball x r)) ^ (3 / 4 : ℝ) * ballL4 g x r := by
  have hm := memLp_four_ball hg x r
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 4)
    (by norm_num) hm.aestronglyMeasurable
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) = (3 / 4 : ℝ) := by
    norm_num
  rw [hexp, Measure.restrict_apply_univ, eLpNorm_one_eq_lintegral_enorm
    hm.aestronglyMeasurable] at h
  have hfin : eLpNorm g 4 ((vol).restrict (ball x r)) * vol (ball x r) ^ (3 / 4 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top hm.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
  have hreal := ENNReal.toReal_mono hfin h
  rw [← integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, mul_comm] at hreal
  exact hreal

private theorem integral_translate_ball (g : Function3) (x : Space3) (r : ℝ) :
    (∫ y in ball (0 : Space3) r, g (x + y)) = ∫ y in ball x r, g y := by
  have hm := (measurePreserving_add_left vol x).restrict_preimage
    (measurableSet_ball (x := x) (ε := r))
  have he : (fun y : Space3 => x + y) ⁻¹' ball x r = ball (0 : Space3) r := by
    ext y
    simp [mem_ball, dist_eq_norm]
  rw [he] at hm
  exact hm.integral_comp (MeasurableEquiv.addLeft x).measurableEmbedding g

private theorem ballL4_mono {g : Function3} (hg : Continuous g) (x : Space3)
    {s r : ℝ} (hsr : s ≤ r) : ballL4 g x s ≤ ballL4 g x r :=
  ENNReal.toReal_mono (memLp_four_ball hg x r).eLpNorm_ne_top
    (eLpNorm_mono_measure g (Measure.restrict_mono (ball_subset_ball hsr) le_rfl))

private theorem integral_dilate_ball_le {g : Function3} (hg : Continuous g) (x : Space3)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ y in ball (0 : Space3) r, ‖g (x + t • y)‖) ≤
      t ^ (-3 / 4 : ℝ) * (((vol).real (ball x r)) ^ (3 / 4 : ℝ) * ballL4 g x r) := by
  have he := (vol).setIntegral_comp_smul_of_pos (fun y => ‖g (x + y)‖) (ball (0 : Space3) r) ht
  rw [_root_.smul_ball ht.ne', smul_zero, Real.norm_of_nonneg ht.le, space3_finrank,
    smul_eq_mul, integral_translate_ball (fun y => ‖g y‖) x (t * r)] at he
  rw [he]
  have hs : t * r ≤ r := by nlinarith
  calc
    _ ≤ (t ^ 3)⁻¹ * (((vol).real (ball x (t * r))) ^ (3 / 4 : ℝ) * ballL4 g x (t * r)) :=
      mul_le_mul_of_nonneg_left (integral_norm_ball_le hg x (t * r)) (by positivity)
    _ ≤ (t ^ 3)⁻¹ * (((vol).real (ball x (t * r))) ^ (3 / 4 : ℝ) * ballL4 g x r) := by
      gcongr
      exact ballL4_mono hg x hs
    _ = _ := by
      have hv : 0 ≤ (vol).real (ball x r) := ENNReal.toReal_nonneg
      rw [ball_volume_scale x ht.le, Real.mul_rpow (pow_nonneg ht.le _) hv,
        ← Real.rpow_natCast_mul ht.le, ← Real.rpow_natCast t 3, ← Real.rpow_neg ht.le]
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add ht]
      norm_num [mul_assoc]

private theorem fderiv_bound (f : Function3) (z y : Space3) {r : ℝ} (hy : ‖y‖ ≤ r) :
    ‖fderiv ℝ f z y‖ ≤ r * ∑ i, ‖partialD f i z‖ := by
  have hy' : (∑ i : Axis, y i • axis i) = y := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using
      (EuclideanSpace.basisFun Axis ℝ).sum_repr y
  have h : fderiv ℝ f z y = ∑ i, y i * partialD f i z := by
    conv_lhs => rw [← hy', map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  rw [h, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le y i).trans hy) (norm_nonneg _)

private theorem ray_estimate {f : Function3} (hf : ContDiff ℝ 1 f)
    (x y : Space3) {r : ℝ} (hy : ‖y‖ ≤ r) :
    ‖f x‖ ≤ ‖f (x + y)‖ + r * ∑ i, ∫ t in Ioc (0 : ℝ) 1, ‖partialD f i (x + t • y)‖ := by
  have hpath : Continuous (fun t : ℝ => x + t • y) := by fun_prop
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • y))
      (fderiv ℝ f (x + t • y) y) t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const y).const_add x)
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hd
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (x + t • y) y) :=
    ((hf.continuous_fderiv (by norm_num)).comp hpath).clm_apply continuous_const
  have hcomp (i : Axis) : Continuous (fun t : ℝ => ‖partialD f i (x + t • y)‖) :=
    (((partialD_smooth (m := 0) (by simpa using hf) i).continuous).comp hpath).norm
  have hFTC : (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ f (x + t • y) y) = f (x + y) - f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa only [one_smul, zero_smul, add_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        (hc.intervalIntegrable 0 1))
  have h1 : ‖f x‖ ≤ ‖f (x + y)‖ + ‖f (x + y) - f x‖ := by
    rw [← norm_sub_rev]
    exact norm_le_insert' _ _
  have hi (i : Axis) : IntegrableOn (fun t : ℝ => ‖partialD f i (x + t • y)‖)
      (Ioc (0 : ℝ) 1) := (hcomp i).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hbound : (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • y) y‖) ≤
      ∫ t in Ioc (0 : ℝ) 1, r * ∑ i, ‖partialD f i (x + t • y)‖ := by
    apply integral_mono_ae
    · exact hc.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (integrable_finsetSum _ (fun i _ => hi i)).const_mul r
    · exact Eventually.of_forall fun t => fderiv_bound f _ y hy
  calc
    ‖f x‖ ≤ ‖f (x + y)‖ + ‖f (x + y) - f x‖ := h1
    _ ≤ ‖f (x + y)‖ + ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • y) y‖ := by
      rw [← hFTC]
      exact add_le_add_right (norm_integral_le_integral_norm _) _
    _ ≤ _ := by
      rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_const_mul]
      exact add_le_add_right hbound _

private theorem integrable_ray_product {g : Function3} (hg : Continuous g) (x : Space3) (r : ℝ) :
    Integrable (fun z : Space3 × ℝ => ‖g (x + z.2 • z.1)‖)
      (((vol).restrict (ball (0 : Space3) r)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  have hc : Continuous (fun z : Space3 × ℝ => ‖g (x + z.2 • z.1)‖) :=
    (hg.comp (by fun_prop)).norm
  exact (hc.continuousOn.integrableOn_compact
    ((isCompact_closedBall (0 : Space3) r).prod isCompact_Icc)).mono_set
    (Set.prod_mono ball_subset_closedBall Ioc_subset_Icc_self)

private theorem integral_ray_le {g : Function3} (hg : Continuous g) (x : Space3)
    {r : ℝ} (hr : 0 < r) :
    (∫ y in ball (0 : Space3) r, ∫ t in Ioc (0 : ℝ) 1, ‖g (x + t • y)‖) ≤
      4 * ((vol).real (ball x r) ^ (3 / 4 : ℝ) * ballL4 g x r) := by
  have hi := integrable_ray_product hg x r
  rw [integral_integral_swap (f := fun (y : Space3) (t : ℝ) => ‖g (x + t • y)‖) hi]
  have ht : IntegrableOn (fun t => t ^ (-3 / 4 : ℝ)) (Ioc (0 : ℝ) 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num)).1
  have hval : (∫ t in Ioc (0 : ℝ) 1, t ^ (-3 / 4 : ℝ)) = 4 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  let C := (vol).real (ball x r) ^ (3 / 4 : ℝ) * ballL4 g x r
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, t ^ (-3 / 4 : ℝ) * C := by
      apply integral_mono_ae hi.integral_prod_right (ht.mul_const C)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ))
        (b := 1))] with t ht'
      exact integral_dilate_ball_le hg x hr ht'.1 ht'.2
    _ = _ := by rw [integral_mul_const, hval]

private theorem averaged_point_evaluation {f : Function3} (hf : ContDiff ℝ 1 f)
    (x : Space3) {r : ℝ} (hr : 0 < r) :
    (vol).real (ball x r) * ‖f x‖ ≤ (vol).real (ball x r) ^ (3 / 4 : ℝ) *
      (ballL4 f x r + 4 * r * ∑ i, ballL4 (partialD f i) x r) := by
  let B := ball (0 : Space3) r
  let ray (i : Axis) (y : Space3) :=
    ∫ t in Ioc (0 : ℝ) 1, ‖partialD f i (x + t • y)‖
  have hc (i : Axis) : Continuous (partialD f i) :=
    (partialD_smooth (m := 0) (by simpa using hf) i).continuous
  have hY (i : Axis) : IntegrableOn (ray i) B :=
    (integrable_ray_product (hc i) x r).integral_prod_left
  have hFc : Continuous (fun y => ‖f (x + y)‖) :=
    (hf.continuous.comp (continuous_const.add continuous_id)).norm
  have hF : IntegrableOn (fun y => ‖f (x + y)‖) B :=
    (hFc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) r)).mono_set
      ball_subset_closedBall
  have : IsFiniteMeasure ((vol).restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hW : (∫ y in B, ‖f x‖) ≤ ∫ y in B, ‖f (x + y)‖ + r * ∑ i, ray i y := by
    apply integral_mono_ae (integrable_const _) (hF.add ((integrable_finsetSum _ fun i _ =>
      hY i).const_mul r))
    filter_upwards [ae_restrict_mem (μ := vol) (show MeasurableSet B from measurableSet_ball)]
      with y hy
    exact ray_estimate hf x y (le_of_lt (mem_ball_zero_iff.mp hy))
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
    ← (vol).addHaar_real_ball_center x r, integral_add hF ((integrable_finsetSum _ fun i _ =>
      hY i).const_mul r), integral_const_mul, integral_finsetSum _ (fun i _ => hY i),
    integral_translate_ball (fun y => ‖f y‖) x r] at hW
  have hsum : (∑ i, ∫ y in B, ray i y) ≤
      ∑ i, 4 * ((vol).real (ball x r) ^ (3 / 4 : ℝ) * ballL4 (partialD f i) x r) :=
    Finset.sum_le_sum fun i _ => integral_ray_le (hc i) x hr
  refine hW.trans ((add_le_add (integral_norm_ball_le hf.continuous x r)
    (mul_le_mul_of_nonneg_left hsum hr.le)).trans_eq ?_)
  simp only [← Finset.mul_sum]
  ring

private theorem ball_volume_pos (x : Space3) {r : ℝ} (hr : 0 < r) :
    0 < (vol).real (ball x r) :=
  ENNReal.toReal_pos
    (isOpen_ball.measure_pos vol ⟨x, mem_ball_self hr⟩).ne' measure_ball_lt_top.ne

/-- The local (L^4) estimate for evaluating a (C^1) field at a ball's center.
The derivative along each ray is averaged over the ball. At ray parameter
(t), Haar scaling and Hölder give the integrable factor (t^{-3/4}). -/
theorem exists_morrey_ball_constant :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : Function3), ContDiff ℝ 1 f →
      ∀ (x : Space3) (r : ℝ), 0 < r →
        ‖f x‖ ≤ K *
          (r ^ (-3 / 4 : ℝ) * (eLpNorm f 4 (volume.restrict (ball x r))).toReal +
            r ^ (1 / 4 : ℝ) *
              ∑ i : Axis, (eLpNorm (partialD f i) 4 (volume.restrict (ball x r))).toReal) := by
  let U := (vol).real (ball (0 : Space3) 1)
  have hU : 0 < U := ball_volume_pos 0 zero_lt_one
  refine ⟨4 * U ^ (-1 / 4 : ℝ), by positivity, ?_⟩
  intro f hf x r hr
  let V := (vol).real (ball x r)
  let F := ballL4 f x r
  let D := ∑ i, ballL4 (partialD f i) x r
  have hV : 0 < V := ball_volume_pos x hr
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hvol : V ^ (3 / 4 : ℝ) = V * V ^ (-1 / 4 : ℝ) := by
    calc
      _ = V ^ (1 + (-1 / 4 : ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add hV, Real.rpow_one]
  have hscale : V ^ (-1 / 4 : ℝ) = U ^ (-1 / 4 : ℝ) * r ^ (-3 / 4 : ℝ) := by
    have he : V = r ^ 3 * U := by
      simpa only [mul_one, (vol).addHaar_real_ball_center x 1] using
        (ball_volume_scale x hr.le 1)
    rw [he, Real.mul_rpow (pow_nonneg hr.le _) hU.le,
      ← Real.rpow_natCast_mul hr.le, mul_comm]
    norm_num
  have hpower : r * r ^ (-3 / 4 : ℝ) = r ^ (1 / 4 : ℝ) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (-3 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; norm_num
  change ‖f x‖ ≤ (4 * U ^ (-1 / 4 : ℝ)) * (r ^ (-3 / 4 : ℝ) * F + r ^ (1 / 4 : ℝ) * D)
  calc
    ‖f x‖ ≤ V ^ (-1 / 4 : ℝ) * (F + 4 * r * D) := by
      apply le_of_mul_le_mul_left _ hV
      rw [← mul_assoc, ← hvol]
      exact averaged_point_evaluation hf x hr
    _ = U ^ (-1 / 4 : ℝ) * (r ^ (-3 / 4 : ℝ) * F + 4 * (r * r ^ (-3 / 4 : ℝ)) * D) := by
      rw [hscale]
      ring
    _ ≤ _ := by
      rw [hpower]
      have hp : 0 ≤ U ^ (-1 / 4 : ℝ) * r ^ (-3 / 4 : ℝ) * F := by positivity
      nlinarith only [hp]

end QG.Geometry
