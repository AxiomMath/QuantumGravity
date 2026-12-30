import QG.Scalar.Geometry.Dirichlet.PerturbHolder
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellTT
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A spatial support gain for the compact auxiliary tests of the action Hessian. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry MeasureTheory Set Metric Filter
open scoped ENNReal

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem rimShell_lpNorm_ballConstant {y : Space3} {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) :
    lpNorm ((closedBall y r).indicator fun _ => M) 3 volume =
      M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r) := by
  rw [lpNorm, eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet
    (by norm_num) (by norm_num), ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm,
    Real.norm_of_nonneg hM, ENNReal.toReal_ofNat, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  rw [Real.mul_rpow (pow_nonneg hr _) (by positivity), ← Real.rpow_natCast_mul hr]
  norm_num
  exact Or.inl (mul_comm _ _)

/-- For a term containing an undifferentiated auxiliary field, Hölder and
homogeneous Sobolev give one factor of the support radius. All norms and
integrals are with respect to spatial Lebesgue measure. -/
theorem rimShell_support_test {y : Space3} {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    {w g : Function3} (hw : Continuous w) (hwB : ∀ x ∈ closedBall y r, ‖w x‖ ≤ M)
    (hg : MemLp g 2 volume) (hg₀ : ∀ x ∉ closedBall y r, g x = 0) {a : Aux}
    (ha : QG.ScalarModel.variation a) {f : Function3} (hf : f ∈ auxFields a) :
    Integrable (fun x => w x * f x * g x) ∧
    |∫ x, w x * f x * g x| ≤
      (M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r)) *
        ((3 * compactSobolevConstant) * dirichlet a) * lpNorm g 2 volume := by
  let s := closedBall y r
  let v := s.indicator w
  let U := s.indicator fun _ => M
  have hU : MemLp U 3 volume :=
    memLp_indicator_const 3 measurableSet_closedBall.nullMeasurableSet M
      (.inr measure_closedBall_lt_top.ne)
  have hvU (x : Space3) : ‖v x‖ ≤ U x := by
    by_cases hx : x ∈ s
    · simpa only [v,U,Set.indicator_of_mem hx] using hwB x hx
    · simp only [v,U,Set.indicator_of_notMem hx,norm_zero,le_refl]
  have hv := hU.mono' (hw.aestronglyMeasurable.indicator measurableSet_closedBall)
    (Eventually.of_forall hvU)
  have hNorm : lpNorm v 3 volume ≤ M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r) :=
    (lpNorm_mono_real hU hvU).trans_eq (rimShell_lpNorm_ballConstant hr hM)
  obtain ⟨hf₆,hfB⟩ := auxField_sobolev ha hf
  obtain ⟨hi,hbound⟩ := spatial_holder_val_grad hv hf₆ hg
  have he : v * f * g = fun x => w x * f x * g x := by
    funext x
    by_cases hx : x ∈ s
    · simp only [Pi.mul_apply,v,Set.indicator_of_mem hx]
    · simp only [Pi.mul_apply,hg₀ x hx,mul_zero]
  rw [he] at hi hbound
  exact ⟨hi,hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hNorm hfB lpNorm_nonneg (by positivity)) lpNorm_nonneg)⟩

/-- The weighted longitudinal mixed term costs one support radius,
one spatial L² norm of the TT data and one auxiliary Dirichlet norm.
The gradient bound on the weight is only needed on the support. -/
theorem rimShell_weightedLongitudinal_bound (q : TT) {y : Space3} {r M : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ closedBall y r)
    {w : Function3} (hw : ContDiff ℝ 2 w)
    (hwB : ∀ j x, x ∈ closedBall y r → ‖partialD w j x‖ ≤ M)
    {a : Aux} (ha : QG.ScalarModel.variation a) {Y : Vector3} (hY : ∀ i, Y i ∈ auxFields a) :
    |∫ x, w x * (∑ i, ∑ j, q.val i j x * longitudinal Y i j x)| ≤
      2 * ((M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r)) *
        ((3 * compactSobolevConstant) * dirichlet a)) *
          (∑ i, ∑ j, lpNorm (q.val i j : Function3) 2 volume) := by
  have hc (i j : Axis) : HasCompactSupport (q.val i j : Function3) :=
    (isCompact_closedBall y r).of_isClosed_subset (isClosed_tsupport _) (hq i j)
  have hD (j : Axis) : Continuous (partialD w j) :=
    (partialD_smooth (m := 0) (hw.of_le (by norm_num)) j).continuous
  let C := (M * ((Real.pi * 4 / 3) ^ (1/3 : ℝ) * r)) *
    ((3 * compactSobolevConstant) * dirichlet a)
  let F (i j : Axis) (x : Space3) := partialD w j x * q.val i j x * Y i x
  have hF (i j : Axis) : Integrable (F i j) ∧
      |∫ x, F i j x| ≤ C * lpNorm (q.val i j : Function3) 2 volume := by
    simpa only [F,C,mul_right_comm] using
      (rimShell_support_test hr hM (hD j) (hwB j) ((q.val i j).memLp 2)
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun hs => hx (hq i j hs))) ha (hY i))
  rw [rimShell_tt_weightedLongitudinal q hc hw (fun i => (ha _ (hY i)).2 2)]
  change |-2 * ∫ x, ∑ i, ∑ j, F i j x| ≤ _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hF i j).1))]
  simp_rw [integral_finsetSum _ (fun j _ => (hF _ j).1)]
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hb (i : Axis) : |∑ j, ∫ x, F i j x| ≤ C * ∑ j, lpNorm (q.val i j : Function3) 2 volume := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (hF i j).2)
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i)


end QG.Scalar.Geometry.Dirichlet
