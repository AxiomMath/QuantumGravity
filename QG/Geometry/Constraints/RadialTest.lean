import QG.Geometry.Constraints.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Integrating an arbitrary compactly supported test of the radius from
the radius to infinity gives an admissible test on all of space. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Topology InnerProductSpace
namespace QG.Geometry
open ScalarModel

def exterior (φ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in Ioi r, φ t

def radialTest (φ : ℝ → ℝ) (x : Space3) : ℝ := exterior φ ‖x‖

variable {φ : ℝ → ℝ}

theorem exterior_deriv (h : Continuous φ) (hi : Integrable φ) (a : ℝ) :
    HasDerivAt (exterior φ) (-φ a) a := by
  have e (r : ℝ) : exterior φ r = (∫ x in r..a, φ x) + exterior φ a :=
    sub_eq_iff_eq_add.mp (intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn)
  rw [funext e]
  exact (intervalIntegral.integral_hasDerivAt_left hi.intervalIntegrable
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).add_const _

theorem radialTest_compact (hs : HasCompactSupport φ) : HasCompactSupport (radialTest φ) := by
  obtain ⟨R, hR⟩ := hs.isCompact.bddAbove
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  apply hx
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  by_contra ht'
  exact (lt_trans h ht).not_ge (hR (subset_tsupport φ ht'))

theorem radialTest_const (hi : Integrable φ) (hs : tsupport φ ⊆ Ioi 0) :
    radialTest φ =ᶠ[𝓝 0] fun _ => exterior φ 0 := by
  have he : φ =ᶠ[𝓝 0] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl (0 : ℝ) (hs h))
  obtain ⟨r, hr, hu⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [ball_mem_nhds (0 : Space3) hr] with x hx
  simp only [mem_ball, dist_zero_right] at hx
  apply Eq.symm
  rw [radialTest, exterior, exterior, ← sub_eq_zero, intervalIntegral.integral_Ioi_sub_Ioi
    hi.integrableOn (norm_nonneg _), intervalIntegral.integral_of_le (norm_nonneg _)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  exact hu (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_lt hx)

theorem radialTest_smooth (h : Continuous φ) (hi : Integrable φ) (hs : tsupport φ ⊆ Ioi 0) :
    ContDiff ℝ 1 (radialTest φ) := by
  have hc : ContDiff ℝ 1 (exterior φ) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun a => (exterior_deriv h hi a).differentiableAt, ?_⟩
    simp_rw [funext (fun a => (exterior_deriv h hi a).deriv)]
    exact h.neg
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (radialTest_const hi hs)
  exact hc.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

theorem radialTest_partialD (h : Continuous φ) (hi : Integrable φ) (i : Axis)
    {x : Space3} (hx : x ≠ 0) :
    partialD (radialTest φ) i x = -φ ‖x‖ * (x i / ‖x‖) := by
  have hn := norm_ne_zero_iff.mpr hx
  have hr := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  have hd := (exterior_deriv h hi ‖x‖).comp_hasFDerivAt x hr
  change fderiv ℝ (exterior φ ∘ norm) x (axis i) = _
  rw [hd.fderiv]
  simp [axis, EuclideanSpace.inner_single_right]
  ring_nf
  simp

theorem radialTest_sphere (h : Continuous φ) (hi : Integrable φ)
    (i : Axis) {r : ℝ} (hr : 0 < r) (n : UnitSphere) :
    partialD (radialTest φ) i (r • n.val) = -φ r * n.val i := by
  have hn : ‖n.val‖ = 1 := by simp
  have he : ‖r • n.val‖ = r := by rw [norm_smul, hn, Real.norm_of_nonneg hr.le, mul_one]
  rw [radialTest_partialD h hi i (norm_ne_zero_iff.mp (he.symm ▸ hr.ne')), he,
    PiLp.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hr.ne']

/-- Fubini for radial tests against any L¹ source, without pointwise
conditions on the source. -/
theorem radialTest_integral {f : Function3} (hf : Integrable f) (hi : Integrable φ) :
    (∫ x, radialTest φ x * f x) = ∫ r, φ r * ∫ x in ball 0 r, f x := by
  let F := fun x : Space3 => fun r : ℝ => if ‖x‖ < r then φ r * f x else 0
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm : MeasurableSet {z : Space3 × ℝ | ‖z.1‖ < z.2} :=
      measurableSet_lt measurable_fst.norm measurable_snd
    have he : Function.uncurry F = {z : Space3 × ℝ | ‖z.1‖ < z.2}.indicator
        (fun z => f z.1 * φ z.2) := by
      ext z
      simp [F, Set.indicator, mul_comm]
      rfl
    rw [he]
    exact (hf.mul_prod hi).indicator hm
  have hx (x : Space3) : (∫ r, F x r) = radialTest φ x * f x := by
    change (∫ r, (Ioi ‖x‖).indicator (fun r => φ r * f x) r) = _
    rw [integral_indicator measurableSet_Ioi, integral_mul_const]
    rfl
  have ht (r : ℝ) : (∫ x, F x r) = φ r * ∫ x in ball 0 r, f x := by
    have he : (fun x => F x r) = (ball 0 r).indicator (fun x => φ r * f x) := by
      funext x
      simp [F, Set.indicator]
    rw [he, integral_indicator measurableSet_ball, integral_const_mul]
  simpa only [hx, ht] using integral_integral_swap hF

end QG.Geometry
