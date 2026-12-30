import QG.ScalarModel.BlackHoles.Barriers

/-! The tortoise coordinate is a smooth change of variable on the Schwarzschild exterior. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

theorem hasDerivAt_tortoise {r : ℝ} (hr : 2 < r) :
    HasDerivAt tortoise (r / (r - 2)) r := by
  have harg : 0 < r / 2 - 1 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => x / 2 - 1) (1 / 2) r :=
    ((hasDerivAt_id r).div_const 2).sub_const 1
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x / 2 - 1))
      ((r / 2 - 1)⁻¹ * (1 / 2)) r :=
    by simpa only [Function.comp_def] using (Real.hasDerivAt_log harg.ne').comp r hlin
  have hsum : HasDerivAt tortoise (1 + 2 * ((r / 2 - 1)⁻¹ * (1 / 2))) r :=
    (hasDerivAt_id r).add (hlog.const_mul 2)
  convert hsum using 1
  field_simp [show r - 2 ≠ 0 by linarith, harg.ne']
  ring

theorem continuousOn_tortoise : ContinuousOn tortoise (Ioi 2) :=
  fun _ hr => (hasDerivAt_tortoise hr).continuousAt.continuousWithinAt

theorem strictMonoOn_tortoise : StrictMonoOn tortoise (Ioi 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) continuousOn_tortoise ?_
  intro r hr
  rw [interior_Ioi] at hr
  have hr' : 2 < r := hr
  rw [(hasDerivAt_tortoise hr').deriv]
  positivity

theorem surjOn_tortoise : SurjOn tortoise (Ioi 2) univ := by
  intro u _
  let a : ℝ := min 0 ((u - 4) / 2)
  let p : ℝ := 2 + 2 * Real.exp a
  let q : ℝ := max 4 u
  have hp : p ∈ Ioi (2 : ℝ) := by
    change 2 < 2 + 2 * Real.exp a
    linarith [Real.exp_pos a]
  have hq₄ : 4 ≤ q := le_max_left _ _
  have hq : q ∈ Ioi (2 : ℝ) := by
    change 2 < q
    linarith
  have hpa : p / 2 - 1 = Real.exp a := by dsimp [p]; ring
  have ha₀ : a ≤ 0 := min_le_left _ _
  have ha₁ : a ≤ (u - 4) / 2 := min_le_right _ _
  have hp₄ : p ≤ 4 := by
    have he : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha₀
    dsimp [p]
    linarith
  have hpval : tortoise p ≤ u := by
    rw [tortoise, hpa, Real.log_exp]
    linarith
  have hqval : u ≤ tortoise q := by
    have hlog : 0 ≤ Real.log (q / 2 - 1) := Real.log_nonneg (by linarith)
    have huq : u ≤ q := le_max_right _ _
    unfold tortoise
    linarith
  exact continuousOn_tortoise.surjOn_Icc hp hq ⟨hpval, hqval⟩

private def tortoiseOrderIso : Ioi (2 : ℝ) ≃o ℝ where
  toEquiv := Equiv.ofBijective (fun r : Ioi (2 : ℝ) => tortoise r) ⟨
    fun r s h => Subtype.ext (strictMonoOn_tortoise.injOn r.property s.property h),
    fun u => by
      obtain ⟨r, hr, h⟩ := surjOn_tortoise (mem_univ u)
      exact ⟨⟨r, hr⟩, h⟩⟩
  map_rel_iff' := by
    intro r s
    exact strictMonoOn_tortoise.le_iff_le r.property s.property

/-- The exterior radius corresponding to a tortoise coordinate. -/
def radius (u : ℝ) : ℝ := (tortoiseOrderIso.symm u : Ioi (2 : ℝ))

theorem radius_gt (u : ℝ) : 2 < radius u :=
  (tortoiseOrderIso.symm u).property

@[simp] theorem tortoise_radius (u : ℝ) : tortoise (radius u) = u :=
  tortoiseOrderIso.apply_symm_apply u

@[simp] theorem radius_tortoise {r : ℝ} (hr : 2 < r) : radius (tortoise r) = r :=
  congrArg Subtype.val (tortoiseOrderIso.symm_apply_apply ⟨r, hr⟩)

theorem strictMono_radius : StrictMono radius :=
  fun _ _ h => tortoiseOrderIso.symm.strictMono h

theorem continuous_radius : Continuous radius :=
  continuous_subtype_val.comp tortoiseOrderIso.symm.continuous

theorem hasDerivAt_radius (u : ℝ) : HasDerivAt radius (1 - 2 / radius u) u := by
  have hr := radius_gt u
  have hpos : 0 < radius u / (radius u - 2) := by positivity
  have hi := (hasDerivAt_tortoise hr).of_local_left_inverse
    (continuous_radius.continuousAt) hpos.ne' (Eventually.of_forall tortoise_radius)
  convert hi using 1
  field_simp [show radius u ≠ 0 by linarith, show radius u - 2 ≠ 0 by linarith]


theorem deriv_radius (u : ℝ) : deriv radius u = 1 - 2 / radius u :=
  (hasDerivAt_radius u).deriv

theorem contDiff_radius : ContDiff ℝ ∞ radius := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr continuous_radius
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hasDerivAt_radius u).differentiableAt, by simp, ?_⟩
    rw [show deriv radius = (fun u => 1 - 2 / radius u) from funext deriv_radius]
    exact contDiff_const.sub (contDiff_const.div ih fun u => by linarith [radius_gt u])

theorem tendsto_radius_atBot : Tendsto radius atBot (𝓝 2) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun u => ha.trans (radius_gt u)), ?_⟩
  intro b hb
  have hm : 2 < (2 + b) / 2 := by linarith
  filter_upwards [eventually_le_atBot (tortoise ((2 + b) / 2))] with u hu
  calc
    radius u ≤ radius (tortoise ((2 + b) / 2)) := strictMono_radius.monotone hu
    _ = (2 + b) / 2 := radius_tortoise hm
    _ < b := by linarith

theorem tendsto_radius_atTop : Tendsto radius atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro b
  have h : 2 < max 3 b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (tortoise (max 3 b))] with u hu
  calc
    b ≤ max 3 b := le_max_right _ _
    _ = radius (tortoise (max 3 b)) := (radius_tortoise h).symm
    _ ≤ radius u := strictMono_radius.monotone hu

theorem radius_sub_two_le_exp (u : ℝ) : radius u - 2 ≤ 2 * Real.exp (u / 2 - 1) := by
  have hr := radius_gt u
  have harg : 0 < radius u / 2 - 1 := by linarith
  have hu := tortoise_radius u
  unfold tortoise at hu
  have hlog : Real.log (radius u / 2 - 1) ≤ u / 2 - 1 := by linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log harg] at he
  linarith

theorem le_two_mul_radius (u : ℝ) : u ≤ 2 * radius u := by
  have harg : 0 < radius u / 2 - 1 := by linarith [radius_gt u]
  have hl := Real.log_le_sub_one_of_pos harg
  have hu := tortoise_radius u
  unfold tortoise at hu
  linarith

end QG.Scalar.Barriers
