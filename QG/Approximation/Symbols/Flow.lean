import QG.Approximation.Symbols.Coordinate

/-! Translation in the radial coordinate, including the flat junction
and both signs of time. -/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace QG.Approximation.Radial

def cutoff (r : ℝ) : ℝ := if 1 < r then (deriv coordinate r)⁻¹ / r else 0

theorem cutoff_zero (r : ℝ) (h : r ≤ 1) : cutoff r = 0 := ite_eq_right h.not_gt

theorem cutoff_one (r : ℝ) (h : 2 ≤ r) : cutoff r = 1 := by
  have hm : IsLocalMax mix r :=
    .of_forall fun t => (mix_far h).symm ▸ smoothTransition.le_one (2*t-3)
  have hr : 1 < r := by linarith
  rw [cutoff, ite_eq_left hr, derivative hr, mix_far h, hm.deriv_eq_zero]
  simp [show r ≠ 0 by linarith]

theorem cutoff_inner {r : ℝ} (h : r < 3/2) :
    cutoff r = (r-1)^2 * expNegInvGlue (r-1) / r := by
  by_cases hr : 1 < r
  · have he : mix =ᶠ[𝓝 r] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun _ ht => mix_near ht.le
    rw [cutoff, ite_eq_left hr, derivative hr, mix_near h.le, he.deriv_eq, deriv_const']
    simp [expNegInvGlue, not_le.mpr (sub_pos.mpr hr), exp_neg, div_eq_mul_inv]
  · rw [cutoff_zero _ (le_of_not_gt hr),
      expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hr))]
    ring

theorem smooth_cutoff : ContDiff ℝ ∞ cutoff := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_trichotomy r 1 with h|h|h
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun t ht => cutoff_zero _ ht.le)
  · subst r
    have hs : ContDiff ℝ ∞ fun r : ℝ => (r-1)^2 * expNegInvGlue (r-1) :=
      ((contDiff_id.sub contDiff_const).pow _).mul
        (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
    refine (hs.contDiffAt.div contDiffAt_id (by simp)).congr_of_eventuallyEq ?_
    exact (eventually_lt_nhds (show (1:ℝ) < 3/2 by norm_num)).mono fun _ => cutoff_inner
  · have hd : ContDiffAt ℝ ∞ (deriv coordinate) r :=
      (smoothAt h).derivWithin (by simp)
    refine ((hd.inv (pos h).ne').div contDiffAt_id (show r ≠ 0 by linarith)).congr_of_eventuallyEq ?_
    exact (eventually_gt_nhds h).mono fun _ ht => ite_eq_left ht

def move (r t : ℝ) := if 1 < r then radius (coordinate r + t) else r

theorem move_inner {r : ℝ} (hr : r ≤ 1) (t : ℝ) : move r t = r := ite_eq_right hr.not_gt

theorem move_gt {r : ℝ} (hr : 1 < r) (t : ℝ) : 1 < move r t := by
  rw [move, ite_eq_left hr]
  exact radius_gt _

@[simp] theorem move_zero (r : ℝ) : move r 0 = r := by
  unfold move
  split
  · rename_i h
    rw [add_zero, radius_coordinate h]
  · rfl

theorem move_add (r t u : ℝ) : move (move r t) u = move r (t+u) := by
  rcases le_or_gt r 1 with h|h
  · simp [move_inner h]
  rw [move, ite_eq_left (move_gt h t), move, ite_eq_left h, coordinate_radius, add_assoc, move, ite_eq_left h]

theorem move_far {r t : ℝ} (hr : 2 ≤ r) (ht : 2 ≤ r * exp t) :
    move r t = r * exp t := by
  have hr' : 0 < r := by linarith
  rw [move, ite_eq_left (by linarith : 1 < r), far hr, ← log_exp t, ← log_mul hr'.ne' (exp_pos _).ne',
    ← far ht, radius_coordinate (by linarith), log_exp]

theorem move_deriv (r b t : ℝ) :
    HasDerivAt (fun x => move r (b*x)) (move r (b*t) * cutoff (move r (b*t)) * b) t := by
  rcases le_or_gt r 1 with h|h
  · simpa [move_inner h, cutoff_zero _ h] using hasDerivAt_const t r
  have hg := move_gt h (b*t)
  rw [cutoff, ite_eq_left hg, mul_div_cancel₀ _ (by linarith : move r (b*t) ≠ 0)]
  simp only [move, ite_eq_left h]
  have hd : HasDerivAt (fun x => coordinate r + b*x) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add (coordinate r)
  exact (radius_derivative _).comp t hd

def ratio (r t : ℝ) : ℝ := 1 - t * expNegInvGlue (r-1)

def denominator (r t : ℝ) := 1 + (r-1) * log (ratio r t)

def localMove (r t : ℝ) := 1 + (r-1) / denominator r t

theorem local_eq {r t : ℝ} (hr : r < 3/2) (hq : 0 < ratio r t)
    (hd : 0 < denominator r t) (hu : localMove r t < 3/2) :
    move r t = localMove r t := by
  rcases le_or_gt r 1 with h|h
  · simp [localMove, denominator, ratio, move_inner h,
      expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h)]
  have hp : 0 < r-1 := sub_pos.mpr h
  have hl : 1 < localMove r t := lt_add_of_pos_right _ (div_pos hp hd)
  have he : (localMove r t - 1)⁻¹ = (r-1)⁻¹ + log (ratio r t) := by
    rw [localMove, add_sub_cancel_left, inv_div, denominator]
    field_simp
  have hq' : ratio r t = 1 - t * (exp (r-1)⁻¹)⁻¹ := by
    simp [ratio, expNegInvGlue, hp.not_ge, exp_neg]
  rw [move, ite_eq_left h]
  apply strict.injOn (radius_gt _) hl
  rw [coordinate_radius, near hr.le, near hu.le, he, exp_add, exp_log hq, hq']
  field_simp
  ring

theorem smooth_move : ContDiff ℝ ∞ (fun p : ℝ × ℝ => move p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨r,t⟩
  rcases lt_trichotomy r 1 with h|h|h
  · refine contDiffAt_fst.congr_of_eventuallyEq ?_
    exact (continuousAt_fst.eventually (eventually_lt_nhds h)).mono fun p hp => move_inner hp.le _
  · subst r
    let x := ((1:ℝ),t)
    have hq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ratio p.1 p.2) x :=
      contDiffAt_const.sub (contDiffAt_snd.mul (expNegInvGlue.contDiff.contDiffAt.comp x
        (contDiffAt_fst.sub contDiffAt_const)))
    have hq' : 0 < ratio x.1 x.2 := by simp [x, ratio]
    have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => denominator p.1 p.2) x :=
      contDiffAt_const.add ((contDiffAt_fst.sub contDiffAt_const).mul (hq.log hq'.ne'))
    have hd' : 0 < denominator x.1 x.2 := by simp [x, denominator]
    have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => localMove p.1 p.2) x :=
      contDiffAt_const.add ((contDiffAt_fst.sub contDiffAt_const).div hd hd'.ne')
    have hu' : localMove x.1 x.2 < 3/2 := by norm_num [x, localMove]
    refine hu.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (eventually_lt_nhds (show x.1 < 3/2 by norm_num [x])),
      hq.continuousAt.eventually (eventually_gt_nhds hq'),
      hd.continuousAt.eventually (eventually_gt_nhds hd'),
      hu.continuousAt.eventually (eventually_lt_nhds hu')] with p hr hq hd hu
    exact local_eq hr hq hd hu
  · have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => radius (coordinate p.1 + p.2)) (r,t) :=
      smoothRadius.contDiffAt.comp (r,t) (((smoothAt h).comp (r,t) contDiffAt_fst).add contDiffAt_snd)
    refine hu.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (eventually_gt_nhds h)] with p hp
    exact ite_eq_left hp

end QG.Approximation.Radial
