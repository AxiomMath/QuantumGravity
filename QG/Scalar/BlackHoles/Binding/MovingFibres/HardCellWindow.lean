import QG.Canonical.BlackHoles.Capture
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardWindow

/-! The common released bump and its normalized physical windows. -/

noncomputable section

open Function MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH hiding window
open scoped ContDiff SchwartzMap

namespace QG.Scalar.Binding.BareAddedTail

open PressureHardWindow (transform window)

private theorem tsupport_const_mul_comp (a : ℝ) (f s : ℝ → ℝ) (hs : Continuous s) :
    tsupport (fun x => a * f (s x)) ⊆ s ⁻¹' tsupport f := by
  apply closure_minimal _ (isClosed_closure.preimage hs)
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  change a * f (s x) = 0
  rw [hz, mul_zero]

private theorem window_square (g : ℝ → ℝ) {W : ℝ} (hW : 0 < W) :
    (∫ v, window g W v ^ 2) = ∫ v, g v ^ 2 := by
  let F (v : ℝ) := g v ^ 2
  have he (v : ℝ) : window g W v ^ 2 = W⁻¹ * F (W⁻¹ * v) := by
    rw [window, mul_pow, inv_pow, Real.sq_sqrt hW.le, div_eq_inv_mul]
  calc
    _ = W⁻¹ * ∫ v, F (W⁻¹ * v) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ he)
    _ = _ := by
      rw [Measure.integral_comp_inv_mul_left F, abs_of_pos hW, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hW.ne', one_mul]

/-- The normalized dilation of a unit seed has the required smoothness, open
support bound and squared Lebesgue integral at every dyad. -/
theorem window_packetWidth (g : 𝓢(ℝ, ℝ)) (hs : tsupport g ⊆ Metric.ball 0 1)
    (hn : (∫ v, g v ^ 2) = 1) (j : ℕ) :
    packetWidth (window g (Real.sqrt (r j))) j := by
  let W := Real.sqrt (r j)
  have hW : 0 < W := by dsimp [W, r]; positivity
  change (∀ n : ℕ, ContDiff ℝ n (window g W)) ∧
    tsupport (window g W) ⊆ Metric.ball 0 W ∧ (∫ v, window g W v ^ 2) = 1
  refine ⟨fun n => ?_, ?_, (window_square g hW).trans hn⟩
  · exact contDiff_const.mul ((g.smooth n).comp (contDiff_id.div_const W))
  · intro v hv
    have hpre := tsupport_const_mul_comp (Real.sqrt W)⁻¹ g (fun v => v / W)
      (continuous_id.div_const W)
    have hmem : v / W ∈ Metric.ball (0 : ℝ) 1 := hs (hpre hv)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hW,
      div_lt_iff₀ hW, one_mul] at hmem
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hmem

/-- The squared Lebesgue norm of the physical Fourier multiplier of a unit
seed is one at each positive window width. -/
theorem window_transform_square (g : 𝓢(ℝ, ℝ)) (hn : (∫ v, g v ^ 2) = 1)
    {W : ℝ} (hW : 0 < W) :
    (∫ q, ‖transform (window g W) q‖ ^ 2) = 1 := by
  have h := PressureHardWindow.window_tail_eq g (δ := 0) hW
  simp only [mul_zero, abs_nonneg, Set.ofPred_true, Measure.restrict_univ] at h
  exact h.trans ((PressureHardWindow.transform_square g).trans hn)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- A canonical input supplies one normalized Schwartz seed for all dyads.
The recoil row at the schedule floor, mass equal to the dyad scale, and zero
readout gives the smoothness, support and normalization of the common bump. -/
theorem exists_released_window (I : QG.Canonical.BH.Inputs B) :
    ∃ g : 𝓢(ℝ, ℝ), ⇑g = I.released.bump ∧ tsupport g ⊆ Metric.ball 0 1 ∧
      (∫ v, g v ^ 2) = 1 ∧
      (∀ j, packetWidth (window g (Real.sqrt (r j))) j) ∧
      ∀ j, (∫ q, ‖transform (window g (Real.sqrt (r j))) q‖ ^ 2) = 1 := by
  let j := B.clock.s.floor
  have hr : 0 < r j := by unfold r; positivity
  let l : Tag := (j, r j, 0, 0, 0, false, false)
  have hl : QG.Canonical.BH.valid B.clock.s l := by
    refine ⟨le_rfl, ⟨?_, ?_⟩, ?_⟩
    · change 0.45 * r j ≤ r j
      linarith
    · change r j ≤ 2.1 * r j
      linarith
    · change (0 : ℝ) ∈ Set.Icc 0 (1 / 8)
      norm_num
  let W := Real.sqrt (r j)
  have hW : 0 < W := Real.sqrt_pos.mpr hr
  let row := I.rows 1 one_pos l hl (0 : Front.Readout)
  have hrow : row.g = window I.released.bump W := by
    funext v
    exact I.released.commonWindow 1 one_pos l hl (0 : Front.Readout) v
  have hbump : I.released.bump = fun v => Real.sqrt W * row.g (W * v) := by
    funext v
    rw [hrow, window, mul_div_cancel_left₀ _ hW.ne', ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hW).ne', one_mul]
  rcases row.width with ⟨hSmooth, hSupport, hNorm⟩
  have hs : tsupport I.released.bump ⊆ Metric.ball 0 1 := by
    have hpre : tsupport I.released.bump ⊆ (fun v : ℝ => W * v) ⁻¹' tsupport row.g := by
      rw [hbump]
      exact tsupport_const_mul_comp _ _ _ (continuous_const.mul continuous_id)
    intro v hv
    have hmem : W * v ∈ Metric.ball (0 : ℝ) W := hSupport (hpre hv)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hW] at hmem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (mul_lt_mul_iff_right₀ hW).mp (by simpa only [mul_one] using hmem)
  have hc : HasCompactSupport I.released.bump :=
    (isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset isClosed_closure
      (hs.trans Metric.ball_subset_closedBall)
  have hdiff : ContDiff ℝ ∞ I.released.bump := by
    rw [contDiff_infty, hbump]
    intro n
    exact contDiff_const.mul ((hSmooth n).comp (contDiff_const.mul contDiff_id))
  have hNormBump : (∫ v, I.released.bump v ^ 2) = 1 := by
    rw [← window_square I.released.bump hW, ← hrow]
    exact hNorm
  let g := hc.toSchwartzMap hdiff
  exact ⟨g, rfl, hs, hNormBump, window_packetWidth g hs hNormBump,
    fun k => window_transform_square g hNormBump (by unfold r; positivity)⟩

end QG.Scalar.Binding.BareAddedTail
