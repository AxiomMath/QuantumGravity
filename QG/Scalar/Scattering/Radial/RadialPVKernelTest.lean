import QG.Scalar.Scattering.Delay.StarStripCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Real test bumps and kernel estimates for the scalar principal value. -/

noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped Topology ContDiff SchwartzMap
namespace QG.Scalar.Scattering
open QG.Canonical.LogMass

private theorem compactC1_bounds {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : tsupport f ⊆ Icc (-1 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C ∧ |deriv f x| ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuous_deriv_one.continuousOn
  let C := max A (max B 0)
  have hC : 0 ≤ C := (le_max_right B 0).trans (le_max_right A _)
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · exact ⟨(hA x hx).trans (le_max_left _ _),
      (hB x hx).trans ((le_max_left B 0).trans (le_max_right A _))⟩
  · have h₁ : f x = 0 := by
      by_contra hn
      exact hx (hs (subset_closure hn))
    have h₂ : deriv f x = 0 := by
      by_contra hn
      exact hx (hs (tsupport_deriv_subset (subset_closure hn)))
    simp only [h₁, h₂, abs_zero, hC, and_self]

private def pvBumpBase : ContDiffBump (0 : ℝ) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

/-- A real even test bump of radius `ε / 4` centred at `x`. -/
def pvBump (ε x y : ℝ) : ℝ :=
  pvBumpBase.normed volume ((y - x) / ε) / ε

theorem pvBump_nonneg {ε : ℝ} (hε : 0 < ε) (x y : ℝ) : 0 ≤ pvBump ε x y :=
  div_nonneg (pvBumpBase.nonneg_normed _) hε.le

theorem pvBump_symm (ε x r : ℝ) : pvBump ε x (x - r) = pvBump ε x (x + r) := by
  unfold pvBump
  rw [show x - r - x = -r by ring, show x + r - x = r by ring,
    neg_div, pvBumpBase.normed_neg]

theorem pvBump_reflect (ε x y : ℝ) : pvBump ε x (2*x - y) = pvBump ε x y := by
  rw [show 2*x-y = x-(y-x) by ring, pvBump_symm, show x+(y-x)=y by ring]

theorem pvBump_zero {ε : ℝ} (hε : 0 < ε) {x y : ℝ} (hy : ε/4 ≤ |y-x|) :
    pvBump ε x y = 0 := by
  unfold pvBump
  have hz : pvBumpBase.normed volume ((y - x) / ε) = 0 := by
    by_contra hn
    have hmem : ((y - x) / ε) ∈ support (pvBumpBase.normed volume) := hn
    rw [pvBumpBase.support_normed_eq, mem_ball, Real.dist_eq, sub_zero,
      abs_div, abs_of_pos hε] at hmem
    change |y - x| / ε < 1/4 at hmem
    exact hy.not_gt (by linarith [(div_lt_iff₀ hε).mp hmem])
  rw [hz, zero_div]

theorem pvBump_smooth (ε x : ℝ) : ContDiff ℝ ∞ (pvBump ε x) := by
  unfold pvBump
  exact (pvBumpBase.contDiff_normed.comp
    (show ContDiff ℝ ∞ (fun y : ℝ => (y - x) / ε) by fun_prop)).div_const _

theorem pvBump_integral {ε : ℝ} (hε : 0 < ε) (x : ℝ) : (∫ y, pvBump ε x y) = 1 := by
  unfold pvBump
  rw [integral_div,
    show (∫ y, pvBumpBase.normed volume ((y - x) / ε)) =
      ∫ y, pvBumpBase.normed volume (y / ε) from integral_sub_right_eq_self (fun y =>
        pvBumpBase.normed volume (y / ε)) x,
    Measure.integral_comp_div, pvBumpBase.integral_normed, abs_of_pos hε, smul_eq_mul, mul_one,
    div_self hε.ne']

theorem pvBump_weights :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ ε > (0 : ℝ), ∀ x y,
      |pvBump ε x y| ≤ P / ε ∧ |deriv (pvBump ε x) y| ≤ P / ε^2 := by
  have hs : tsupport (pvBumpBase.normed volume) ⊆ Icc (-1 : ℝ) 1 := by
    rw [pvBumpBase.tsupport_normed_eq]
    intro y hy
    have h : |y| ≤ 1/4 := by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero, pvBumpBase] using hy
    exact abs_le.mp (h.trans (by norm_num))
  obtain ⟨P, hP, h⟩ := compactC1_bounds pvBumpBase.contDiff_normed hs
  refine ⟨P, hP, fun ε hε x y => ⟨?_, ?_⟩⟩
  · unfold pvBump
    rw [abs_div, abs_of_pos hε]
    exact div_le_div_of_nonneg_right (h _).1 hε.le
  · let b := pvBumpBase.normed (volume : Measure ℝ)
    have hD : DifferentiableAt ℝ b ((y-x)/ε) :=
      (pvBumpBase.contDiff_normed (n := 1)).differentiable (by norm_num) _
    have hh := (hD.hasDerivAt.comp y (((hasDerivAt_id y).sub_const x).div_const ε)).div_const ε
    have he : deriv (pvBump ε x) y = deriv b ((y-x)/ε) / ε^2 := by
      change HasDerivAt (pvBump ε x) (deriv b ((y-x)/ε) * (1/ε) / ε) y at hh
      rw [hh.deriv]
      ring
    rw [he, abs_div, abs_of_nonneg (sq_nonneg ε)]
    exact div_le_div_of_nonneg_right (h _).2 (sq_nonneg _)

theorem pvBump_lipschitz {P : ℝ} (hP : ∀ y, |deriv (pvBump ε x) y| ≤ P / ε^2)
    (y z : ℝ) : |pvBump ε x y - pvBump ε x z| ≤ (P / ε^2) * |y-z| := by
  simp_rw [← Real.norm_eq_abs] at hP ⊢
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun r _ => ?_)
    (fun r _ => hP r) convex_univ (mem_univ z) (mem_univ y)
  exact (pvBump_smooth ε x).differentiable (by simp) r

theorem pvBumpSchwartzSupport (ε x : ℝ) (hε : 0 < ε) :
    HasCompactSupport (fun y => (pvBump ε x y : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := closedBall x (ε/4)) (isCompact_closedBall _ _)
  intro y hy
  by_contra hn
  apply hy
  change (pvBump ε x y : ℂ) = 0
  rw [pvBump_zero hε (show ε/4 ≤ |y-x| from (lt_of_not_ge
    (show ¬ |y-x| ≤ ε/4 from by simpa [mem_closedBall, Real.dist_eq] using hn)).le),
    Complex.ofReal_zero]

def pvBumpSchwartz (ε x : ℝ) (hε : 0 < ε) : 𝓢(ℝ, ℂ) :=
  (pvBumpSchwartzSupport ε x hε).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (pvBump_smooth ε x))

theorem pvBumpSchwartz_apply (ε x y : ℝ) (hε : 0 < ε) :
    pvBumpSchwartz ε x hε y = (pvBump ε x y : ℂ) := rfl

/-- The fixed-width translation kernel in the displacement variable. -/
def radialKernelProfile (ϑ : Cutoff) (w r : ℝ) : ℝ :=
  ϑ.value (r / w) / (Real.pi * r)

theorem radialKernelProfile_eq (ϑ : Cutoff) (w x y : ℝ) :
    kernel ϑ (some w) x y = radialKernelProfile ϑ w (x - y) := rfl

theorem radialKernelProfile_odd (ϑ : Cutoff) (w r : ℝ) :
    radialKernelProfile ϑ w (-r) = -radialKernelProfile ϑ w r := by
  unfold radialKernelProfile
  rw [neg_div, ϑ.even, mul_neg, div_neg]

theorem radialKernelProfile_zero (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) {r : ℝ}
    (hr : w ≤ |r|) : radialKernelProfile ϑ w r = 0 := by
  have hz : 1 ≤ |r / w| := by rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]; exact hr
  have he : ϑ.value (r / w) = 0 := by
    by_contra hn
    exact hz.not_gt (abs_lt.mpr (ϑ.support (subset_closure hn)))
  rw [radialKernelProfile, he, zero_div]

private theorem radialKernelProfile_hasDerivAt (ϑ : Cutoff) {w r : ℝ}
    (hw : 0 < w) (hr : r ≠ 0) :
    HasDerivAt (radialKernelProfile ϑ w)
      ((deriv ϑ.value (r/w) * (r/w) - ϑ.value (r/w)) / (Real.pi * r^2)) r := by
  have hD : DifferentiableAt ℝ ϑ.value (r/w) :=
    (ϑ.smooth 1).differentiable (by norm_num) _
  have hh := (hD.hasDerivAt.comp r ((hasDerivAt_id r).div_const w)).div
    ((hasDerivAt_id r).const_mul Real.pi) (mul_ne_zero Real.pi_ne_zero hr)
  change HasDerivAt (radialKernelProfile ϑ w)
    ((deriv ϑ.value (r/w) * (1/w) * (Real.pi*r) - ϑ.value (r/w) * (Real.pi*1)) /
      (Real.pi*r)^2) r at hh
  convert hh using 1
  field_simp [hw.ne', hr, Real.pi_ne_zero]

theorem radialKernelProfile_bounds (ϑ : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w > (0 : ℝ), ∀ r ≠ 0,
      |radialKernelProfile ϑ w r| ≤ C / |r| ∧
        |deriv (radialKernelProfile ϑ w) r| ≤ C / r^2 := by
  obtain ⟨M, hM, hcap⟩ := compactC1_bounds (ϑ.smooth 1)
    (ϑ.support.trans Ioo_subset_Icc_self)
  let C := 2*M/Real.pi
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun w hw r hr => ⟨?_, ?_⟩⟩
  · rw [radialKernelProfile, abs_div, abs_mul, abs_of_pos Real.pi_pos, div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (hcap _).1.trans (by linarith)
  · rw [(radialKernelProfile_hasDerivAt ϑ hw hr).deriv, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ Real.pi * r^2), div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases h : |r/w| < 1
    · calc
        _ ≤ |deriv ϑ.value (r/w) * (r/w)| + |ϑ.value (r/w)| := abs_sub _ _
        _ ≤ 2*M := by
          rw [abs_mul]
          linarith [((mul_le_of_le_one_right (abs_nonneg (deriv ϑ.value (r/w))) h.le).trans
            (hcap _).2), (hcap (r/w)).1]
    · have h₁ : ϑ.value (r/w) = 0 := by
        by_contra hn
        exact h (abs_lt.mpr (ϑ.support (subset_closure hn)))
      have h₂ : deriv ϑ.value (r/w) = 0 := by
        by_contra hn
        exact h (abs_lt.mpr (ϑ.support (tsupport_deriv_subset (subset_closure hn))))
      simp [h₁, h₂, hM]

theorem radialKernelProfile_difference (ϑ : Cutoff) {C w r s : ℝ} (hC : 0 ≤ C)
    (hw : 0 < w) (hr : r ≠ 0) (hs : |s| ≤ |r| / 2)
    (hb : ∀ y ≠ 0, |deriv (radialKernelProfile ϑ w) y| ≤ C / y^2) :
    |radialKernelProfile ϑ w (r-s) - radialKernelProfile ϑ w r| ≤
      (4 * C / r^2) * |s| := by
  let B := closedBall r (|r|/2)
  have hmin (y : ℝ) (hy : y ∈ B) : |r|/2 ≤ |y| := by
    have hy' : |y-r| ≤ |r|/2 := by simpa only [B, mem_closedBall, Real.dist_eq] using hy
    have he : |r| ≤ |y-r| + |y| := by
      rw [abs_sub_comm y r]
      exact (show |r| = |(r-y)+y| by rw [sub_add_cancel]).trans_le (abs_add_le _ _)
    linarith
  have hR : 0 < |r|/2 := half_pos (abs_pos.mpr hr)
  have hn (y : ℝ) (hy : y ∈ B) : y ≠ 0 := by
    exact abs_pos.mp (lt_of_lt_of_le hR (hmin y hy))
  have he (y : ℝ) (hy : y ∈ B) : ‖deriv (radialKernelProfile ϑ w) y‖ ≤ 4*C/r^2 := by
    rw [Real.norm_eq_abs]
    refine (hb y (hn y hy)).trans ?_
    rw [show 4*C/r^2 = C / ((|r|/2)^2) by
      rw [div_pow, sq_abs]; field_simp; ring]
    exact div_le_div_of_nonneg_left hC (sq_pos_of_pos hR)
      (by rw [← sq_abs y]; exact pow_le_pow_left₀ hR.le (hmin y hy) 2)
  have hy : r-s ∈ B := by
    simpa only [B, mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg] using hs
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (s := B)
    (fun y h => (radialKernelProfile_hasDerivAt ϑ hw (hn y h)).differentiableAt)
    he (convex_closedBall _ _) (mem_closedBall_self hR.le) hy
  simpa only [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg] using hh

end QG.Scalar.Scattering
