import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureDates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth radial scale meeting the required thresholds before each
new angular stage opens. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

private theorem aperture_date_scale_ge (n : ℕ) : (n : ℝ) ≤ 4*((n : ℝ)+1)^2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith only [hn, sq_nonneg (n : ℝ)]

private def apertureRadiusTerm (ready : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  (|ready n|+1) * Real.smoothTransition (x-4*((n:ℝ)+1)^2)

/-- The radius has a divergent monotone base and nonnegative stage increments
that finish by the corresponding joins. -/
def apertureRadius (ready : ℕ → ℝ) (c : ℝ) : ℝ :=
  13 + Real.log (1+c^2) + ∑' n, apertureRadiusTerm ready (Real.log c) n

private theorem apertureRadiusTerm_nonneg (ready : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    0 ≤ apertureRadiusTerm ready x n :=
  mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)

private theorem apertureRadiusTerm_finite (ready : ℕ → ℝ) (X : ℝ) :
    ∃ N : ℕ, ∀ x ≤ X, ∀ n ∉ Finset.range N, apertureRadiusTerm ready x n = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge X
  refine ⟨N, fun x hx n hn => ?_⟩
  rw [Finset.mem_range, not_lt] at hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h : x - 4*((n:ℝ)+1)^2 ≤ 0 :=
    sub_nonpos.mpr ((hx.trans hN).trans (hNn.trans (aperture_date_scale_ge n)))
  simp only [apertureRadiusTerm, Real.smoothTransition.zero_of_nonpos h, mul_zero]

private theorem apertureRadiusTerm_summable (ready : ℕ → ℝ) (x : ℝ) :
    Summable (apertureRadiusTerm ready x) := by
  obtain ⟨N, hN⟩ := apertureRadiusTerm_finite ready x
  exact summable_of_ne_finset_zero (s := Finset.range N) (hN x le_rfl)

private theorem apertureRadius_base_nonneg (c : ℝ) : 0 ≤ Real.log (1+c^2) :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg c))

/-- The radial scale exceeds the canonical lower threshold at every mass. -/
theorem apertureRadius_gt (ready : ℕ → ℝ) (c : ℝ) : 12 < apertureRadius ready c := by
  have hs : 0 ≤ ∑' n, apertureRadiusTerm ready (Real.log c) n :=
    tsum_nonneg (apertureRadiusTerm_nonneg ready (Real.log c))
  unfold apertureRadius
  linarith only [hs, apertureRadius_base_nonneg c]

/-- The locally finite stage increments preserve smoothness in log mass. -/
theorem apertureRadius_log_smooth (ready : ℕ → ℝ) :
    ContDiff ℝ ∞ (fun x => apertureRadius ready (Real.exp x)) := by
  have hSum : ContDiff ℝ ∞ (fun x => ∑' n, apertureRadiusTerm ready x n) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨N, hN⟩ := apertureRadiusTerm_finite ready (x+1)
    have hFinite : ContDiff ℝ ∞ (fun y => ∑ n ∈ Finset.range N, apertureRadiusTerm ready y n) := by
      refine ContDiff.sum fun n _ => ?_
      exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_id.sub contDiff_const))
    refine hFinite.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show x < x+1 by linarith)] with y hy
    exact tsum_eq_sum (hN y hy.le)
  have hBase : ContDiff ℝ ∞ (fun x : ℝ => Real.log (1+(Real.exp x)^2)) :=
    (contDiff_const.add ((contDiff_id.exp : ContDiff ℝ ∞ Real.exp).pow 2)).log
      (fun x => by positivity)
  have h := (contDiff_const (c := (13 : ℝ))).add hBase |>.add hSum
  simpa only [apertureRadius, Real.log_exp] using h

/-- The radius is nondecreasing at positive masses. -/
theorem apertureRadius_mono (ready : ℕ → ℝ) : MonotoneOn (apertureRadius ready) (Ioi 0) := by
  intro c hc d hd hcd
  have hcp : 0 < c := hc
  have hdp : 0 < d := hd
  have hlog : Real.log c ≤ Real.log d := Real.log_le_log hcp hcd
  have hSum := (apertureRadiusTerm_summable ready (Real.log c)).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (sub_le_sub_right hlog _))
      (by positivity : 0 ≤ |ready n|+1)) (apertureRadiusTerm_summable ready (Real.log d))
  have hBase : Real.log (1+c^2) ≤ Real.log (1+d^2) :=
    Real.log_le_log (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ hcp.le hcd _))
  exact add_le_add (add_le_add le_rfl hBase) hSum

/-- The radius recedes to infinity with the physical mass. -/
theorem apertureRadius_tendsto (ready : ℕ → ℝ) : Tendsto (apertureRadius ready) atTop atTop := by
  have hBase : Tendsto (fun c : ℝ => Real.log (1+c^2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)))
  refine tendsto_atTop_mono (fun c => ?_) hBase
  have hs : 0 ≤ ∑' n, apertureRadiusTerm ready (Real.log c) n :=
    tsum_nonneg (apertureRadiusTerm_nonneg ready (Real.log c))
  unfold apertureRadius
  linarith only [hs]

/-- The radius reaches the requested threshold by each stage join. -/
theorem apertureRadius_ready (ready : ℕ → ℝ) (n : ℕ) :
    ready n ≤ apertureRadius ready (apertureJoin n) := by
  have hStep : apertureRadiusTerm ready (Real.log (apertureJoin n)) n = |ready n|+1 := by
    unfold apertureJoin apertureRadiusTerm
    rw [Real.log_exp]
    have he : 4*((n:ℝ)+1)^2+1 - 4*((n:ℝ)+1)^2 = 1 := by ring
    rw [he, Real.smoothTransition.one, mul_one]
  have hSum := (apertureRadiusTerm_summable ready (Real.log (apertureJoin n))).le_tsum n
    (fun j _ => apertureRadiusTerm_nonneg ready (Real.log (apertureJoin n)) j)
  rw [hStep] at hSum
  unfold apertureRadius
  linarith only [hSum, le_abs_self (ready n), apertureRadius_base_nonneg (apertureJoin n)]

private theorem apertureStart_tendsto_aux : Tendsto apertureStart atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (tendsto_atTop_mono aperture_date_scale_ge tendsto_natCast_atTop_atTop)

/-- The successive half-open stage intervals cover every mass from the
initial stage onward. -/
theorem aperture_cover : ∀ c ≥ apertureStart 0,
    ∃ n, c ∈ Ico (apertureStart n) (apertureStart (n+1)) := by
  intro c hc
  have hex : ∃ m, c < apertureStart m := (apertureStart_tendsto_aux.eventually_gt_atTop c).exists
  let m := Nat.find hex
  have hUpper : c < apertureStart m := Nat.find_spec hex
  have hm : m ≠ 0 := fun hz => (not_lt_of_ge hc) (hz ▸ hUpper)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine ⟨n, le_of_not_gt (Nat.find_min hex ?_), ?_⟩
  · change n < m
    rw [hn]
    exact Nat.lt_succ_self n
  · rwa [hn] at hUpper

end QG.Scalar.Barriers
