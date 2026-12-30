import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Centre convergence and the limiting scale on the active mass support. -/

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Boson QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (x_add xNorm_add_le)

set_option autoImplicit false

private theorem centre_bound_le (c : Constants) (a : ℝ) :
    Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)) ≤ Real.sqrt (c.mass * a) / 4 := by
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num)
  nlinarith only [sq_nonneg c.length]

/-- Strong order-two convergence gives free energy convergence and eventual
membership in both centre bounds. -/
theorem newton_centre_limit (c : Constants) {a : ℝ} {y : Amp} (hy : X 2 y)
    (hsmall : xNorm 2 y < Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)))
    (f : ℝ → Amp) (hX : ∀ᶠ L in atTop, X 2 (toEnergy c (f L)))
    (hlim : Tendsto (fun L => xNorm 2 (toEnergy c (f L) - y)) atTop (𝓝 0)) :
    Tendsto (fun L => normAmp (toEnergy c (f L) - y)) atTop (𝓝 0) ∧
    Tendsto (fun L => normAmp (toEnergy c (f L)) ^ 2) atTop (𝓝 (normAmp y ^ 2)) ∧
    ∀ᶠ L in atTop, xNorm 2 (toEnergy c (f L)) ≤ Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)) ∧
      xNorm 2 (toEnergy c (f L)) ≤ Real.sqrt (c.mass * a) / 4 := by
  have hyA := (amplitude_norm_of_X hy).1
  have hdiff : Tendsto (fun L => normAmp (toEnergy c (f L) - y)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hlim
    exact hX.mono fun _ hL => (amplitude_norm_of_X (x_sub hL hy)).2
  have hLp : Tendsto (fun L => ampLp (toEnergy c (f L))) atTop (𝓝 (ampLp y)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine hdiff.congr' ?_
    filter_upwards [hX] with L hL
    rw [dist_eq_norm, ← ampLp_sub (amplitude_norm_of_X hL).1 hyA,
      ampLp_norm (amplitude_norm_of_X (x_sub hL hy)).1]
  have hnorm : Tendsto (fun L => normAmp (toEnergy c (f L))) atTop (𝓝 (normAmp y)) := by
    rw [← ampLp_norm hyA]
    exact hLp.norm.congr' (hX.mono fun _ hL => ampLp_norm (amplitude_norm_of_X hL).1)
  refine ⟨hdiff, hnorm.pow 2, ?_⟩
  filter_upwards [hX, hlim.eventually (gt_mem_nhds (sub_pos.mpr hsmall))] with L hL hnear
  have hsum : xNorm 2 (toEnergy c (f L)) ≤ xNorm 2 (toEnergy c (f L) - y) + xNorm 2 y := by
    calc
      _ = xNorm 2 (toEnergy c (f L) - y + y) := by rw [sub_add_cancel]
      _ ≤ _ := xNorm_add_le (x_sub hL hy) hy
  have hbound : xNorm 2 (toEnergy c (f L)) ≤ Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)) := by
    linarith only [hsum, hnear]
  exact ⟨hbound, hbound.trans (centre_bound_le c a)⟩

/-- The support of the nonzero mass profile bounds the limiting free energy
after dilation and forces the limiting scale to be at least one. -/
theorem newton_active_scale (c : Constants) {a : ℝ} (ha : 0 < a)
    {y : Amp} (hy : X 2 y)
    (hsmall : xNorm 2 y < Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)))
    {e r : ℕ → ℝ} {s : ℝ} (he : Tendsto e atTop (𝓝 (normAmp y ^ 2)))
    (hr : Tendsto r atTop (𝓝 s))
    (hactive : ∀ n, movingOrderedWaitTaylorMassProfile c a (r n * e n) ≠ 0) :
    1 ≤ s ∧ s * normAmp y ^ 2 ≤ 2 * (c.mass * a) := by
  have hma : 0 < c.mass * a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  have hcap : normAmp y ^ 2 ≤ (c.mass * a) / 16 := by
    have h := pow_le_pow_left₀ (show 0 ≤ normAmp y from Real.sqrt_nonneg _)
      ((amplitude_norm_of_X hy).2.trans (hsmall.le.trans (centre_bound_le c a))) 2
    rwa [div_pow, Real.sq_sqrt hma.le, show (4 : ℝ) ^ 2 = 16 by norm_num] at h
  have hlim := hr.mul he
  have hlo : 5 / 8 * (c.mass * a) ≤ s * normAmp y ^ 2 :=
    ge_of_tendsto hlim (Eventually.of_forall fun n =>
      (movingOrderedWaitTaylorMassProfile_support c ha (hactive n)).1.le)
  have hhi : s * normAmp y ^ 2 ≤ 7 / 4 * (c.mass * a) :=
    le_of_tendsto hlim (Eventually.of_forall fun n =>
      (movingOrderedWaitTaylorMassProfile_support c ha (hactive n)).2.le)
  refine ⟨?_, hhi.trans (by linarith only [hma])⟩
  by_contra! hs
  have hdom := mul_le_of_le_one_left (sq_nonneg (normAmp y)) hs.le
  linarith only [hdom, hcap, hlo, hma]

end QG.Scalar.Fields
