import QG.Canonical.BlackHoles.Recenter
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform control of the normalized real packet slope. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

/-- A Lipschitz bound from the base derivative gives a quadratic remainder
along the same scalar packet segment. The bound is uniform over the
selected date set whenever the derivative estimate is uniform there. -/
theorem packetSlope_error_le {Y : Type*} {K : Set Y} {f df : Y → ℝ → ℝ}
    {δ L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hrange : R⁻¹ ^ 2 ≤ δ)
    (hDeriv : ∀ b ∈ K, ∀ t ∈ Icc 0 δ, HasDerivAt (f b) (df b t) t)
    (hLipschitz : ∀ b ∈ K, ∀ t ∈ Icc 0 δ, |df b t - df b 0| ≤ L * t) :
    ∀ b ∈ K, |R ^ 2 * (f b (R⁻¹ ^ 2) - f b 0) - df b 0| ≤ L * R⁻¹ ^ 2 := by
  intro b hb
  let u : ℝ := R⁻¹ ^ 2
  have hu : 0 < u := sq_pos_of_ne_zero (inv_ne_zero hR.ne')
  let g (t : ℝ) := f b t - t * df b 0
  have hd (t : ℝ) (ht : t ∈ Icc 0 u) :
      HasDerivWithinAt g (df b t - df b 0) (Icc 0 u) t := by
    exact ((hDeriv b hb t ⟨ht.1, ht.2.trans hrange⟩).sub
      (by simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (df b 0))).hasDerivWithinAt
  have hD (t : ℝ) (ht : t ∈ Icc 0 u) : ‖df b t - df b 0‖ ≤ L * u := by
    rw [Real.norm_eq_abs]
    exact (hLipschitz b hb t ⟨ht.1, ht.2.trans hrange⟩).trans
      (mul_le_mul_of_nonneg_left ht.2 hL)
  have h := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le hd hD
    (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.le] at h
  have hru : R ^ 2 * u = 1 := by
    dsimp [u]
    rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
  have he : R ^ 2 * (g u - g 0) = R ^ 2 * (f b u - f b 0) - df b 0 := by
    simp only [g, zero_mul, sub_zero, mul_sub, ← mul_assoc, hru, one_mul]
    ring
  change |R ^ 2 * (f b u - f b 0) - df b 0| ≤ L * u
  rw [← he, abs_mul, abs_of_nonneg (sq_nonneg R)]
  calc
    _ ≤ R ^ 2 * (L * u * u) := mul_le_mul_of_nonneg_left h (sq_nonneg R)
    _ = L * (R ^ 2 * u) * u := by ring
    _ = L * u := by rw [hru, mul_one]

/-- One radius floor works for the entire date set. -/
theorem packetSlope_eventually {Y : Type*} {K : Set Y} {f df : Y → ℝ → ℝ}
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hDeriv : ∀ b ∈ K, ∀ t ∈ Icc 0 δ, HasDerivAt (f b) (df b t) t)
    (hLipschitz : ∀ b ∈ K, ∀ t ∈ Icc 0 δ, |df b t - df b 0| ≤ L * t) :
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ b ∈ K,
      |R ^ 2 * (f b (R⁻¹ ^ 2) - f b 0) - df b 0| ≤ ε := by
  intro ε hε
  have ht : Tendsto (fun R : ℝ => R⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have htL : Tendsto (fun R : ℝ => L * R⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul L
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (eventually_le_nhds hδ),
    htL.eventually (eventually_le_nhds hε)] with R hR hRange hTolerance
  intro b hb
  exact (packetSlope_error_le hL hR hRange hDeriv hLipschitz b hb).trans hTolerance

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Canonical.BH.Calibration

/-- The classical subtraction on the selected ADM packet has the
calibration coefficient uniformly over the supplied date set. The
small load uses the original multiplier, mass branch and velocity. -/
theorem calibrationPacketSlope_eventually {c : Constants} {x : Realized c} {w : Field x}
    {J : ℝ} {prior : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry S δ}
    {A : Canonical.BH.Continuation g J} {n : ℕ} {K : Set ℝ}
    (T : ∀ a, Control prior w A a n)
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) (slope : ℝ → ℝ → ℝ)
    (hDeriv : ∀ a ∈ K, ∀ t ∈ Icc 0 ρ, HasDerivAt
      ((T a).mass.energy ∘ packet (A.y a) (multiplier (T a).diff (T a).mass • (T a).velocity))
      (slope a t) t)
    (hBase : ∀ a ∈ K, slope a 0 = multiplier (T a).diff (T a).mass * (T a).mass.energy (A.y a))
    (hLipschitz : ∀ a ∈ K, ∀ t ∈ Icc 0 ρ, |slope a t - slope a 0| ≤ L * t) :
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ a ∈ K,
      |R ^ 2 * ((T a).mass.energy (packet (A.y a)
          (multiplier (T a).diff (T a).mass • (T a).velocity) (R⁻¹ ^ 2)) -
        (T a).mass.energy (A.y a)) -
        multiplier (T a).diff (T a).mass * (T a).mass.energy (A.y a)| ≤ ε := by
  intro ε hε
  filter_upwards [packetSlope_eventually hρ hL hDeriv hLipschitz ε hε] with R hR
  intro a ha
  simpa only [Function.comp_apply, show ∀ y v, packet y v 0 = y from
    fun y v => by simp [packet], hBase a ha] using hR a ha

end QG.Scalar.Integration
