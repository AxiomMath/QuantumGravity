import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Set.LinearOrder

/-! Bounds for the polynomial scale and the two log-resolvent endpoints. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Measurements.Area.Resolvent

private theorem logScale_tendsto : Tendsto (fun L : ℝ => 1 + Real.log L) atTop atTop :=
  tendsto_atTop_mono' atTop (Eventually.of_forall fun L => by linarith) Real.tendsto_log_atTop

/-- Every fixed power of the logarithmic weight can be absorbed into a
positive power of the physical scale. -/
theorem power_log_le {a : ℝ} (ha : 0 < a) (m n : ℝ) :
    ∀ᶠ L : ℝ in atTop, L^(-a) * (1+Real.log L)^m ≤ (1+Real.log L)^(-n) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m+n) a ha).const_mul
    (Real.exp a)).comp logScale_tendsto
  have hsmall := (tendsto_order.1 ht).2 1 (by simp)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with L h hL
  let w := 1+Real.log L
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hw : 0 < w := by dsimp [w]; linarith [Real.log_nonneg hL]
  change Real.exp a * (w^(m+n) * Real.exp (-a*w)) < 1 at h
  have hf : Real.exp a * Real.exp (-a*w) = L^(-a) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos hLp]
    congr 1
    dsimp [w]
    ring
  have hbound : L^(-a) * w^(m+n) ≤ 1 := by
    calc
      _ = Real.exp a * (w^(m+n) * Real.exp (-a*w)) := by rw [← hf]; ring
      _ ≤ _ := h.le
  change L^(-a) * w^m ≤ w^(-n)
  calc
    _ = (L^(-a) * w^(m+n)) * w^(-n) := by
      rw [mul_assoc, ← Real.rpow_add hw]
      ring_nf
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hbound (by positivity)

/-- The two log endpoints enclose positive parameters with a uniform
bound on the logarithm and square root throughout the window. -/
theorem logWindow_points {L a s : ℝ} (hL : 1 ≤ L) (ha : 0 < a)
    (hs : s ∈ Ioc (L^(-a)) (L^a)) :
    0 < s ∧ |Real.log s| ≤ a*Real.log L ∧ 1+s ≤ 2*L^a ∧ Real.sqrt s ≤ L^a := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hb : 1 ≤ L^a := Real.one_le_rpow hL ha.le
  have hLow : 0 < L^(-a) := Real.rpow_pos_of_pos hLp _
  have hp : 0 < s := hLow.trans hs.1
  have hls := Real.log_le_log hLow hs.1.le
  have hus := Real.log_le_log hp hs.2
  rw [Real.log_rpow hLp] at hls hus
  refine ⟨hp, abs_le.mpr ⟨by linarith, hus⟩, by linarith [hs.2], ?_⟩
  apply (Real.sqrt_le_left (zero_le_one.trans hb)).2
  exact hs.2.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (zero_le_one.trans hb)])

/-- Replacing `a log L - 1` by a fixed multiple of `1 + log L`
preserves every inverse power. -/
theorem shifted_log_rate {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 2 ≤ a*Real.log L ∧
      (2/(a*Real.log L-1))^n ≤ (8/a)^n * (1+Real.log L)^(-(n:ℤ)) := by
  have hlog : ∀ᶠ L in atTop, max 1 (2/a) ≤ Real.log L :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ)] with L hL h₁
  have hlog₁ : 1 ≤ Real.log L := (le_max_left _ _).trans hL
  have h₂ : 2 ≤ a*Real.log L := by
    have hs := (div_le_iff₀ ha).1 ((le_max_right _ _).trans hL)
    linarith
  have hw : 0 < 1+Real.log L := by linarith
  have hd : 0 < a*Real.log L-1 := by linarith
  have he : 2/(a*Real.log L-1) ≤ (8/a) / (1+Real.log L) := by
    rw [div_div]
    apply (div_le_div_iff₀ hd (mul_pos ha hw)).2
    nlinarith only [h₂, mul_le_mul_of_nonneg_left hlog₁ ha.le]
  refine ⟨h₁, h₂, (pow_le_pow_left₀ (by positivity) he _).trans_eq ?_⟩
  rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]

end QG.Scalar.Measurements.Area.Resolvent
