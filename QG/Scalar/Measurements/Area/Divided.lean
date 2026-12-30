import QG.Scalar.Measurements.Area.Letter

/-! Division by the area in the original order of the two limits. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Area

/-- At each scale the prior can be arbitrarily close to zero. -/
def DividedBounds (s : ℝ → ℝ → ℝ) (m : ℝ) :=
  ∀ a₀ > (0 : ℝ), ∀ j : ℕ, ∃ D > (0 : ℝ), ∀ᶠ L in atTop, ∀ p ∈ Ioc 0 (L^(-a₀)),
    |s L p / p - m| ≤ D * (1+Real.log L)^(-(j:ℤ))

private theorem first_order {s : ℝ → ℝ → ℝ} {m a₀ : ℝ}
    (h : DividedBounds s m) (ha₀ : 0 < a₀) :
    ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, ∀ p ∈ Ioc 0 (L^(-a₀)), |s L p / p - m| ≤ b L := by
  obtain ⟨D, _, hD⟩ := h a₀ ha₀ 1
  refine ⟨fun L => D * (1+Real.log L)⁻¹, ?_, ?_⟩
  · have ht : Tendsto (fun L : ℝ => 1+Real.log L) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 Real.tendsto_log_atTop
    simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp ht).const_mul D
  · simpa only [Int.natCast_one, zpow_neg_one] using hD

theorem price_tendsto_of_divided {s : ℝ → ℝ → ℝ} {d : ℝ → ℝ} {m : ℝ}
    (h : DividedBounds s m)
    (hs : ∀ L > (0 : ℝ), s L 0 = 0 ∧ HasDerivWithinAt (s L) (d L) (Ici 0) 0) :
    Tendsto d atTop (𝓝 m) := by
  obtain ⟨b, hb, hD⟩ := first_order h zero_lt_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hD, hb.eventually_lt_const hε] with L hL hd he
  obtain ⟨h0, h'⟩ := hs L hL
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h'
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto (h'.sub_const m).abs ?_) he
  filter_upwards [Ioc_mem_nhdsGT (Real.rpow_pos_of_pos hL (-1))] with p hp
  simpa only [slope_def_field, h0, sub_zero] using hd p hp

/-- Both ratios use the very same loss and the same inverse. -/
theorem uniform_quotient {s : ℝ → ℝ → ℝ} {A : ℝ → ℝ} {m a : ℝ}
    (h : DividedBounds s m) (ha : 0 < a) (hA : Tendsto A atTop (𝓝 a))
    {a₀ ε : ℝ} (ha₀ : 0 < a₀) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ p ∈ Ioc 0 (L^(-a₀)), |s L p / (p * A L) - m / a| < ε := by
  obtain ⟨b, hb, hD⟩ := first_order h ha₀
  have hleft : Tendsto (fun L => (m-b L) / A L) atTop (𝓝 (m/a)) := by
    have he := ((tendsto_const_nhds (x := m)).sub hb).div hA ha.ne'
    rw [sub_zero] at he
    exact he
  have hright : Tendsto (fun L => (m+b L) / A L) atTop (𝓝 (m/a)) := by
    have he := ((tendsto_const_nhds (x := m)).add hb).div hA ha.ne'
    rw [add_zero] at he
    exact he
  filter_upwards [hD, hA.eventually_const_lt ha,
    hleft.eventually_const_lt (sub_lt_self (m/a) hε),
    hright.eventually_lt_const (lt_add_of_pos_right (m/a) hε)] with L hd hL hlo hhi
  intro p hp
  have hnum := abs_le.mp (hd p hp)
  have lo := div_le_div_of_nonneg_right (show m - b L ≤ s L p / p by linarith) hL.le
  have hi := div_le_div_of_nonneg_right (show s L p / p ≤ m + b L by linarith) hL.le
  rw [← div_div, abs_lt]
  constructor <;> linarith

end QG.Scalar.Measurements.Area
