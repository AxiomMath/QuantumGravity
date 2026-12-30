import QG.Scalar.Measurements.Area.Traces.RadialEnergy
import QG.Scalar.Measurements.Area.Traces.ModeRadial

/-! The adjoint identity on a radial interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open Area.Cone
open private moment terminalMoment scaledMoment RadialEnergyData.momentInt lower_hasDerivAt
  from QG.Scalar.Measurements.Area.Traces.RadialEnergy

set_option autoImplicit false

private theorem stationRay_continuous_zero_tip {k : ℕ} {f : ℝ → ℝ}
    (hf : RadialEnergyData k f) : ContinuousOn (fun r => if 0 < r then f r else 0) (Ici 0) := by
  intro r hr
  change 0 ≤ r at hr
  rcases hr.eq_or_lt with rfl | hr
  · obtain ⟨a, ha, C, hC, hTip⟩ := hf.tip
    rw [ContinuousWithinAt, ite_eq_right (lt_irrefl (0 : ℝ)), tendsto_zero_iff_norm_tendsto_zero]
    have hId : Tendsto (fun r : ℝ => r) (𝓝[Ici 0] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hPower : Tendsto (fun r : ℝ => C * r^(k+1)) (𝓝[Ici 0] 0) (𝓝 0) := by
      simpa only [zero_pow (Nat.succ_ne_zero k), mul_zero] using (hId.pow (k+1)).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hPower
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with s hs ht
    by_cases hs' : 0 < s
    · simpa only [ite_eq_left hs'] using hTip s ⟨hs', ht⟩
    · simp only [ite_eq_right hs', norm_zero]
      exact mul_nonneg hC (pow_nonneg (mem_Ici.mp hs) _)
  · apply ContinuousAt.continuousWithinAt
    apply (hf.smooth.continuousOn.continuousAt (Ioi_mem_nhds hr)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs using ite_eq_left hs

/-- Lowering the radial profile transposes the derivative pairing under
the opposite-weight relation for the two test functions. -/
theorem stationRayAdjoint {d : ℝ} (hd : 0 < d) {k : ℕ} (hk : 0 < k)
    {f F G : ℝ → ℝ} (hf : RadialEnergyData k f) (hOff : ∀ r > d, f r = 0)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (he : ∀ r ∈ Ioo (0:ℝ) d, deriv G r - deriv F r = (k:ℝ)*((G r + F r)/r)) :
    (∫ r in (0:ℝ)..d, f r * deriv F r) =
      ∫ r in (0:ℝ)..d, lower k f r * deriv G r := by
  let g := lower k f
  let f₀ (r : ℝ) := if 0 < r then f r else 0
  let g₀ (r : ℝ) := if 0 < r then g r else 0
  let A (r : ℝ) := f₀ r * deriv F r
  let H (r : ℝ) := g₀ r * deriv G r
  let B (r : ℝ) := (g₀ r - f₀ r) * (G r + F r) / 2
  have hf₀ : ContinuousOn f₀ (Icc 0 d) :=
    (stationRay_continuous_zero_tip hf).mono Icc_subset_Ici_self
  have hg₀ : ContinuousOn g₀ (Icc 0 d) :=
    (stationRay_continuous_zero_tip (hf.lower hk)).mono Icc_subset_Ici_self
  have hA : ContinuousOn A (Icc 0 d) := hf₀.mul (hF.continuous_deriv (by simp)).continuousOn
  have hH : ContinuousOn H (Icc 0 d) := hg₀.mul (hG.continuous_deriv (by simp)).continuousOn
  have hB : ContinuousOn B (Icc 0 d) :=
    ((hg₀.sub hf₀).mul (hG.continuous.add hF.continuous).continuousOn).div_const 2
  have hLower (r : ℝ) (hr : 0 < r) : g r = f r - 2*(k:ℝ)*scaledMoment k f r := by
    change lower k f r = _
    rw [lower_eq k hk f hr]
    unfold scaledMoment terminalMoment moment
    ring
  have hD (r : ℝ) (hr : r ∈ Ioo (0:ℝ) d) : HasDerivAt B (H r - A r) r := by
    have hfDiff := hf.smooth.differentiableOn (by simp)
    have hfd := (hfDiff.differentiableAt (Ioi_mem_nhds hr.1)).hasDerivAt
    have hgd := lower_hasDerivAt hk hfDiff (RadialEnergyData.momentInt hf) hr.1
    have hDiff : HasDerivAt (fun s => g s - f s) ((k:ℝ)*((g r + f r)/r)) r := by
      apply (hgd.sub hfd).congr_deriv
      rw [hLower r hr.1]
      ring
    have hFd := (hF.differentiable (by simp) r).hasDerivAt
    have hGd := (hG.differentiable (by simp) r).hasDerivAt
    have hRaw : HasDerivAt (fun s => (g s - f s) * (G s + F s) / 2)
        (g r * deriv G r - f r * deriv F r) r := by
      apply ((hDiff.mul (hGd.add hFd)).div_const 2).congr_deriv
      dsimp only [Pi.add_apply]
      linear_combination (g r + f r) / 2 * (he r hr).symm
    have hLocal : B =ᶠ[𝓝 r] fun s => (g s - f s) * (G s + F s) / 2 := by
      filter_upwards [Ioi_mem_nhds hr.1] with s hs
      simp only [B, g₀, f₀, ite_eq_left (mem_Ioi.mp hs)]
    simpa only [H, A, g₀, f₀, ite_eq_left hr.1] using hRaw.congr_of_eventuallyEq hLocal
  have hMoment : (∫ r in Ioi d, moment k f r) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    simp [moment, hOff r hr]
  have hgEnd : g d = f d := by
    simp [hLower d hd, scaledMoment, terminalMoment, hMoment]
  have hEnd : B d = 0 := by simp [B, g₀, f₀, hd, hgEnd]
  have hTip : B 0 = 0 := by simp [B, g₀, f₀]
  have hAi : IntervalIntegrable A volume 0 d := hA.intervalIntegrable_of_Icc hd.le
  have hHi : IntervalIntegrable H volume 0 d := hH.intervalIntegrable_of_Icc hd.le
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le hB hD (hHi.sub hAi)
  rw [intervalIntegral.integral_sub hHi hAi, hEnd, hTip, sub_zero] at h
  calc
    (∫ r in (0:ℝ)..d, f r * deriv F r) = ∫ r in (0:ℝ)..d, A r :=
      intervalIntegral.integral_congr_Ioo_of_le hd.le (fun r hr => by simp [A, f₀, hr.1])
    _ = ∫ r in (0:ℝ)..d, H r := (sub_eq_zero.mp h).symm
    _ = ∫ r in (0:ℝ)..d, lower k f r * deriv G r :=
      intervalIntegral.integral_congr_Ioo_of_le hd.le (fun r hr => by simp [H, g₀, g, hr.1])

end QG.Scalar.Measurements.Stations
