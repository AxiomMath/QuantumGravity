import QG.Scalar.Scattering.Shifts.HardShiftReverseSlab

/-! The incoming density is uniformly bounded on every outgoing slab
separated from zero. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow

local instance reverseDensityPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem reverse_cap_abs_le (τ : ℝ) (n u : Angle) :
    capBump τ n.val u ≤ expNegInvGlue 1 := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hi := real_inner_le_norm n.val u.val
  rw [hn,hu,one_mul] at hi
  exact expNegInvGlue.monotone (sub_le_self 1 (div_nonneg (sub_nonneg.mpr hi) (sq_nonneg τ)))

private theorem reverse_cap_measurable (τ : ℝ) (n : Angle) :
    Measurable (capBump τ n.val) := by
  unfold capBump
  apply (expNegInvGlue.contDiff (n := 0)).continuous.measurable.comp
  fun_prop

private theorem reverse_cap_integrable (τ : ℝ) (n : Angle) :
    Integrable (capBump τ n.val) phaseTwo := by
  refine Integrable.of_bound (reverse_cap_measurable τ n).aestronglyMeasurable
    (expNegInvGlue 1) (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ capBump τ n.val u from expNegInvGlue.nonneg _)]
  exact reverse_cap_abs_le τ n u

private theorem reverse_cap_integral_pos (τ : ℝ) (n : Angle) :
    0 < ∫ u, capBump τ n.val u ∂phaseTwo := by
  have hnonneg := integral_nonneg (μ := phaseTwo) (f := capBump τ n.val) (fun u : Angle =>
    show 0 ≤ capBump τ n.val u from expNegInvGlue.nonneg _)
  refine lt_of_le_of_ne hnonneg ?_
  intro h
  have hn := angular_normalized τ n.val (mem_sphere_zero_iff_norm.mp n.property)
  simp only [angular, ← h, div_zero, integral_zero, zero_ne_one] at hn

theorem hardShiftReverse_angular_le (nref : Angle) {τ₀ τ : ℝ}
    (h₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (n u : Angle) :
    angular τ n.val u ≤ expNegInvGlue 1 / ∫ m, capBump τ₀ nref.val m ∂phaseTwo := by
  have hpos := reverse_cap_integral_pos τ₀ nref
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hdenom : (∫ m, capBump τ₀ nref.val m ∂phaseTwo) ≤ ∫ m, capBump τ n.val m ∂phaseTwo := by
    rw [hardShift_capIntegral_eq τ₀ nref n]
    refine integral_mono (reverse_cap_integrable τ₀ n) (reverse_cap_integrable τ n) fun m => ?_
    have hm : ‖m.val‖ = 1 := mem_sphere_zero_iff_norm.mp m.property
    have hi := real_inner_le_norm n.val m.val
    rw [hn,hm,one_mul] at hi
    exact expNegInvGlue.monotone (sub_le_sub_left
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hi) (sq_pos_of_pos h₀)
        (pow_le_pow_left₀ h₀.le hτ 2)) 1)
  unfold angular
  refine (div_le_div_of_nonneg_right (reverse_cap_abs_le τ n u)
    (hpos.trans_le hdenom).le).trans ?_
  exact div_le_div_of_nonneg_left (expNegInvGlue.nonneg _) hpos hdenom

theorem hardShiftReverseSlab_slope_lower (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hε : 0 < ε) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (he : ε ≤ energy k) (hD : energy k ≤ D) :
    let ρ := ε * (ε/c.mass)^6
    let L := 1 + |Real.log (ε/c.mass)| + |Real.log (D/c.mass)|
    ρ / L ≤ hardShiftJitterSlope c k := by
  have hmass := hardShift_mass_pos c
  have he₀ := div_pos hε hmass
  have he₁ := div_pos (hε.trans_le he) hmass
  have hlower := Real.strictMonoOn_log.monotoneOn he₀ he₁ (div_le_div_of_nonneg_right he hmass.le)
  have hupper := Real.strictMonoOn_log.monotoneOn he₁
    (div_pos ((hε.trans_le he).trans_le hD) hmass) (div_le_div_of_nonneg_right hD hmass.le)
  have hlog : logFactor c k ≤ 1 + |Real.log (ε/c.mass)| + |Real.log (D/c.mass)| := by
    unfold logFactor scale
    have ha := le_abs_self (Real.log (D/c.mass))
    have hb := neg_abs_le (Real.log (ε/c.mass))
    rcases le_total 0 (Real.log (energy k/c.mass)) with h | h
    · rw [abs_of_nonneg h]
      linarith [abs_nonneg (Real.log (ε/c.mass))]
    · rw [abs_of_nonpos h]
      linarith [abs_nonneg (Real.log (D/c.mass))]
  have hpos : 0 < logFactor c k := by unfold logFactor; positivity
  unfold hardShiftJitterSlope
  exact (div_le_div_of_nonneg_left (by positivity) hpos hlog).trans
    (div_le_div_of_nonneg_right (hardShiftReverseSlab_lower_le_radius c hB hε hk hm he) hpos.le)

end QG.Scalar.Scattering
