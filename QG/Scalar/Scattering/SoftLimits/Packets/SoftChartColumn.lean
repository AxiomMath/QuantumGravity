import QG.Scalar.Scattering.SoftLimits.Packets.SoftChartAngle
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSamplingSupport
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSamplingColumn

/-! The reverse sampling integral on the dilated hard chart. The angular
variation in the incoming energy is smaller than the jitter width. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

private theorem softChart_prices {C A R δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), 4 * (a^5 * R) ≤ δ ∧
      C * (a^5 * A) * ((2/3:ℝ) * (1 + |Real.log a|)) ≤ 1 := by
  have h₅ : Tendsto (fun a : ℝ => a^5) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ha.pow 5
  have hlog : Tendsto (fun a : ℝ => Real.log a * a^5) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_ofNat] using
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (5:ℝ))
  have hδ' : Tendsto (fun a : ℝ => 4 * (a^5 * R)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₅.mul_const R).const_mul 4
  have he : Tendsto (fun a : ℝ => C * (a^5 * A) * ((2/3:ℝ) * (1 + |Real.log a|)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (h₅.add hlog.abs).const_mul (C * A * (2/3))
    simp only [abs_zero,add_zero,mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [abs_mul,abs_of_pos (pow_pos (show 0 < a from ha) 5)]
    ring
  exact (hδ'.eventually_le_const hδ).and (he.eventually_le_const zero_lt_one)

set_option maxHeartbeats 1400000 in
/-- A constant independent of scale, sampled date and spatial total,
for every nonzero marked momentum in the observed soft annulus. -/
theorem hardShift_soft_chart (c : Constants) {K : Set Four} (hK : IsCompact K)
    (hcone : K ⊆ futureCone) {d D R : ℝ} (hd : 0 < d) (hD : 0 < D)
    (hr : 0 < R) (hE : ∀ p ∈ K, p.1 ∈ Icc d D) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (i : Fin 2) (v q : Space3), q ≠ 0 → ‖q‖ ≤ a^6 * R →
      ∀ t n₀, (∫⁻ e in {e : ℝ | a⁻¹ • ((e,v) : Four) ∈ K}, ∫⁻ n,
        hardShiftChartDensity c v q i e n t n₀ ∂phaseTwo) ≤
        ENNReal.ofReal (hardShiftJitterBound * 8) := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨C,hC,δ,hδ,hθ⟩ := hardShift_soft_angle i hK hcone
  let A := max (3*R) (2*R/d)
  filter_upwards [self_mem_nhdsWithin,hardShift_soft_logs c hd hD,
    softChart_prices (A := A) (R := R) (C := C) hδ] with a ha hlog hprice v q hq hq' t n₀
  have ha' : 0 < a := ha
  let S := {e : ℝ | a⁻¹ • ((e,v) : Four) ∈ K}
  have hm : MeasurableSet S :=
    (show Measurable (fun e : ℝ => a⁻¹ • ((e,v) : Four)) by fun_prop) hK.measurableSet
  have he (e : ℝ) (h : e ∈ S) : e ∈ Icc (a*d) (a*D) := by
    have hp := hE _ h
    change d ≤ a⁻¹ * e ∧ a⁻¹ * e ≤ D at hp
    exact ⟨(le_inv_mul_iff₀ ha').mp hp.1, (inv_mul_le_iff₀ ha').mp hp.2⟩
  apply hardShift_soft_column c v q hq i t n₀ S hm hlog.1 (fun e h => hlog.2 _ (he e h))
  intro e hmem n hden
  have he' := (he e hmem).1
  obtain ⟨het,hn⟩ := hardShift_soft_support c v q hq i ((mul_pos ha' hd).trans_le he') n t n₀ hden
  have hq₀ : ‖q‖ / a ≤ a^5 * R :=
    (div_le_iff₀ ha').mpr (hq'.trans_eq (by ring))
  have he₀ : |t-e| / a ≤ a^5 * (3 * R) := by
    rw [div_le_iff₀ ha']
    exact (het.trans (mul_le_mul_of_nonneg_left hq' (by norm_num))).trans_eq (by ring)
  have hδ₀ : |t-e| / a + ‖q‖ / a ≤ δ :=
    (add_le_add he₀ hq₀).trans ((le_of_eq (by ring)).trans hprice.1)
  have hn₀ : ‖n.val - n₀.val‖ ≤ a^5 * (2 * R/d) := by
    refine hn.trans ((mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) hq' (mul_pos ha' hd) he') (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    field_simp
  refine (hθ ha' v q n n₀ hmem hδ₀).trans ?_
  have hmax : max (|t-e| / a) ‖n.val - n₀.val‖ ≤ a^5 * A :=
    max_le (he₀.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      (hn₀.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  exact (mul_le_mul_of_nonneg_left hmax hC).trans ((le_div_iff₀ hlog.1).mpr hprice.2)

end QG.Scalar.Scattering
