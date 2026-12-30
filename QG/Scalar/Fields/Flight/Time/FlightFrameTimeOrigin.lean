import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

noncomputable section

open Set Metric Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false

theorem flight_frame_time_origin (c : Constants) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi * c.G * η^2,a)
      0 < b ∧ 8*b < d ∧ ∀ θ ∈ closedBall p r,
        ‖θ‖ < d ∧ ‖rimStrengthToAmplitude c θ‖ < d := by
  have hReparam : Continuous (rimStrengthToAmplitude c) := by
    unfold rimStrengthToAmplitude
    fun_prop
  have hZero : rimStrengthToAmplitude c 0 = 0 := by
    simp [rimStrengthToAmplitude]
  have hParamNear : ∀ᶠ θ : Param in 𝓝 0, ‖θ‖ < d :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hd)
  have hAmplNear : ∀ᶠ θ : Param in 𝓝 0, ‖rimStrengthToAmplitude c θ‖ < d := by
    apply hReparam.norm.continuousAt.eventually_lt continuousAt_const
    simpa only [hZero, norm_zero] using hd
  obtain ⟨ρ, hρ, hBall⟩ := Metric.eventually_nhds_iff.mp (hParamNear.and hAmplNear)
  have hHalf : 0 < ρ / 2 := half_pos hρ
  have hStrength : Continuous (fun η : ℝ => Real.pi * c.G * η^2) :=
    continuous_const.mul (continuous_id.pow 2)
  have hEta : ∀ᶠ η in 𝓝 (0 : ℝ), ‖Real.pi * c.G * η^2‖ < ρ / 2 := by
    apply hStrength.norm.continuousAt.eventually_lt continuousAt_const
    simpa using hHalf
  filter_upwards [Ioo_mem_nhdsGT hHalf] with a ha
  filter_upwards [Ioo_mem_nhdsGT (div_pos hd (by norm_num : (0 : ℝ) < 8))] with b hb
  filter_upwards [hEta.filter_mono nhdsWithin_le_nhds] with η hη
  filter_upwards [Ioo_mem_nhdsGT hHalf] with r hr
  let p : Param := (Real.pi * c.G * η^2, a)
  have hCenter : dist p 0 < ρ / 2 := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hη, by simpa only [p, Real.norm_eq_abs, abs_of_pos ha.1] using ha.2⟩
  have hRadius : r + dist p 0 < ρ := by linarith only [hr.2, hCenter]
  refine ⟨hb.1, ?_, fun θ hθ => hBall (closedBall_subset_ball' hRadius hθ)⟩
  simpa only [mul_comm b 8] using (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hb.2

end QG.Scalar.Fields
