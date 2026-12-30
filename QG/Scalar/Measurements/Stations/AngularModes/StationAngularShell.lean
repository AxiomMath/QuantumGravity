import QG.Geometry.Constraints.Sphere
import QG.ScalarModel.Packets

/-! Polar integration on the marked part of the shell with radii one and two. -/

open MeasureTheory QG.ScalarModel Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The integral of the radial extension over the marked shell factors into
a radial moment and the solid-angle integral. -/
theorem stationAngularShell (d : ℝ) {f : Function3} (hf : Continuous f)
    (h : ∀ n : Angle, d * n.val 0 ≤ 0 → f n.val = 0) :
    (∫ x in {x : Space3 | ‖x‖ ∈ Ioo (1 : ℝ) 2 ∧ 0 < d * x 0}, f (‖x‖⁻¹ • x)) =
    (∫ r in Ioo (1 : ℝ) 2, r ^ 2) * ∫ n : Angle, f n.val ∂solid := by
  let shell : Set Space3 := {x | ‖x‖ ∈ Ioo (1 : ℝ) 2 ∧ 0 < d * x 0}
  let F : Function3 := shell.indicator (fun x => f (‖x‖⁻¹ • x))
  have hShell : MeasurableSet shell :=
    (measurableSet_Ioo.preimage continuous_norm.measurable).inter
      (measurableSet_Ioi.preimage
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).measurable)
  let K : Set Space3 := Metric.closedBall 0 2 ∩ ((fun x : Space3 => ‖x‖) ⁻¹' Ici (1 : ℝ))
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : Space3) 2).inter_right (isClosed_Ici.preimage continuous_norm)
  have hSub : shell ⊆ K := by
    intro x hx
    exact ⟨Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.1.2.le), hx.1.1.le⟩
  have hNormInv : ContinuousOn (fun x : Space3 => ‖x‖⁻¹) K :=
    continuous_norm.continuousOn.inv₀ fun x hx =>
      ne_of_gt (zero_lt_one.trans_le (show (1 : ℝ) ≤ ‖x‖ from hx.2))
  have hExtension : ContinuousOn (fun x : Space3 => f (‖x‖⁻¹ • x)) K :=
    hf.comp_continuousOn (hNormInv.smul continuous_id.continuousOn)
  have hF : Integrable F :=
    (integrable_indicator_iff hShell).mpr ((hExtension.integrableOn_compact hK).mono_set hSub)
  have hRayNorm (r : ℝ) (hr : 0 < r) (n : Angle) : ‖r • n.val‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp n.property, mul_one]
  calc
    _ = ∫ x, F x := (integral_indicator hShell).symm
    _ = ∫ r in Ioi (0 : ℝ), r ^ 2 * ∫ n : Angle, F (r • n.val) ∂solid :=
      QG.Geometry.polar_integral hF
    _ = ∫ r in Ioo (1 : ℝ) 2, r ^ 2 * ∫ n : Angle, F (r • n.val) ∂solid := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun r hr => zero_lt_one.trans hr.1) ?_
      intro r hr
      have hZero (n : Angle) : F (r • n.val) = 0 :=
        indicator_of_notMem (fun hx => hr.2 (hRayNorm r hr.1 n ▸ hx.1)) _
      simp only [hZero, integral_zero, mul_zero]
    _ = ∫ r in Ioo (1 : ℝ) 2, r ^ 2 * ∫ n : Angle, f n.val ∂solid := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => congrArg (r ^ 2 * ·) ?_
      have hPos : 0 < r := zero_lt_one.trans hr.1
      refine integral_congr_ae (ae_of_all _ fun n => ?_)
      have hSign : d * (r • n.val) 0 = r * (d * n.val 0) := by
        change d * (r * n.val 0) = _
        ring
      change shell.indicator (fun x => f (‖x‖⁻¹ • x)) (r • n.val) = f n.val
      by_cases hn : 0 < d * n.val 0
      · have hx : r • n.val ∈ shell :=
          ⟨by rwa [hRayNorm r hPos n], by rw [hSign]; exact mul_pos hPos hn⟩
        rw [indicator_of_mem hx, hRayNorm r hPos n, smul_smul,
          inv_mul_cancel₀ hPos.ne', one_smul]
      · have hx : r • n.val ∉ shell :=
          fun hx => hn ((mul_pos_iff_of_pos_left hPos).mp (hSign ▸ hx.2))
        rw [indicator_of_notMem hx, h n (le_of_not_gt hn)]
    _ = _ := integral_mul_const _ _

end QG.Scalar.Measurements.Stations
