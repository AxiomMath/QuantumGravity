import QG.ScalarModel.Packets
import QG.Scalar.Scattering.LateTime.Angles.LateAngularLocal

/-! A chord bound on the unit sphere from the point-centered secants. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem angularChord_norm (x : Angle) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

private def angularChordDirection (fallback : Angle) (u : Space3) : Angle :=
  if hu : u = 0 then fallback else
    ⟨(‖u‖⁻¹ : ℝ) • u, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) hu⟩

private theorem angularChordDirection_val (fallback : Angle) {u : Space3} (hu : u ≠ 0) :
    (angularChordDirection fallback u).val = (‖u‖⁻¹ : ℝ) • u := by
  simp [angularChordDirection, hu]

private theorem angularChordDirection_continuousAt (fallback : Angle) {u : Space3} (hu : u ≠ 0) :
    ContinuousAt (angularChordDirection fallback) u := by
  apply (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr
  have h : ContinuousAt (fun v : Space3 => (‖v‖⁻¹ : ℝ) • v) u :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu)).smul continuousAt_id
  exact h.congr ((eventually_ne_nhds hu).mono fun _ hv => (angularChordDirection_val fallback hv).symm)

private theorem angularChordDirection_sub (fallback : Angle) {u v : Space3}
    (hu : (1 / 2 : ℝ) ≤ ‖u‖) (hv : v ≠ 0) :
    ‖(angularChordDirection fallback u).val - (angularChordDirection fallback v).val‖ ≤
      4 * ‖u - v‖ := by
  let a := (angularChordDirection fallback u).val
  let b := (angularChordDirection fallback v).val
  have hscale {z : Space3} (hz : z ≠ 0) : ‖z‖ • (angularChordDirection fallback z).val = z := by
    rw [angularChordDirection_val fallback hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),
      one_smul]
  have hu₀ : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu)
  have he : ‖u‖ • (a - b) = (u - v) + (‖v‖ - ‖u‖) • b := by
    change ‖u‖ • ((angularChordDirection fallback u).val - b) =
      (u - v) + (‖v‖ - ‖u‖) • (angularChordDirection fallback v).val
    rw [smul_sub, sub_smul, hscale hu₀, hscale hv]
    abel
  have hb : ‖b‖ = 1 := angularChord_norm _
  have h : ‖u‖ * ‖a - b‖ ≤ 2 * ‖u - v‖ := by
    calc
      _ = ‖‖u‖ • (a - b)‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg u)]
      _ = ‖(u - v) + (‖v‖ - ‖u‖) • b‖ := by rw [he]
      _ ≤ ‖u - v‖ + ‖(‖v‖ - ‖u‖) • b‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, hb, mul_one, abs_sub_comm]
        linarith only [abs_norm_sub_norm_le u v]
  linarith only [h, mul_le_mul_of_nonneg_right hu (norm_nonneg (a - b))]

theorem late_angular_chord {F : Angle → ℂ} {D L : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hb : ∀ x, ‖F x‖ ≤ D)
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, ‖F x - F y‖ ≤ L*‖x.val-y.val‖) :
    ∀ x y, ‖F x - F y‖ ≤ 4*(D+L)*‖x.val-y.val‖ := by
  intro x y
  by_cases hNear : ‖x.val - y.val‖ ≤ (1 / 2 : ℝ)
  · let W := Metric.closedBall x.val (1 / 2 : ℝ)
    let N := angularChordDirection x
    have hLower {u : Space3} (hu : u ∈ W) : (1 / 2 : ℝ) ≤ ‖u‖ := by
      change dist u x.val ≤ _ at hu
      rw [dist_eq_norm] at hu
      have h := norm_sub_norm_le x.val u
      rw [angularChord_norm x, norm_sub_rev] at h
      linarith only [hu, h]
    -- Only the secant's center needs the uniform lower norm bound.
    have hLocal (u : Space3) (hu : u ∈ W) :
        ∀ᶠ v in 𝓝 u, ‖F (N u) - F (N v)‖ ≤ (4 * L) * ‖u - v‖ := by
      have hu₀ : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hLower hu))
      have hCont : ContinuousAt N u := angularChordDirection_continuousAt x hu₀
      filter_upwards [hCont.tendsto.eventually (hl (N u)), eventually_ne_nhds hu₀] with v hF hv
      have hDirection := angularChordDirection_sub x (hLower hu) hv
      exact hF.trans ((mul_le_mul_of_nonneg_left hDirection hL).trans_eq (by ring))
    have hx : x.val ∈ W := Metric.mem_closedBall_self (by norm_num)
    have hy : y.val ∈ W := by
      change dist y.val x.val ≤ _
      rwa [dist_eq_norm, norm_sub_rev]
    have hfixed (z : Angle) : N z.val = z := by
      have hz : z.val ≠ 0 := norm_pos_iff.mp (by rw [angularChord_norm]; exact one_pos)
      apply Subtype.ext
      change (angularChordDirection x z.val).val = z.val
      rw [angularChordDirection_val x hz, angularChord_norm, inv_one, one_smul]
    have h := late_angular_local (f := fun u => F (N u)) (K := 4 * L)
      (convex_closedBall x.val (1 / 2 : ℝ)) hLocal x.val hx y.val hy
    simp only [hfixed] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hD]) (norm_nonneg _))
  · have hFar : (1 / 2 : ℝ) ≤ ‖x.val - y.val‖ := (lt_of_not_ge hNear).le
    calc
      _ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
      _ ≤ D + D := add_le_add (hb x) (hb y)
      _ = (4 * D) * (1 / 2 : ℝ) := by ring
      _ ≤ (4 * D) * ‖x.val - y.val‖ := mul_le_mul_of_nonneg_left hFar (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hL]) (norm_nonneg _)

end QG.Scalar.Scattering
