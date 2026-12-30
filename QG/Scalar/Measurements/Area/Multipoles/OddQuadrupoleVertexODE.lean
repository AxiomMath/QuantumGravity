import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleTipPrimitive
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Vertex conditions for the actual odd strain obtained from the projected equations. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Laboratory

private theorem zero_mul_of_eventually_bounded {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖f r‖ ≤ M) :
    Tendsto (fun r => r * f r) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => ‖r‖ * M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using
      ((continuous_norm.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto.mul_const M)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun r => norm_nonneg _) ?_
  filter_upwards [hM] with r hr
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hr (norm_nonneg r)

private theorem displacement_bounded_right {q v : ℝ → ℝ} {D : ℝ}
    (hq₀ : HasDerivAt q D 0) (hqz : q 0 = 0)
    (hv : ∀ r > 0, HasDerivAt v (-q r / r) r) :
    ∃ M, ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖v r‖ ≤ M := by
  have ht : Tendsto (fun r => q r / r) (𝓝[>] 0) (𝓝 D) := by
    simpa only [zero_add, hqz, sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
      hq₀.tendsto_slope_zero_right
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖q r / r‖ ≤ ‖D‖ + 1 :=
    (ht.norm.eventually_lt_const (lt_add_one _)).mono fun _ hr => hr.le
  obtain ⟨δ, hδ, hbd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  change 0 < δ at hδ
  let u := δ / 2
  have hu : u ∈ Ioo 0 δ := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  refine ⟨‖v u‖ + (‖D‖ + 1) * δ, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hd (s : ℝ) (hs : s ∈ Ioo 0 δ) : ‖deriv v s‖ ≤ ‖D‖ + 1 := by
    rw [(hv s hs.1).deriv, neg_div, norm_neg]
    exact hbd hs
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s (hs : s ∈ Ioo 0 δ) => (hv s hs.1).differentiableAt) hd (convex_Ioo 0 δ) hu hr
  have hrange : ‖r - u‖ ≤ δ := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hr.1, hu.2], by linarith [hr.2, hu.1]⟩
  calc
    ‖v r‖ = ‖(v r - v u) + v u‖ := by rw [sub_add_cancel]
    _ ≤ ‖v r - v u‖ + ‖v u‖ := norm_add_le _ _
    _ ≤ _ := by linarith [hm.trans (mul_le_mul_of_nonneg_left hrange (by positivity : 0 ≤ ‖D‖+1))]

/-- A differentiable odd mixed moment that vanishes at the tip bounds the
normalized displacement through its projected geodesic equation. This gives
both vertex conditions needed for the actual odd Volterra profile. -/
theorem oddQuadrupole_vertex_of_position {q qₜ qᵣ v : ℝ → ℝ} {D : ℝ}
    (hq₀ : HasDerivAt q D 0) (hqz : q 0 = 0)
    (hᵣ₀ : ContinuousAt qᵣ 0) (hₜ₀ : ContinuousAt qₜ 0)
    (hv : ∀ r > 0, HasDerivAt v (-q r / r) r)
    (hq : ∀ r > 0, HasDerivAt q (qᵣ r - qₜ r) r)
    (hᵣ : ∀ r > 0, HasDerivAt qᵣ (-deriv qₜ r - 4 / r * qᵣ r + 4 / r ^ 2 * q r) r) :
    let strain := fun r => -(r * qᵣ r + 3 * q r + 4 * v r) / Real.sqrt 12
    let master := fun r => r ^ 2 * qₜ r / Real.sqrt 12
    ContinuousOn (fun r => r * strain r) (Ici 0) ∧
      Tendsto (fun r => r ^ 2 * strain r - r * master r) (𝓝[>] 0) (𝓝 0) := by
  intro strain master
  obtain ⟨M,hM⟩ := displacement_bounded_right hq₀ hqz hv
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.continuousAt.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
  have hqRight := (hq₀.continuousAt.continuousWithinAt (s := Ioi 0)).tendsto
  have hqrRight := (hᵣ₀.continuousWithinAt (s := Ioi 0)).tendsto
  have hqtRight := (hₜ₀.continuousWithinAt (s := Ioi 0)).tendsto
  have ha := (hi.pow 2).mul hqrRight
  have hb := (hi.mul hqRight).const_mul 3
  have hc := (zero_mul_of_eventually_bounded hM).const_mul 4
  have hs : Tendsto (fun r => r * strain r) (𝓝[>] 0) (𝓝 0) := by
    have h := ((ha.add hb).add hc).neg.div_const (Real.sqrt 12)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, add_zero, neg_zero, zero_div] at h
    refine h.congr fun r => ?_
    dsimp only [strain]
    ring
  have hmaster : Tendsto master (𝓝[>] 0) (𝓝 0) := by
    simpa only [master, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_div] using
      ((hi.pow 2).mul hqtRight).div_const (Real.sqrt 12)
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases (show 0 ≤ r from hr).eq_or_lt with he | hp
    · subst r
      rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} by ext r; simp [le_iff_lt_or_eq, eq_comm],
        continuousWithinAt_union]
      exact ⟨by simpa only [ContinuousWithinAt, zero_mul] using hs, continuousWithinAt_singleton⟩
    · apply ContinuousAt.continuousWithinAt
      unfold strain
      exact continuousAt_id.mul (((((continuousAt_id.mul (hᵣ r hp).continuousAt).add
        ((hq r hp).continuousAt.const_mul 3)).add ((hv r hp).continuousAt.const_mul 4)).neg).div_const _)
  · have h := (hi.mul hs).sub (hi.mul hmaster)
    simp only [mul_zero, sub_zero] at h
    refine h.congr fun r => ?_
    ring

end QG.Scalar.Laboratory
