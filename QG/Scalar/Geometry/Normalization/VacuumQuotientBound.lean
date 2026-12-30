import QG.Scalar.Geometry.Normalization.VacuumNoFlatSequence
import QG.Scalar.Geometry.Normalization.VacuumRescaling

/-! Bounds for the ratio of the vacuum Laplacian to the square root. -/

noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- The normalized Laplacian on the positive locus, extended by zero at zeros. -/
def vacuumLaplacianQuotient (h : Function3) (x : Space3) : ℝ :=
  grad2 h x / √(h x)

private theorem vacuumQuotient_nonneg {h : Function3} (hs : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (x : Space3) : 0 ≤ vacuumLaplacianQuotient h x :=
  div_nonneg (grad2_nonnegative_of_vacuum_polynomial (hs.of_le (by decide)) hn he x)
    (Real.sqrt_nonneg _)

private theorem vacuum_quotient_sequence_contradiction {h : Function3}
    (hs : ContDiff ℝ 4 h) (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) {x : ℕ → Space3}
    (hx : Tendsto x atTop (𝓝 z)) {κ : ℝ} (hκ : 0 < κ)
    (hq : ∀ n, κ ≤ vacuumLaplacianQuotient h (x n))
    (hsmall : Tendsto (fun n => (vacuumLaplacianQuotient h (x n))⁻¹) atTop (𝓝 0) ∨
      iteratedFDeriv ℝ 4 h z = 0) : False := by
  let a (n : ℕ) := h (x n)
  let b (n : ℕ) := grad2 h (x n)
  let q (n : ℕ) := vacuumLaplacianQuotient h (x n)
  let r (n : ℕ) := √(a n / b n)
  let H (n : ℕ) : Function3 := fun y => (a n)⁻¹ * h (x n + r n • y)
  have ha (n : ℕ) : 0 < a n := by
    have hqn : 0 < q n := lt_of_lt_of_le hκ (hq n)
    by_contra! hh
    have haz : a n = 0 := le_antisymm hh (hn _)
    change 0 < b n / √(a n) at hqn
    simp [haz] at hqn
  have hb (n : ℕ) : 0 < b n := by
    have hqn : 0 < q n := lt_of_lt_of_le hκ (hq n)
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos_of_pos (ha n))).mp hqn
  have ha_lim : Tendsto a atTop (𝓝 0) := hz ▸ hs.continuous.continuousAt.tendsto.comp hx
  have hr_sq (n : ℕ) : r n ^ 2 = a n / b n := Real.sq_sqrt (div_nonneg (ha n).le (hb n).le)
  have hr_arg_le (n : ℕ) : a n / b n ≤ √(a n) / κ := by
    have hden := (le_div_iff₀ (Real.sqrt_pos_of_pos (ha n))).1 (hq n)
    change κ * √(a n) ≤ b n at hden
    have hmul := mul_le_mul_of_nonneg_left hden (Real.sqrt_nonneg (a n))
    rw [div_le_div_iff₀ (hb n) hκ]
    calc
      a n * κ = (√(a n))^2 * κ := congrArg (· * κ) (Real.sq_sqrt (ha n).le).symm
      _ = √(a n) * (κ * √(a n)) := by ring
      _ ≤ √(a n) * b n := hmul
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have harg : Tendsto (fun n => a n / b n) atTop (𝓝 0) := by
      have hu := (Real.continuous_sqrt.continuousAt.tendsto.comp ha_lim).div_const κ
      simp only [Real.sqrt_zero, zero_div] at hu
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
        (.of_forall fun n => div_nonneg (ha n).le (hb n).le) (.of_forall hr_arg_le)
    simpa only [r, Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp harg
  have hr_coeff (n : ℕ) : ‖(a n)⁻¹ * r n ^ 4‖ = (q n)⁻¹ ^ 2 := by
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (ha n).le) (pow_nonneg (Real.sqrt_nonneg _) 4)), show r n ^ 4 = (r n ^ 2)^2 by ring, hr_sq]
    change (a n)⁻¹ * (a n / b n)^2 = ((b n / √(a n))⁻¹)^2
    rw [inv_div, div_pow, div_pow, Real.sq_sqrt (ha n).le]
    field_simp [(ha n).ne', (hb n).ne']
  have hCoeff_le (n : ℕ) : (q n)⁻¹ ^ 2 ≤ κ⁻¹ ^ 2 := by
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hκ.le.trans (hq n)))
      (inv_le_inv₀ (hκ.trans_le (hq n)) hκ |>.2 (hq n)) 2
  let F : Space3 → _ := iteratedFDeriv ℝ 4 h
  have hF : Continuous F := hs.continuous_iteratedFDeriv (by decide)
  have hUniform (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ y ∈ closedBall (0 : Space3) R,
        ‖F (x n + r n • y) - F z‖ < δ := by
    obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hF.continuousAt δ hδ
    have h₁ := Metric.tendsto_nhds.1 hx (η / 2) (by positivity)
    have h₂ := Metric.tendsto_nhds.1 hr_lim (η / (2 * R)) (by positivity)
    filter_upwards [h₁, h₂] with n hn₁ hn₂ y hy
    rw [dist_eq_norm] at hn₁
    rw [dist_zero_right] at hn₂
    rw [mem_closedBall, dist_zero_right] at hy
    have hmove : ‖r n • y‖ < η / 2 := by
      rw [norm_smul]
      have hprod := mul_le_mul_of_nonneg_left hy (norm_nonneg (r n))
      have hstrict := (lt_div_iff₀ (by positivity : 0 < 2 * R)).1 hn₂
      linarith only [hprod, hstrict]
    have hdist : dist (x n + r n • y) z < η := by
      rw [dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans_lt (by linarith only [hn₁, hmove])
    simpa only [dist_eq_norm] using hcont hdist
  refine normalized_vacuum_fourth_not_locally_zero (H := H)
    (fun n => by
      have haff : ContDiff ℝ 4 (fun y : Space3 => x n + r n • y) :=
        (contDiff_const (c := x n)).add (contDiff_id.const_smul (r n))
      exact contDiff_const.mul (hs.comp haff))
    (fun n y => mul_nonneg (inv_nonneg.mpr (ha n).le) (hn _))
    (fun n => by simpa only [H, smul_zero, add_zero] using inv_mul_cancel₀ (ha n).ne')
    (fun n => ?_)
    (fun n => vacuum_rescale_polynomial (hs.of_le (by decide)) he _ _ _) ?_
  · rw [(vacuum_rescale_partials (hs.of_le (by decide)) (x n) (r n) (a n)⁻¹).2,
      smul_zero, add_zero, hr_sq]
    change (a n)⁻¹ * (a n / b n) * b n = 1
    field_simp [(ha n).ne', (hb n).ne']
  intro R δ hR hδ
  have hDer (n : ℕ) (y : Space3) :
      ‖iteratedFDeriv ℝ 4 (H n) y‖ = (q n)⁻¹ ^ 2 * ‖F (x n + r n • y)‖ := by
    rw [vacuum_rescale_fourth_norm hs, hr_coeff]
  rcases hsmall with hinv | hf₀
  · let B := ‖F z‖ + 1
    have hB : 0 < B := by positivity
    have hsquare := Metric.tendsto_nhds.1 (hinv.pow 2) (δ / B) (by positivity)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.dist_eq, sub_zero] at hsquare
    filter_upwards [hUniform R 1 hR zero_lt_one, hsquare] with n hun hsq y hy
    have hFle : ‖F (x n + r n • y)‖ ≤ B := by
      have htri := norm_add_le (F (x n + r n • y) - F z) (F z)
      rw [sub_add_cancel] at htri
      exact htri.trans (by have := hun y hy; dsimp only [B]; linarith)
    rw [abs_of_nonneg (sq_nonneg _)] at hsq
    rw [hDer]
    exact ((mul_le_mul_of_nonneg_left hFle (sq_nonneg _)).trans_lt
      ((lt_div_iff₀ hB).1 hsq)).le
  · have hκsq : 0 < κ⁻¹ ^ 2 := pow_pos (inv_pos.mpr hκ) _
    filter_upwards [hUniform R (δ / (κ⁻¹ ^ 2)) hR (by positivity)] with n hun y hy
    have hlt := hun y hy
    change F z = 0 at hf₀
    rw [hf₀, sub_zero] at hlt
    rw [hDer]
    exact ((mul_le_mul_of_nonneg_right (hCoeff_le n) (norm_nonneg _)).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hκsq).1 hlt)).le

/-- The quotient remains bounded near every zero. -/
theorem vacuum_quotient_eventually_le_at_zero {h : Function3} (hs : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 z, vacuumLaplacianQuotient h y ≤ M := by
  by_contra! hbad
  have hlarge (n : ℕ) : ∃ y : Space3, dist y z < (↑n + 1 : ℝ)⁻¹ ∧
      (↑n + 1 : ℝ) < vacuumLaplacianQuotient h y := by
    obtain ⟨y, hy, hq⟩ := frequently_iff.mp (hbad (↑n + 1))
      (ball_mem_nhds z (inv_pos.mpr (by positivity : 0 < (↑n + 1 : ℝ))))
    exact ⟨y, hy, hq⟩
  choose x hx hq using hlarge
  have hnTop : Tendsto (fun n : ℕ => (↑n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim := tendsto_inv_atTop_zero.comp hnTop
  have hxt : Tendsto x atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => dist_nonneg) (.of_forall fun n => (hx n).le)
  have hqt : Tendsto (fun n => vacuumLaplacianQuotient h (x n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hq n).le) hnTop
  have hOne (n : ℕ) : (1 : ℝ) ≤ vacuumLaplacianQuotient h (x n) :=
    by linarith only [hq n, Nat.cast_nonneg (α := ℝ) n]
  exact vacuum_quotient_sequence_contradiction hs hn he hz hxt zero_lt_one hOne
    (Or.inl (tendsto_inv_atTop_zero.comp hqt))

/-- At flat zeros the quotient tends to zero on the full neighborhood. -/
theorem vacuum_quotient_tendsto_zero_of_flat_zero {h : Function3} (hs : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (hFz : iteratedFDeriv ℝ 4 h z = 0) :
    Tendsto (vacuumLaplacianQuotient h) (𝓝 z) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro κ hκ
  by_contra! hbad
  have hFreq : ∃ᶠ y in 𝓝 z, κ ≤ vacuumLaplacianQuotient h y := by
    apply hbad.mono
    intro y hy
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (vacuumQuotient_nonneg hs hn he y)] using hy
  obtain ⟨x, hx, hq⟩ := exists_seq_forall_of_frequently hFreq
  exact vacuum_quotient_sequence_contradiction hs hn he hz hx hκ hq (Or.inr hFz)

end QG.Scalar.Geometry
