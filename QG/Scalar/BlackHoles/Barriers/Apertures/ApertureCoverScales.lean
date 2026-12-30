import QG.Canonical.BlackHoles.Exterior

/-! Uniform comparison of the three frequency units at active labels. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Aperture (massRange)

namespace QG.Scalar.Barriers

/-- The total mass of any active dyadic block stays comparable with R. -/
theorem cover_total_band {R c : ℝ} {j : ℕ} (hR : 0 < R) (hj : active R j)
    (hc : c ∈ massRange j) : c ∈ Icc (R / 10) (10 * R) := by
  unfold active at hj
  unfold massRange at hc
  exact ⟨by linarith only [hR, hj.1, hc.1], by linarith only [hR, hj.2, hc.2]⟩

theorem cover_label_mass_band {R : ℝ} {s : Schedule} {l : Tag} (hR : 0 < R)
    (hl : QG.Canonical.BH.valid s l) (hj : active R l.1) : M l ∈ Icc (R / 16) (16 * R) := by
  have hc := cover_total_band hR hj hl.2.1
  have hc₀ : 0 ≤ total l := (show 0 ≤ R/10 by positivity).trans hc.1
  have hp : 0 ≤ prompt l := le_min hl.2.2.1 (by norm_num)
  have hp' : prompt l ≤ 1/16 := min_le_right _ _
  have hlow : total l * (15/16) ≤ M l :=
    mul_le_mul_of_nonneg_left (by linarith only [hp']) hc₀
  have hhigh : M l ≤ total l := by
    unfold M
    exact mul_le_of_le_one_right hc₀ (by linarith only [hp])
  exact ⟨by linarith only [hR, hc.1, hlow], by linarith only [hR, hc.2, hhigh]⟩

private theorem cover_log_growth_step {x y : ℝ} (hx : 0 ≤ x) (hy : 16 ≤ y) (hxy : x ≤ 16*y) :
    growth x ≤ growth y + 1 := by
  let a := Real.exp (Real.exp 1)
  have ha : 2 ≤ a := by
    have h := Real.add_one_le_exp (Real.exp 1)
    have h₁ := Real.one_le_exp_iff.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    linarith only [h, h₁]
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hy₀ : 0 ≤ y := by linarith only [hy]
  have hsq : a + x ≤ (a + y)^2 := by
    nlinarith only [hxy, mul_nonneg ha₀ hy₀, mul_nonneg
      (show 0 ≤ a-1 by linarith only [ha]) ha₀, mul_nonneg
      (show 0 ≤ y-16 by linarith only [hy]) hy₀]
  have hax : 1 < a + x := by linarith only [ha, hx]
  have hay : 1 < a + y := by linarith only [ha, hy]
  have hLx := Real.log_pos hax
  have hLy := Real.log_pos hay
  have hInner : Real.log (a + x) ≤ 2 * Real.log (a + y) := calc
    _ ≤ Real.log ((a + y)^2) := Real.log_le_log (by linarith only [hax]) hsq
    _ = _ := by rw [Real.log_pow]; norm_num
  have hOuter := Real.log_le_log hLx hInner
  rw [Real.log_mul (by norm_num) hLy.ne'] at hOuter
  have hLog : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  change 2 + Real.log (Real.log (a+x)) ≤ 2 + Real.log (Real.log (a+y)) + 1
  linarith only [hOuter, hLog]

theorem cover_growth_tendsto : Tendsto growth atTop atTop :=
  tendsto_atTop_add_const_left atTop (2 : ℝ)
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (Real.exp (Real.exp 1)) tendsto_id)))

/-- The nested logarithmic widths are comparable uniformly over the masses
seen on one dyadic block. -/
theorem cover_growth_band {R x : ℝ} (hR : 256 ≤ R) (hG : 64 ≤ growth R)
    (hx : x ∈ Icc (R/16) (16*R)) : growth x ∈ Icc (growth R/2) (2*growth R) := by
  have h₁ := cover_log_growth_step (x := R) (y := x) (by linarith only [hR])
    (by linarith only [hR, hx.1]) (by linarith only [hx.1])
  have h₂ := cover_log_growth_step (x := x) (y := R) (by linarith only [hR, hx.1])
    (by linarith only [hR]) hx.2
  exact ⟨by linarith only [h₁, hG], by linarith only [h₂, hG]⟩

end QG.Scalar.Barriers
