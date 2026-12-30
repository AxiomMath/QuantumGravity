import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureMask

/-! The flat aperture covers the reference dyadic plateau uniformly over
each contributing mass interval at large stages. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Aperture (massRange enlargedPlateau supportWindow growth_pos)
open scoped Topology

namespace QG.Scalar.Barriers

private theorem aperture_log_base_ge_two :
    (2 : ℝ) ≤ Real.exp (Real.exp 1) := by
  have h := Real.add_one_le_exp (Real.exp 1)
  have h₁ : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  linarith

private theorem aperture_growth_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    growth x ≤ growth y := by
  let a := Real.exp (Real.exp 1)
  have ha : 2 ≤ a := aperture_log_base_ge_two
  have hax : 0 < a+x := by linarith
  have hL : 0 < Real.log (a+x) := Real.log_pos (by linarith)
  exact add_le_add le_rfl (Real.log_le_log hL (Real.log_le_log hax (add_le_add le_rfl hxy)))

private theorem aperture_growth_compare {R : ℝ} (hR : 0 ≤ R) :
    growth R ≤ growth (0.45*R) + 1 := by
  let a := Real.exp (Real.exp 1)
  have ha : 2 ≤ a := aperture_log_base_ge_two
  have hs : a + R ≤ (a + 0.45*R)^2 := by
    nlinarith only [hR, ha, sq_nonneg R, mul_nonneg (sub_nonneg.mpr ha) hR,
      mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a by linarith)]
  have hL₀ : 0 < Real.log (a + R) := Real.log_pos (by linarith)
  have hL₁ : 0 < Real.log (a + 0.45*R) := Real.log_pos (by linarith)
  have hInner : Real.log (a + R) ≤ 2 * Real.log (a + 0.45*R) := by
    calc
      _ ≤ Real.log ((a + 0.45*R)^2) := Real.log_le_log (by linarith) hs
      _ = _ := by rw [Real.log_pow]; norm_num
  have hOuter := Real.log_le_log hL₀ hInner
  rw [Real.log_mul (by norm_num) hL₁.ne'] at hOuter
  have hLog : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  change 2 + Real.log (Real.log (a+R)) ≤ 2 + Real.log (Real.log (a+0.45*R)) + 1
  linarith

private theorem aperture_growth_dyadic_tendsto :
    Tendsto (fun j => growth (r j)) atTop atTop := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact tendsto_atTop_add_const_left atTop (2 : ℝ)
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (Real.exp (Real.exp 1)) hr)))

/-- At sufficiently large dyadic stages the full reference plateau lies
inside the enlarged aperture plateau for every mass in that stage. -/
theorem aperture_dyadicPlateau_subset :
    ∀ᶠ j : ℕ in atTop, ∀ c ∈ massRange j, plateau (r j) 6 ⊆ enlargedPlateau c := by
  filter_upwards [aperture_growth_dyadic_tendsto.eventually_ge_atTop 100] with j hj
  intro c hc
  have hr : 0 < r j := by unfold r; positivity
  have hLo : 0 < 0.45 * r j := by positivity
  have hc₀ : 0 < c := hLo.trans_le hc.1
  have hC := aperture_growth_mono hLo.le hc.1
  have hComp := aperture_growth_compare hr.le
  have hRatio : (99/100 : ℝ) * growth (r j) ≤ growth c := by
    linarith only [hj, hC, hComp]
  have hrG : 0 < growth (r j) := growth_pos hr.le
  have hcG : 0 < growth c := growth_pos hc₀.le
  have hwidth : (growth (r j))^6 ≤ (5/4 : ℝ) * (growth c)^6 := calc
    (growth (r j))^6 ≤ (5/4 : ℝ) * (((99/100 : ℝ) * growth (r j))^6) := by
      rw [mul_pow, ← mul_assoc]
      exact le_mul_of_one_le_left (pow_nonneg hrG.le _) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hRatio _) (by norm_num)
  intro k hk
  have hk' : ((growth (r j))^6)⁻¹ ≤ k ∧ k ≤ (growth (r j))^6 := by
    simpa only [plateau, mem_Icc, zpow_neg, zpow_natCast] using hk
  exact ⟨((inv_le_inv₀ (by positivity) (by positivity)).mpr hwidth).trans hk'.1,
    hk'.2.trans hwidth⟩

/-- The sine aperture is one on the reference plateau, uniformly over
all masses in the dyadic mass range, eventually in the stage index. -/
theorem aperture_dyadicPlateau :
    ∀ᶠ j : ℕ in atTop, ∀ c ∈ massRange j, ∀ k ∈ plateau (r j) 6, apertureSin c k = 1 := by
  filter_upwards [aperture_dyadicPlateau_subset] with j hj
  intro c hc k hk
  have hr : 0 < r j := by unfold r; positivity
  have hc₀ : 0 < c := (by positivity : 0 < 0.45 * r j).trans_le hc.1
  exact aperture_plateau hc₀ (hj c hc hk)

/-- The frequency portion of the canonical margins holds uniformly over
the full dyadic mass interval once the stage is sufficiently large. -/
theorem aperture_frequency_margins :
    ∀ᶠ j : ℕ in atTop, ∀ c ∈ massRange j,
      (∀ k, 0 ≤ apertureSin c k ∧ 0 ≤ apertureCos c k) ∧
      (∀ k ∈ plateau (r j) 6, apertureSin c k = 1) ∧
      (∀ k ∈ enlargedPlateau c, apertureSin c k = 1) ∧
      tsupport (apertureSin c) ∩ Ioi (0 : ℝ) ⊆ supportWindow c := by
  filter_upwards [aperture_dyadicPlateau] with j hj
  intro c hc
  have hr : 0 < r j := by unfold r; positivity
  have hc₀ : 0 < c := (by positivity : 0 < 0.45 * r j).trans_le hc.1
  exact ⟨aperture_nonneg c, hj c hc, fun _ hk => aperture_plateau hc₀ hk,
    aperture_supportWindow hc₀⟩

end QG.Scalar.Barriers
