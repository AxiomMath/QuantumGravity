import QG.Scalar.BlackHoles.Barriers.RadialWaves.Tortoise

/-! Exterior positivity, endpoint decay and integrability of the three radial potentials. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

private def angular (l : ℕ) : ℝ := (l : ℝ) * (l + 1)

private def polarParameter (l : ℕ) : ℝ := (angular l - 2) / 2

/-- After extracting the factor `(1 - 2/r) / r²`, the residual potential is
a continuous function of the reciprocal radius, including at both endpoints. -/
private def radialFactor (s : Species) (l : ℕ) (q : ℝ) : ℝ :=
  let a := angular l
  let μ := polarParameter l
  match s with
  | .scalar => a + 2 * q
  | .odd => a - 6 * q
  | .polar => 2 * (μ ^ 2 * (μ + 1) + 3 * μ ^ 2 * q + 9 * μ * q ^ 2 + 9 * q ^ 3) /
      (μ + 3 * q) ^ 2

private theorem angular_ge_six {l : ℕ} (hl : 2 ≤ l) : 6 ≤ angular l := by
  have h : 2 ≤ (l : ℝ) := by exact_mod_cast hl
  unfold angular
  nlinarith [sq_nonneg ((l : ℝ) - 2)]

private theorem polarParameter_ge_two {l : ℕ} (hl : 2 ≤ l) : 2 ≤ polarParameter l := by
  unfold polarParameter
  linarith [angular_ge_six hl]

private theorem inv_mem_Icc {r : ℝ} (hr : 2 < r) : r⁻¹ ∈ Icc (0 : ℝ) (1 / 2) := by
  refine ⟨by positivity, ?_⟩
  simpa only [one_div] using (inv_le_inv₀ (by linarith : 0 < r) (by norm_num : (0 : ℝ) < 2)).mpr hr.le

private theorem radialFactor_contDiffAt (s : Species) (l : ℕ) (h : validMode s l)
    {q : ℝ} (hq : 0 ≤ q) : ContDiffAt ℝ ∞ (radialFactor s l) q := by
  cases s with
  | scalar => unfold radialFactor; fun_prop
  | odd => unfold radialFactor; fun_prop
  | polar =>
    have hμ := polarParameter_ge_two (h (by decide))
    have hd : 0 < polarParameter l + 3 * q := by linarith
    unfold radialFactor
    exact ContDiffAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hd.ne')

private theorem radialFactor_pos (s : Species) (l : ℕ) (h : validMode s l)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 2) : 0 < radialFactor s l q := by
  cases s with
  | scalar => unfold radialFactor angular; positivity
  | odd =>
    have ha := angular_ge_six (h (by decide))
    change 0 < angular l - 6 * q
    linarith
  | polar =>
    have hμ : 0 < polarParameter l := lt_of_lt_of_le (by norm_num)
      (polarParameter_ge_two (h (by decide)))
    unfold radialFactor
    dsimp
    positivity

private theorem exteriorFactor_pos {r : ℝ} (hr : 2 < r) : 0 < 1 - 2 / r := by
  rw [sub_pos, div_lt_iff₀ (by linarith : 0 < r), one_mul]
  exact hr

private theorem radialV_eq_factor (s : Species) (l : ℕ) (h : validMode s l)
    {r : ℝ} (hr : 2 < r) :
    radialV s l r = (1 - 2 / r) * (r⁻¹) ^ 2 * radialFactor s l r⁻¹ := by
  have hr₀ : 0 < r := by linarith
  cases s with
  | scalar =>
    simp only [radialV, radialFactor, angular]
    field_simp [hr₀.ne']
  | odd =>
    simp only [radialV, radialFactor, angular]
    field_simp [hr₀.ne']
  | polar =>
    have hμ : 0 < polarParameter l := lt_of_lt_of_le (by norm_num)
      (polarParameter_ge_two (h (by decide)))
    have hd : 0 < polarParameter l * r + 3 := by positivity
    have hd' : 0 < polarParameter l + 3 * r⁻¹ := by positivity
    let μ := polarParameter l
    change 2 * (1 - 2 / r) * (μ ^ 2 * (μ + 1) * r ^ 3 + 3 * μ ^ 2 * r ^ 2 +
        9 * μ * r + 9) / (r ^ 3 * (μ * r + 3) ^ 2) =
      (1 - 2 / r) * (r⁻¹) ^ 2 *
        (2 * (μ ^ 2 * (μ + 1) + 3 * μ ^ 2 * r⁻¹ + 9 * μ * (r⁻¹) ^ 2 +
          9 * (r⁻¹) ^ 3) / (μ + 3 * r⁻¹) ^ 2)
    field_simp [hr₀.ne', hd.ne', hd'.ne']

/-- Each valid mode has a strictly positive potential throughout the exterior. -/
theorem radialV_pos (s : Species) (l : ℕ) (h : validMode s l) {r : ℝ} (hr : 2 < r) :
    0 < radialV s l r := by
  have hr₀ : 0 < r := by linarith
  rw [radialV_eq_factor s l h hr]
  exact mul_pos (mul_pos (exteriorFactor_pos hr) (by positivity))
    (radialFactor_pos s l h (by positivity) (inv_mem_Icc hr).2)

theorem contDiffOn_radialV (s : Species) (l : ℕ) (h : validMode s l) :
    ContDiffOn ℝ ∞ (radialV s l) (Ioi 2) := by
  intro r hr
  have hr₀ : 0 < r := by exact lt_trans (by norm_num) hr
  have hi : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹) r := contDiffAt_id.inv hr₀.ne'
  have hb : ContDiffAt ℝ ∞ (fun x : ℝ => 1 - 2 / x) r :=
    contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr₀.ne')
  have hf : ContDiffAt ℝ ∞ (fun x : ℝ => radialFactor s l x⁻¹) r :=
    (radialFactor_contDiffAt s l h (inv_nonneg.mpr hr₀.le)).comp r hi
  have hc := (hb.mul (hi.pow 2)).mul hf
  exact hc.contDiffWithinAt.congr (fun _ hx => radialV_eq_factor s l h hx)
    (radialV_eq_factor s l h hr)

theorem contDiff_radialV (s : Species) (l : ℕ) (h : validMode s l) :
    ContDiff ℝ ∞ (fun u => radialV s l (radius u)) :=
  (contDiffOn_radialV s l h).comp_contDiff contDiff_radius (fun u => radius_gt u)

theorem continuousOn_radialV (s : Species) (l : ℕ) (h : validMode s l) :
    ContinuousOn (radialV s l) (Ioi 2) :=
  (contDiffOn_radialV s l h).continuousOn

theorem continuous_radialV (s : Species) (l : ℕ) (h : validMode s l) :
    Continuous (fun u => radialV s l (radius u)) :=
  (contDiff_radialV s l h).continuous

theorem radialV_radius_pos (s : Species) (l : ℕ) (h : validMode s l) (u : ℝ) :
    0 < radialV s l (radius u) :=
  radialV_pos s l h (radius_gt u)

/-- The mode-dependent constant is uniform over the exterior. -/
theorem exists_radialV_bound (s : Species) (l : ℕ) (h : validMode s l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > (2 : ℝ),
      radialV s l r ≤ C * ((1 - 2 / r) * (r⁻¹) ^ 2) := by
  have hc : ContinuousOn (radialFactor s l) (Icc (0 : ℝ) (1 / 2)) :=
    fun q hq => (radialFactor_contDiffAt s l h hq.1).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, by norm_num⟩), ?_⟩
  intro r hr
  rw [radialV_eq_factor s l h hr, mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (exteriorFactor_pos hr).le (sq_nonneg _))
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC _ (inv_mem_Icc hr))

private theorem radius_image_univ : radius '' (univ : Set ℝ) = Ioi 2 := by
  ext r
  constructor
  · rintro ⟨u, _, rfl⟩
    exact radius_gt u
  · intro hr
    exact ⟨tortoise r, mem_univ _, radius_tortoise hr⟩

private theorem integrable_exteriorFactor :
    Integrable (fun u : ℝ => (1 - 2 / radius u) * (radius u)⁻¹ ^ 2) := by
  have hi : IntegrableOn (fun r : ℝ => r⁻¹ ^ 2) (Ioi 2) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 2) (by norm_num) (by norm_num)).congr_fun
      (fun r hr => ?_) measurableSet_Ioi
    change r ^ (-((2 : ℕ) : ℝ)) = r⁻¹ ^ 2
    rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow]
  have hc := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun u _ => (hasDerivAt_radius u).hasDerivWithinAt)
    (strictMono_radius.monotone.monotoneOn univ) (fun r : ℝ => r⁻¹ ^ 2)
  rw [radius_image_univ] at hc
  simpa only [smul_eq_mul, integrableOn_univ] using hc.mp hi

/-- The potential is integrable for Lebesgue measure in the tortoise coordinate. -/
theorem integrable_radialV (s : Species) (l : ℕ) (h : validMode s l) :
    Integrable (fun u => radialV s l (radius u)) := by
  obtain ⟨C, hC, hV⟩ := exists_radialV_bound s l h
  refine (integrable_exteriorFactor.const_mul C).mono'
    (continuous_radialV s l h).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_pos (radialV_radius_pos s l h u)]
    exact hV _ (radius_gt u)

theorem tendsto_radialV_atBot (s : Species) (l : ℕ) (h : validMode s l) :
    Tendsto (fun u => radialV s l (radius u)) atBot (𝓝 0) := by
  obtain ⟨C, _, hV⟩ := exists_radialV_bound s l h
  have h₂ : (2 : ℝ) ≠ 0 := by norm_num
  have hi := tendsto_radius_atBot.inv₀ h₂
  have hb : Tendsto (fun u => 1 - 2 / radius u) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div tendsto_radius_atBot h₂ : Tendsto _ _ (𝓝 ((2 : ℝ) / 2)))
  have hc : Tendsto (fun u => C * ((1 - 2 / radius u) * (radius u)⁻¹ ^ 2)) atBot (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (tendsto_const_nhds (x := C)).mul (hb.mul (hi.pow 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun u => (radialV_radius_pos s l h u).le) (fun u => hV _ (radius_gt u))

theorem tendsto_radialV_atTop (s : Species) (l : ℕ) (h : validMode s l) :
    Tendsto (fun u => radialV s l (radius u)) atTop (𝓝 0) := by
  obtain ⟨C, _, hV⟩ := exists_radialV_bound s l h
  have hi : Tendsto (fun u => (radius u)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_radius_atTop
  have hb : Tendsto (fun u => 1 - 2 / radius u) atTop (𝓝 1) := by
    have hd : Tendsto (fun u => 2 / radius u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_radius_atTop
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  have hc : Tendsto (fun u => C * ((1 - 2 / radius u) * (radius u)⁻¹ ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := C)).mul (hb.mul (hi.pow 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun u => (radialV_radius_pos s l h u).le) (fun u => hV _ (radius_gt u))

theorem exists_radialV_tail_bounds (s : Species) (l : ℕ) (h : validMode s l) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u : ℝ, radialV s l (radius u) ≤ 2 * C * Real.exp (u / 2 - 1)) ∧
      (∀ u > (0 : ℝ), radialV s l (radius u) ≤ 4 * C / u ^ 2) := by
  obtain ⟨C, hC, hV⟩ := exists_radialV_bound s l h
  refine ⟨C, hC, ?_, ?_⟩
  · intro u
    have hr := radius_gt u
    have hr₀ : 0 < radius u := by linarith
    have hsq : (1 : ℝ) ≤ radius u ^ 3 := by
      exact one_le_pow₀ (by linarith : 1 ≤ radius u)
    have heq : (1 - 2 / radius u) * (radius u)⁻¹ ^ 2 =
        (radius u - 2) / radius u ^ 3 := by field_simp
    calc
      radialV s l (radius u) ≤ C * ((1 - 2 / radius u) * (radius u)⁻¹ ^ 2) := hV _ hr
      _ ≤ C * (radius u - 2) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (div_le_self (by linarith) hsq) hC
      _ ≤ C * (2 * Real.exp (u / 2 - 1)) :=
        mul_le_mul_of_nonneg_left (radius_sub_two_le_exp u) hC
      _ = 2 * C * Real.exp (u / 2 - 1) := by ring
  · intro u hu
    have hr := radius_gt u
    have hr₀ : 0 < radius u := by linarith
    have hi : (radius u)⁻¹ ≤ 2 / u := calc
      (radius u)⁻¹ ≤ (u / 2)⁻¹ :=
        (inv_le_inv₀ hr₀ (by positivity)).mpr (by linarith [le_two_mul_radius u])
      _ = 2 / u := by field_simp
    have hb : 1 - 2 / radius u ≤ 1 := sub_le_self _ (by positivity)
    calc
      radialV s l (radius u) ≤ C * ((1 - 2 / radius u) * (radius u)⁻¹ ^ 2) := hV _ hr
      _ ≤ C * ((radius u)⁻¹ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hC
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ ≤ C * (2 / u) ^ 2 := by gcongr
      _ = 4 * C / u ^ 2 := by ring

/-- The scalar monopole has total potential mass `1/4` in the tortoise coordinate. -/
theorem integral_radialV_monopole : (∫ u : ℝ, radialV .scalar 0 (radius u)) = 1 / 4 := by
  have hc := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun u _ => (hasDerivAt_radius u).hasDerivWithinAt)
    (strictMono_radius.monotone.monotoneOn univ) (fun r : ℝ => 2 * r ^ (-3 : ℝ))
  rw [radius_image_univ, setIntegral_univ] at hc
  have hf (u : ℝ) : (1 - 2 / radius u) • (2 * radius u ^ (-3 : ℝ)) =
      radialV .scalar 0 (radius u) := by
    simp only [smul_eq_mul, radialV, Nat.cast_zero, zero_mul, zero_div, zero_add]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
    simp only [div_eq_mul_inv]
  simp only [hf] at hc
  rw [← hc, integral_const_mul, integral_Ioi_rpow_of_lt (a := -3) (by norm_num) (by norm_num)]
  rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast]
  norm_num

end QG.Scalar.Barriers
