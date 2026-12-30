import QG.Scalar.BlackHoles.Records.Outgoing.Controls

/-! Smoothness, cutoff values and threshold bounds for the late material shell. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Late MeasureTheory
open scoped Topology ContDiff

private theorem baseBump_glue : baseBump = fun t => expNegInvGlue (1 - t ^ 2) := by
  funext t
  have h : |t| < 1 ↔ 0 < 1 - t ^ 2 := by
    calc
      |t| < 1 ↔ |t| ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ (abs_nonneg t) zero_le_one).symm
      _ ↔ 0 < 1 - t ^ 2 := by rw [sq_abs, one_pow, sub_pos]
  by_cases ht : |t| < 1
  · simp [baseBump, ht, expNegInvGlue, (h.mp ht).not_ge]
  · simp [baseBump, ht, expNegInvGlue, le_of_not_gt (mt h.mpr ht)]

private theorem baseBump_contDiff : ContDiff ℝ ∞ baseBump := by
  rw [baseBump_glue]
  exact expNegInvGlue.contDiff.comp (by fun_prop)

private theorem baseBump_nonneg (t : ℝ) : 0 ≤ baseBump t :=
  baseBump_glue ▸ expNegInvGlue.nonneg _

private theorem baseBump_zero {t : ℝ} (ht : 1 ≤ |t|) : baseBump t = 0 :=
  ite_eq_right (not_lt_of_ge ht)

private theorem baseBump_integrable : Integrable baseBump := by
  apply baseBump_contDiff.continuous.integrable_of_hasCompactSupport
  have hsupport : Function.support baseBump ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    have h : |t| < 1 := lt_of_not_ge fun h => ht (baseBump_zero h)
    exact abs_le.mp h.le
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsupport isClosed_Icc)

theorem baseBump_integral_pos : 0 < ∫ t, baseBump t :=
  integral_pos_of_integrable_nonneg_nonzero baseBump_contDiff.continuous baseBump_integrable
    baseBump_nonneg (show baseBump 0 ≠ 0 by simp [baseBump])

private theorem baseBump_integral_left_zero {u : ℝ} (hu : u ≤ -1) :
    (∫ t in Set.Iic u, baseBump t) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
    baseBump_zero ((show 1 ≤ -t by linarith [Set.mem_Iic.mp ht]).trans (neg_le_abs t))

private theorem baseBump_integral_right_zero {u : ℝ} (hu : 1 ≤ u) :
    (∫ t in Set.Ioi u, baseBump t) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
    baseBump_zero ((hu.trans (Set.mem_Ioi.mp ht).le).trans (le_abs_self t))

variable {b : Radius} (j : Late.Shell b)

theorem Φ_eq_zero {x : ℝ} (hx : x ≤ j.x - j.η) : Φ j x = 0 := by
  have h : (x - j.x) / j.η ≤ -1 := (div_le_iff₀ j.data.1).mpr (by linarith)
  rw [Φ, baseBump_integral_left_zero h, zero_div]

theorem Φ_eq_one {x : ℝ} (hx : j.x + j.η ≤ x) : Φ j x = 1 := by
  have h : 1 ≤ (x - j.x) / j.η := (le_div_iff₀ j.data.1).mpr (by linarith)
  have hsum := integral_add_compl (s := Set.Iic ((x - j.x) / j.η)) measurableSet_Iic
    baseBump_integrable
  rw [Set.compl_Iic, baseBump_integral_right_zero h, add_zero] at hsum
  rw [Φ, hsum, div_self baseBump_integral_pos.ne']

theorem Φ_mem (x : ℝ) : Φ j x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold Φ
  exact ⟨div_nonneg (setIntegral_nonneg measurableSet_Iic (fun t _ => baseBump_nonneg t))
      baseBump_integral_pos.le,
    (div_le_one baseBump_integral_pos).mpr
      (setIntegral_le_integral baseBump_integrable (ae_of_all _ baseBump_nonneg))⟩

/-- Differentiation gives the shell bump divided by its integral and by the shell width. -/
theorem Φ_hasDerivAt (x : ℝ) :
    HasDerivAt (Φ j) (baseBump ((x - j.x) / j.η) / (j.η * ∫ t, baseBump t)) x := by
  have heq : Φ j =
      fun x => (∫ t in (-1 : ℝ)..((x - j.x) / j.η), baseBump t) / (∫ t, baseBump t) := by
    funext x
    rw [Φ, ← intervalIntegral.integral_Iic_sub_Iic baseBump_integrable.integrableOn
      baseBump_integrable.integrableOn, baseBump_integral_left_zero le_rfl, sub_zero]
  have hc := baseBump_contDiff.continuous
  have hprimitive := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (-1) ((x - j.x) / j.η))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have harg : HasDerivAt (fun u : ℝ => (u - j.x) / j.η) (1 / j.η) x :=
    ((hasDerivAt_id x).sub_const _).div_const _
  rw [heq]
  convert ((hprimitive.comp x harg).div_const (∫ t, baseBump t)) using 1
  · rfl
  · ring

theorem Φ_deriv (x : ℝ) : deriv (Φ j) x =
    baseBump ((x - j.x) / j.η) / (j.η * ∫ t, baseBump t) :=
  (Φ_hasDerivAt j x).deriv

theorem Φ_contDiff : ContDiff ℝ ∞ (Φ j) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (Φ_hasDerivAt j x).differentiableAt, ?_⟩
  rw [funext (Φ_deriv j)]
  exact (baseBump_contDiff.comp (by fun_prop)).div_const _

private theorem shell_left_pos : 0 < j.x - j.η := by
  linarith [j.data.2.1, j.data.2.2.1.1]

private theorem shell_right_pos : 0 < j.x + j.η := by
  linarith [shell_left_pos j, j.data.1]

private theorem threshold_sup_bounds :
    sSup ((fun x => Φ j x / x) '' Set.Ioi (0 : ℝ)) ∈
      Set.Icc (1 / (j.x + j.η)) (1 / (j.x - j.η)) := by
  let S := (fun x => Φ j x / x) '' Set.Ioi (0 : ℝ)
  have hupper : ∀ y ∈ S, y ≤ 1 / (j.x - j.η) := by
    rintro y ⟨x, hx, rfl⟩
    change Φ j x / x ≤ _
    have hxpos : 0 < x := hx
    by_cases h : x ≤ j.x - j.η
    · rw [Φ_eq_zero j h, zero_div]
      exact one_div_nonneg.mpr (shell_left_pos j).le
    · exact (div_le_div_of_nonneg_right (Φ_mem j x).2 hxpos.le).trans
        (one_div_le_one_div_of_le (shell_left_pos j) (le_of_not_ge h))
  have hmem : 1 / (j.x + j.η) ∈ S :=
    ⟨j.x + j.η, shell_right_pos j, by simp only [Φ_eq_one j le_rfl]⟩
  exact ⟨le_csSup ⟨_, hupper⟩ hmem, csSup_le ⟨_, hmem⟩ hupper⟩

theorem threshold_bounds :
    (j.x - j.η) * j.floor / 2 ≤ threshold j ∧
      threshold j ≤ (j.x + j.η) * j.floor / 2 := by
  let K := sSup ((fun x => Φ j x / x) '' Set.Ioi (0 : ℝ))
  have hK := threshold_sup_bounds j
  have hk : 0 < K := (one_div_pos.mpr (shell_right_pos j)).trans_le hK.1
  have hden : 0 < 2 * K := by positivity
  have hlo := (le_div_iff₀ (shell_left_pos j)).mp hK.2
  have hhi := (div_le_iff₀ (shell_right_pos j)).mp hK.1
  change _ ≤ j.floor / (2 * K) ∧ j.floor / (2 * K) ≤ _
  exact ⟨(le_div_iff₀ hden).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlo j.positive.le]),
    (div_le_iff₀ hden).mpr (by nlinarith [mul_le_mul_of_nonneg_left hhi j.positive.le])⟩

theorem threshold_pos : 0 < threshold j :=
  (div_pos (mul_pos (shell_left_pos j) j.positive) (by norm_num)).trans_le (threshold_bounds j).1

end QG.Scalar.Records
