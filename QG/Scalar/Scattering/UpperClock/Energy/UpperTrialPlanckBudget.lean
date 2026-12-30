import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStageBudgets
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSaturatedShell
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledGramStage

/-! Uniform cone budgets and the saturation margin at the controlled fit. -/

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion
open private stageHeight_div_le stageHeight_exp_le
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStageBudgets
open private trialOrderedBias_range from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMass

/-- After the raw budget is set at m³/230400, the three cone tests
are paid on the actual slow reserve schedule, uniformly for a ≤ 1. -/
theorem trialPlanckBudgets {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hslow : ∀ᶠ j in atTop, b j ≤ j) :
    ∀ᶠ j in atTop, 5 ≤ j ∧ ∀ a ∈ Icc (0:ℝ) 1,
      TrialOrderedStageBudgets (7/18432) a (2/230400) (b j) j := by
  have hn : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun j : ℕ => (512:ℝ) / j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hsqrt : Tendsto (fun j : ℕ => 4 / Real.sqrt (b j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (hn.comp hb))
  filter_upwards [eventually_ge_atTop 5, hslow, hb.eventually_ge_atTop 1,
    hdiv.eventually_le_const (by norm_num : (0:ℝ) < 7/18432/280),
    hsqrt.eventually_le_const (by norm_num : (0:ℝ) < 7/18432/256)] with j hj hbj hb₁ he hs
  refine ⟨hj,fun a ha => trialOrderedStageBudgets_of_bounds (by norm_num) le_rfl ha
    (by norm_num) hj ?_ ((stageHeight_div_le hb₁).trans hs)⟩
  exact (stageHeight_exp_le (B := 0) (by simpa using hbj) (by omega)).trans he

variable {c : Constants} {x : Realized c} {F : Profiles}
    {a C₀ b₀ b ℓ : ℝ} {ha : 0 < a} {j : ℕ} {hj : 3 ≤ j}
    {hb : 0 < b} {hbj : b ≤ (j:ℝ)^18} {hℓ : 0 < ℓ} {ps : List TrialRealTaylorTerm}
    {S : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) hj hb hbj hℓ ps}

/-- Transfer the local cone inequality through the selected saturation.
The derivative estimate retains the relative error even at zero mass. -/
theorem trialPlanckSaturation (hS : S.controls) {t D : ℝ}
    (ht : |t| ≤ b₀*a^3) (hD : 0 ≤ D) (hlower : -D ≤ t) :
    let M := (1 - 3 * Real.exp (-(j:ℝ))) * S.saturation.eval t
    (-(1 - Real.exp (-(j:ℝ)))) * D ≤ M ∧ |M| ≤ 2 * (b₀*a^3) := by
  intro M
  have hb' := trialOrderedBias_range j hj
  have hsmall : Real.exp (-8*(j:ℝ)^4) * b₀ * a^3 ≤ Real.exp (-(j:ℝ)) := by
    rw [mul_assoc]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hS.1.1).trans (Real.exp_le_exp.mpr ?_)
    have hj₁ : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hj₄ : (j:ℝ) ≤ (j:ℝ)^4 := le_self_pow₀ hj₁ (by decide)
    linarith
  obtain ⟨B,hB,hSat,_⟩ := hS.2.2.2
  refine ⟨trialSaturation_cone S.saturation ((abs_nonneg t).trans ht) (Real.exp_pos _).le
    (sub_nonneg.mp hb'.1) hD hlower S.saturation_zero ?_ (abs_le.mp ht),?_⟩
  · intro u hu
    have h := (S.saturation_jets 1 (by omega) u hu).trans hsmall
    rwa [iteratedDeriv_one, iteratedDeriv_one, deriv_id, (S.saturation.hasDerivAt u).deriv] at h
  · rw [abs_mul,abs_of_nonneg hb'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb'.2).trans (hSat t (abs_le.mp (ht.trans hB)))

/-- The smoothed measured length and the converted bias fit the actual
slack interval. The same choice supplies the zeroth jet of the gate. -/
theorem trialPlanckSlack (hS : S.controls) (hC : 0 < C₀)
    {M : ℝ} (hM : |M| ≤ 2 * (b₀*a^3)) {z : ℝ × ℝ × ℝ}
    (hz : 0 ≤ z.2.1) (hz' : z.2.1 ≤ z.1) :
    let h := max 4 (Real.log (2+b))
    let t := c.mass⁻¹ ^ 3 * M + trialOrderedLengthSymbol a h z
    S.slack.eval t ∈ Icc (0:ℝ) 1 ∧
      |S.slack.eval t - Real.smoothTransition (h*t/a^3-1)| ≤ trialOrderedStageAccuracy j := by
  intro h t
  have hh : 1 ≤ h := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hdiv := div_le_self ha.le (one_le_pow₀ hh (n := 2))
  have hLen : |trialOrderedLengthSymbol a h z| ≤ (16*a)^2*(33*a) := by
    refine (trialOrderedLengthSymbol_bound ha hz hz').trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith)
      (by positivity) (sq_nonneg _)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have ht : |t| ≤ C₀ := by
    have hu : 0 ≤ c.mass⁻¹ ^ 3 := by positivity
    refine (abs_add_le _ _).trans ((add_le_add ?_ hLen).trans (hS.2.1 hC))
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hM hu
  refine ⟨hS.2.2.1 t (abs_le.mp ht),?_⟩
  have h₀ := S.slack_jets 0 (Nat.zero_le j) t (abs_le.mp ht)
  rw [iteratedDeriv_zero,iteratedDeriv_zero] at h₀
  exact h₀

end QG.Scalar.Scattering
