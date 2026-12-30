import QG.Scalar.Dynamics.Einstein.MovingFrames.Composition
import QG.Scalar.Dynamics.Einstein.MovingFrames.PhaseSecond

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An expansion at zero uniquely determines both coefficients. -/
theorem ResponseExpansion.unique {F : ℝ → E} {d₁ y₁ d₂ y₂ : E}
    (h₁ : ResponseExpansion F d₁ y₁) (h₂ : ResponseExpansion F d₂ y₂) :
    d₁ = d₂ ∧ y₁ = y₂ := by
  unfold ResponseExpansion at h₁ h₂
  have hTime : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hDiff : Tendsto (fun _ : ℝ => d₂ - d₁) (𝓝[≠] 0) (𝓝 0) := by
    have hScaled := hTime.smul (h₁.sub h₂)
    rw [zero_smul] at hScaled
    apply hScaled.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : t ≠ 0 := ht
    have hCancel : (t * (t ^ 2)⁻¹) * t = 1 := by field_simp
    rw [← smul_sub, smul_smul, sub_sub_sub_cancel_left, ← smul_sub, smul_smul, hCancel, one_smul]
  have hd : d₁ = d₂ :=
    (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hDiff)).symm
  subst d₂
  exact ⟨rfl, smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (tendsto_nhds_unique h₁ h₂)⟩

/-- Adding two expansions adds their coefficients. -/
theorem ResponseExpansion.add {F G : ℝ → E} {d₁ y₁ d₂ y₂ : E}
    (hF : ResponseExpansion F d₁ y₁) (hG : ResponseExpansion G d₂ y₂) :
    ResponseExpansion (fun t => F t + G t) (d₁ + d₂) (y₁ + y₂) := by
  unfold ResponseExpansion at hF hG ⊢
  rw [smul_add]
  apply (Tendsto.add hF hG).congr
  intro t
  simp only [smul_add, smul_sub]
  abel

/-- Subtracting two expansions subtracts their coefficients. -/
theorem ResponseExpansion.sub {F G : ℝ → E} {d₁ y₁ d₂ y₂ : E}
    (hF : ResponseExpansion F d₁ y₁) (hG : ResponseExpansion G d₂ y₂) :
    ResponseExpansion (fun t => F t - G t) (d₁ - d₂) (y₁ - y₂) := by
  unfold ResponseExpansion at hF hG ⊢
  rw [smul_sub]
  apply (Tendsto.sub hF hG).congr
  intro t
  simp only [smul_sub]
  abel

/-- Functions agreeing near zero share an expansion there. -/
theorem ResponseExpansion.congr {F G : ℝ → E} {d y : E}
    (hF : ResponseExpansion F d y) (hEq : F =ᶠ[𝓝 0] G) :
    ResponseExpansion G d y := by
  have hAtZero := hEq.eq_of_nhds
  unfold ResponseExpansion at hF ⊢
  apply hF.congr'
  filter_upwards [hEq.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht, hAtZero]

/-- Multiplying a fixed vector by a scalar expansion multiplies both
coefficients by that vector. -/
theorem ResponseExpansion.smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℝ → ℂ} {d y : ℂ} (h : ResponseExpansion f d y) (v : V) :
    ResponseExpansion (fun t => f t • v) (d • v) (y • v) := by
  let L : ℂ →L[ℝ] V := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  change ResponseExpansion (fun t => L (f t)) (L d) (L y)
  unfold ResponseExpansion at h ⊢
  simpa only [Function.comp_def, map_sub, map_smul] using (L.continuous.tendsto _).comp h

private theorem response_expansion_of_contDiffAt {F : ℝ → E} {b : ℝ}
    (hF : ContDiffAt ℝ 2 F b) :
    ResponseExpansion (fun t => F (b + t)) (deriv F b) (iteratedDeriv 2 F b) := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hF.eventually (by simp))
  have hb : b ∈ Metric.ball b r := Metric.mem_ball_self hr
  have hOn : ContDiffOn ℝ 2 F (Metric.ball b r) := by
    intro x hx
    have hx' : ContDiffAt ℝ 2 F x := hBall hx
    exact hx'.contDiffWithinAt
  have hUD : UniqueDiffOn ℝ (Metric.ball b r) := Metric.isOpen_ball.uniqueDiffOn
  have hFirst : iteratedDerivWithin 1 F (Metric.ball b r) b = deriv F b := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUD (hF.of_le (by norm_num)) hb,
      iteratedDeriv_one]
  have hSecond := iteratedDerivWithin_eq_iteratedDeriv hUD hF hb
  let A := (1 / 2 : ℝ) • iteratedDeriv 2 F b
  have hPolynomial (x : ℝ) : taylorWithinEval F 2 (Metric.ball b r) b x =
      F b + (x - b) • deriv F b + (x - b) ^ 2 • A := by
    rw [taylorWithinEval_succ F 1, taylorWithinEval_succ F 0, taylor_within_zero_eval,
      hFirst, hSecond]
    dsimp only [A]
    norm_num [smul_smul, mul_comm]
  have hTaylor := taylor_tendsto (convex_ball b r) hb hOn
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds b hr)] at hTaylor
  have hAdd : Continuous (fun t : ℝ => b + t) := by fun_prop
  have hShift : Tendsto (fun t : ℝ => b + t) (𝓝[≠] 0) (𝓝 b) := by
    simpa only [add_zero] using
      (hAdd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hError : Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ • (F (b + t) - (F b + t • deriv F b + (t ^ 2) • A)))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def, hPolynomial, add_sub_cancel_left] using hTaylor.comp hShift
  unfold ResponseExpansion
  have hLimit := hError.add (tendsto_const_nhds (x := A))
  rw [zero_add] at hLimit
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : t ≠ 0 := ht
  rw [← sub_sub, ← sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ht₀),
    one_smul, sub_add_cancel]
  simp only [add_zero]

/-- The phase response has the quadratic expansion at each base point
where its real phase is twice continuously differentiable. -/
theorem response_cis_expansion {p : ℝ → ℝ} {b : ℝ} (h : ContDiffAt ℝ 2 p b) :
    ResponseExpansion (fun t => cis (p (b + t)))
      (deriv (fun t => cis (p t)) b) (iteratedDeriv 2 (fun t => cis (p t)) b) := by
  have hCis : ContDiff ℝ 2 cis := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hPhase : ContDiffAt ℝ 2 (fun t => cis (p t)) b := ContDiffAt.comp (f := p) (g := cis) b hCis.contDiffAt h
  exact response_expansion_of_contDiffAt (F := fun t => cis (p t)) (b := b) hPhase

end QG.Scalar.Fields
