import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A Cauchy bound for the full multilinear norm, with a fixed radius loss at each order. -/

noncomputable section
open Set Metric Complex

namespace QG.Scalar.Geometry.NativeCountJets

variable {D E P : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem cauchy_deriv_le {g : ℂ → E} (hg : Differentiable ℂ g)
    {d M : ℝ} (hd : 0 < d) (hM : ∀ z, ‖z‖ = d → ‖g z‖ ≤ M) :
    ‖deriv g 0‖ ≤ M / d := by
  have h := hg.differentiableOn.deriv_eq_smul_circleIntegral (c := 0) hd
  have hq : deriv g 0 = (2 * (Real.pi : ℂ) * I)⁻¹ •
      ∮ z in C(0, d), (1 / (z - 0) ^ 2) • g z := by
    rw [h, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  rw [hq]
  calc
    _ ≤ d * (M / d ^ 2) := by
      apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hd.le
      intro z hz
      rw [mem_sphere, dist_zero_right] at hz
      rw [sub_zero, norm_smul, norm_div, norm_one, norm_pow, hz, one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hM z hz) (sq_nonneg _)
    _ = M / d := by field_simp

/-- One-variable Cauchy on every complex unit direction bounds the whole operator norm. -/
private theorem cauchy_fderiv_le {g : D → E} (hg : Differentiable ℂ g)
    (x : D) {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M)
    (hG : ∀ z, ‖z - x‖ ≤ d → ‖g z‖ ≤ M) : ‖fderiv ℂ g x‖ ≤ M / d := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let ℓ : ℂ → D := fun t => x + t • v
  have hℓ (t : ℂ) : HasDerivAt ℓ v t := by
    simpa only [ℓ, one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  have hdv : deriv (g ∘ ℓ) 0 = fderiv ℂ g x v := by
    have hD := (hg (ℓ 0)).hasFDerivAt.comp_hasDerivAt 0 (hℓ 0)
    simpa only [ℓ, zero_smul, add_zero] using hD.deriv
  rw [← hdv]
  refine cauchy_deriv_le (hg.comp fun t => (hℓ t).differentiableAt) hd fun z hz => ?_
  refine hG _ ?_
  simp [ℓ, norm_smul, hv, hz]

/-- If the radius of the original ball contains k steps of length d, the kth
Fréchet derivative has norm at most the uniform ball bound times d⁻ᵏ. -/
theorem cauchy_iteratedFDeriv_le {g : D → E} (hg : AnalyticOnNhd ℂ g univ)
    {d M R : ℝ} (hd : 0 < d) (hM : 0 ≤ M) (p : D)
    (hG : ∀ z, ‖z - p‖ ≤ R → ‖g z‖ ≤ M) (k : ℕ) (x : D)
    (hx : ‖x - p‖ + k * d ≤ R) :
    ‖iteratedFDeriv ℂ k g x‖ ≤ M / d ^ k := by
  induction k generalizing x with
  | zero =>
    simpa only [pow_zero, div_one, norm_iteratedFDeriv_zero] using
      hG x (by simpa using hx)
  | succ k ih =>
    rw [← norm_fderiv_iteratedFDeriv]
    have hc : Differentiable ℂ (iteratedFDeriv ℂ k g) :=
      fun z => (hg.iteratedFDeriv k z trivial).differentiableAt
    refine (cauchy_fderiv_le hc x (M := M / d ^ k) hd (div_nonneg hM (by positivity)) (fun z hz => ?_)).trans_eq ?_
    · apply ih
      have ht : ‖z - p‖ ≤ ‖z - x‖ + ‖x - p‖ := by
        rw [← sub_add_sub_cancel z x p]
        exact norm_add_le _ _
      exact (by
        push_cast at hx
        linarith : ‖z - p‖ + k * d ≤ R)
    · rw [pow_succ, div_div]

variable [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [CompleteSpace E] in
/-- Restriction to a real parameter map of norm at most one preserves the bound. -/
theorem real_iteratedFDeriv_norm_le {g : D → E} (hg : AnalyticOnNhd ℂ g univ)
    (ι : P →L[ℝ] D) (hι : ∀ v, ‖ι v‖ ≤ ‖v‖) (k : ℕ) (p : P) :
    ‖iteratedFDeriv ℝ k (g ∘ ι) p‖ ≤ ‖iteratedFDeriv ℂ k g (ι p)‖ := by
  have hC : ContDiff ℂ k g := hg.contDiff
  rw [ι.iteratedFDeriv_comp_right (hC.restrict_scalars (𝕜 := ℝ)) p le_rfl]
  have hRes := hC.contDiffAt (x := ι p) |>.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  rw [← hRes]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  change ‖iteratedFDeriv ℂ k g (ι p) (fun i => ι (v i))‖ ≤ _
  exact ((iteratedFDeriv ℂ k g (ι p)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hι (v i)))
      (norm_nonneg _))

end QG.Scalar.Geometry.NativeCountJets
