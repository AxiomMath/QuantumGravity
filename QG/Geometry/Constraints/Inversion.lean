import QG.Geometry.Constraints.Decay
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Analytic inversion in Banach spaces, applied to the reciprocal and
positive square root of a spatial field near the constant one. -/

noncomputable section
open Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

theorem analytic_inverse {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace U] [CompleteSpace V]
    {f : U → V} {a : U} {A : U ≃L[ℝ] V} (ha : AnalyticAt ℝ f a)
    (hd : HasFDerivAt f (A : U →L[ℝ] V) a) :
    ∃ g : V → U, AnalyticAt ℝ g (f a) ∧ g (f a) = a ∧
      HasFDerivAt g (A.symm : V →L[ℝ] U) (f a) ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  have hc : ContDiffAt ℝ ω f a := ha.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hd hn
  exact ⟨hc.localInverse hd hn, (hc.to_localInverse hd hn).analyticAt,
    hc.localInverse_apply_image hd hn, hs.to_localInverse.hasFDerivAt,
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

theorem eventually_positive {E : Type*} [TopologicalSpace E] {y : E}
    {F : E → BoundedField} (hc : ContinuousAt F y) (h : F y = 1) :
    ∀ᶠ z in 𝓝 y, ∀ x, 0 < F z x := by
  have he : Tendsto F (𝓝 y) (𝓝 1) := h ▸ hc.tendsto
  filter_upwards [he.eventually (Metric.ball_mem_nhds _ one_pos)] with z hz x
  rw [dist_eq_norm] at hz
  have hx := lt_of_le_of_lt ((F z - 1).norm_coe_le_norm x) hz
  change ‖F z x - 1‖ < 1 at hx
  rw [Real.norm_eq_abs, abs_lt] at hx
  linarith

/-- Local analytic square root on real bounded continuous fields. -/
theorem sqrt_BCF :
    ∃ S : BoundedField → BoundedField, AnalyticAt ℝ S 1 ∧
      ∀ᶠ f in 𝓝 (1 : BoundedField), ∀ x, Real.sqrt (f x) = S f x := by
  let P := fun f : BoundedField => (1/2 : ℝ) • (f * f)
  have ha : AnalyticAt ℝ P 1 := analyticAt_const.fun_smul (analyticAt_id.fun_mul analyticAt_id)
  let I := ContinuousLinearEquiv.refl ℝ BoundedField
  have hd : HasFDerivAt P (I : BoundedField →L[ℝ] BoundedField) 1 := by
    have he := hasFDerivAt_id (𝕜 := ℝ) (1 : BoundedField)
    convert! (he.fun_mul he).const_smul (1/2 : ℝ) using 1
    ext v x
    change v x = (1/2 : ℝ) * (1 * v x + 1 * v x)
    ring
  obtain ⟨G, hG, h1, _, _, hr⟩ := analytic_inverse ha hd
  let L := fun f : BoundedField => (1/2 : ℝ) • f
  have hl : AnalyticAt ℝ L 1 := analyticAt_const.fun_smul analyticAt_id
  have he : L 1 = P 1 := by simp [L, P]
  rw [← he] at hG h1 hr
  have hS := hG.comp hl
  refine ⟨_, hS, ?_⟩
  filter_upwards [hl.continuousAt.tendsto.eventually hr, eventually_positive hS.continuousAt h1]
    with f hf hp x
  have hx := congrArg (fun u : BoundedField => u x) hf
  simp only [P, L, BoundedContinuousFunction.smul_apply, smul_eq_mul,
    BoundedContinuousFunction.mul_apply] at hx
  have hs : f x = ((G ∘ L) f x) ^ 2 := by
    simp only [Function.comp_apply, L, pow_two]
    linarith
  rw [hs, Real.sqrt_sq (hp x).le]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Function3}

theorem Decay.near_one (hf : Decay 0 f) (h : ∀ x, f 0 x = 1) :
    ∃ F : E → BoundedField, AnalyticAt ℝ F 0 ∧ F 0 = 1 ∧
      ∀ᶠ y in 𝓝 (0 : E), ∀ x, f y x = F y x := by
  obtain ⟨F, ha, hF⟩ := hf
  simp only [weight_zero, one_mul] at hF
  refine ⟨F, ha, ?_, hF⟩
  ext x
  exact (hF.self_of_nhds x).symm.trans (h x)

theorem Decay.positive (hf : Decay 0 f) (h : ∀ x, f 0 x = 1) :
    ∀ᶠ y in 𝓝 (0 : E), ∀ x, 0 < f y x := by
  obtain ⟨F, ha, he, hF⟩ := hf.near_one h
  filter_upwards [hF, eventually_positive ha.continuousAt he] with y hy hp x
  rw [hy]
  exact hp x

theorem Decay.inv (hf : Decay 0 f) (h : ∀ x, f 0 x = 1) :
    Decay 0 (fun y x => (f y x)⁻¹) := by
  obtain ⟨F, ha, he, hF⟩ := hf.near_one h
  have hu : IsUnit (F 0) := by rw [he]; exact isUnit_one
  have hi : AnalyticAt ℝ Ring.inverse (F 0) := analyticAt_inverse hu.unit
  refine ⟨_, hi.comp ha, ?_⟩
  filter_upwards [hF, ha.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hu)] with y hy hu' x
  have hx := congrArg (fun u : BoundedField => u x) (Ring.mul_inverse_cancel (F y) hu')
  rw [weight_zero, one_mul, hy]
  exact inv_eq_of_mul_eq_one_right hx

theorem Decay.sqrt (hf : Decay 0 f) (h : ∀ x, f 0 x = 1) :
    Decay 0 (fun y x => Real.sqrt (f y x)) := by
  obtain ⟨F, ha, he, hF⟩ := hf.near_one h
  obtain ⟨S, hs, hS⟩ := sqrt_BCF
  rw [← he] at hs hS
  refine ⟨_, hs.comp ha, ?_⟩
  filter_upwards [hF, ha.continuousAt.tendsto.eventually hS] with y hy hsy x
  rw [weight_zero, one_mul, hy, hsy]
  rfl

end QG.Geometry
