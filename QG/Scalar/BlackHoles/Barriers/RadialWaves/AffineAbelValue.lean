import QG.Scalar.BlackHoles.Barriers.RadialWaves.AffineAbelLog
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

/-! Abel logarithm with a single exponentially decaying reference.
It separates the free high-frequency singularity from the finite band. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Barriers

private def affineAbelReference (ε k : ℝ) : ℝ :=
  (Real.exp (-ε*k)-Real.exp (-k))/k

private theorem affineAbelReference_integrable {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (affineAbelReference ε) (Ioi 0) := by
  let c := min ε 1
  have hc : 0 < c := lt_min hε one_pos
  have hm : Measurable (affineAbelReference ε) := by unfold affineAbelReference; fun_prop
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mul_const |ε-1|).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with k hk
  have hk₀ : 0 < k := hk
  let f (t : ℝ) := Real.exp (-t*k)
  have hd (t : ℝ) : HasDerivAt f ((-k)*f t) t := by
    convert (((hasDerivAt_id' t).neg).mul_const k).exp using 1
    simp [f, Pi.neg_apply, mul_comm]
  have hb (t : ℝ) (ht : t ∈ Icc c (max ε 1)) : ‖deriv f t‖ ≤ k*Real.exp (-c*k) := by
    rw [(hd t).deriv,norm_mul,Real.norm_eq_abs,abs_neg,abs_of_pos hk₀,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ht.1) hk₀.le)) hk₀.le
  have hdiff := (convex_Icc c (max ε 1)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) hb
    (show (1:ℝ) ∈ Icc c (max ε 1) from ⟨min_le_right _ _,le_max_right _ _⟩)
    (show ε ∈ Icc c (max ε 1) from ⟨min_le_left _ _,le_max_left _ _⟩)
  rw [affineAbelReference,norm_div,Real.norm_of_nonneg hk₀.le]
  apply (div_le_iff₀ hk₀).mpr
  have h1 : f 1 = Real.exp (-k) := by simp [f]
  rw [← h1]
  change ‖f ε-f 1‖ ≤ (Real.exp (-c*k)*|ε-1|)*k
  refine hdiff.trans_eq ?_
  rw [Real.norm_eq_abs]
  ring

private theorem affineAbelReference_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ k in Ioi (0:ℝ), affineAbelReference ε k) = -Real.log ε := by
  let f (x : ℝ) := Real.exp (-x)
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)) := by
    have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
      hc.continuousAt.continuousWithinAt.tendsto
    simpa only [f,neg_zero,Real.exp_zero] using ht
  have hTop : Tendsto f atTop (𝓝 (0:ℝ)) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have heq (k : ℝ) : k⁻¹ • (f (ε*k)-f (1*k)) = affineAbelReference ε k := by
    simp only [f,one_mul,smul_eq_mul,affineAbelReference,neg_mul,div_eq_mul_inv]
    ring
  have h := Frullani.integral_Ioi_eq (a := ε) (b := 1)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) hε one_pos h₀ hTop
    ((affineAbelReference_integrable hε).congr (.of_forall fun k => (heq k).symm))
  simpa only [heq,sub_zero,smul_eq_mul,mul_one,one_div,Real.log_inv] using h

/-- Abel-regularized cosine spectrum with an exponential reference
fixed independently of the Abel regulator. -/
def affineAbelValueDensity (ε s k : ℝ) : ℝ :=
  (Real.exp (-ε*k)*Real.cos (s*k)-Real.exp (-k))/k

theorem affineAbelValueDensity_integrable {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    IntegrableOn (affineAbelValueDensity ε s) (Ioi 0) := by
  have h (k : ℝ) : affineAbelLogDensity ε s k + affineAbelReference ε k =
      affineAbelValueDensity ε s k := by
    unfold affineAbelLogDensity affineAbelReference affineAbelValueDensity
    ring
  exact ((affineAbelLogDensity_integrable hε s).add (affineAbelReference_integrable hε)).congr
    (.of_forall h)

theorem affineAbelValue_integral {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (∫ k in Ioi (0:ℝ), affineAbelValueDensity ε s k) = -Real.log (ε^2+s^2)/2 := by
  have h (k : ℝ) : affineAbelValueDensity ε s k =
      affineAbelLogDensity ε s k + affineAbelReference ε k := by
    unfold affineAbelLogDensity affineAbelReference affineAbelValueDensity
    ring
  simp_rw [h]
  rw [integral_add (affineAbelLogDensity_integrable hε s) (affineAbelReference_integrable hε),
    affineAbelLog_integral hε,affineAbelReference_integral hε,Real.log_pow]
  ring

/-- The direct null logarithm is the actual Abel boundary value at
every nonzero separation. -/
theorem affineAbelValue_tendsto {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun ε => ∫ k in Ioi (0:ℝ), affineAbelValueDensity ε s k)
      (𝓝[>] (0:ℝ)) (𝓝 (-Real.log |s|)) := by
  have hq : ContinuousAt (fun ε : ℝ => ε^2+s^2) 0 := by fun_prop
  have hlog := (Real.continuousAt_log (x := (0:ℝ)^2+s^2) (by simp [hs])).comp_of_eq hq rfl
  have h : Tendsto (fun ε : ℝ => -Real.log (ε^2+s^2)/2)
      (𝓝[>] (0:ℝ)) (𝓝 (-Real.log ((0:ℝ)^2+s^2)/2)) :=
    (hlog.neg.div_const 2).continuousWithinAt.tendsto
  have hl : -Real.log ((0:ℝ)^2+s^2)/2 = -Real.log |s| := by
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.log_pow,
      Nat.cast_ofNat,Real.log_abs]
    ring
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε)] with ε hε
  exact (affineAbelValue_integral hε s).symm

/-- The fixed reference with the Abel regulator applied to the entire
difference. This convention cancels against a regulated crossed phase. -/
def affineAbelSubtractedDensity (ε s k : ℝ) : ℝ :=
  Real.exp (-ε*k)*(Real.cos (s*k)-Real.exp (-k))/k

private theorem affineAbelSubtractedDensity_eq (ε s k : ℝ) :
    affineAbelSubtractedDensity ε s k =
      affineAbelValueDensity ε s k - affineAbelReference (1+ε) k := by
  unfold affineAbelSubtractedDensity affineAbelValueDensity affineAbelReference
  rw [show -(1+ε)*k = -ε*k + -k by ring,Real.exp_add]
  ring

theorem affineAbelSubtractedDensity_integrable {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    IntegrableOn (affineAbelSubtractedDensity ε s) (Ioi 0) :=
  ((affineAbelValueDensity_integrable hε s).sub
    (affineAbelReference_integrable (by positivity : 0 < 1+ε))).congr
    (.of_forall fun k => (affineAbelSubtractedDensity_eq ε s k).symm)

theorem affineAbelSubtractedValue_tendsto {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun ε => ∫ k in Ioi (0:ℝ), affineAbelSubtractedDensity ε s k)
      (𝓝[>] (0:ℝ)) (𝓝 (-Real.log |s|)) := by
  have hc : ContinuousAt (fun ε : ℝ => -Real.log (1+ε)) 0 := by
    have h : ContinuousAt (fun ε : ℝ => 1+ε) 0 := by fun_prop
    exact ((Real.continuousAt_log (x := (1:ℝ)+0) (by norm_num)).comp_of_eq h rfl).neg
  have hz : Tendsto (fun ε : ℝ => -Real.log (1+ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero,Real.log_one,neg_zero] using
      (hc.continuousWithinAt (s := Ioi (0:ℝ))).tendsto
  have h := (affineAbelValue_tendsto hs).sub hz
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)] with ε hε
  have h₁ : 0 < 1+ε := add_pos one_pos hε
  simp_rw [affineAbelSubtractedDensity_eq]
  rw [integral_sub (affineAbelValueDensity_integrable hε s)
    (affineAbelReference_integrable h₁),
    affineAbelReference_integral h₁]

end QG.Scalar.Barriers
