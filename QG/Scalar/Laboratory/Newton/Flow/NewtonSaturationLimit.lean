import QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonSaturationJets

/-! The selected saturation has the same first variation limit as its argument. -/

noncomputable section

open Filter
open scoped Topology Polynomial

namespace QG.Scalar.Laboratory

open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

theorem NewtonFirstLimit.saturation {u : ℕ → ↥freeSpace} {f : ℕ → ↥freeSpace → ℝ}
    {y S : ℝ} {g : ↥freeSpace} (h : NewtonFirstLimit u f y g)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (p : ℕ → ℝ[X]) (hp : ∀ n, ∀ i ≤ j n, ∀ x ∈ Set.Icc (-S) S,
      |iteratedDeriv i (p n).eval x - iteratedDeriv i id x| ≤ Real.exp (-8 * (j n : ℝ)^4) * S)
    (hS : ∀ᶠ n in atTop, |f n (u n)| ≤ S) :
    NewtonFirstLimit u (fun n => (p n).eval ∘ f n) y g := by
  have hsat : Tendsto (fun n => Real.exp (-8*(j n : ℝ)^4) * S) atTop (𝓝 0) := by
    have hPow := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp hj)).const_mul_atTop (by norm_num : 0 < (8 : ℝ))
    simpa only [Function.comp_def,neg_mul,zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPow)).mul_const S
  have err := (hS.and (hj.eventually_ge_atTop 1)).mono fun n hn =>
    newton_saturation_identity_error hn.2 (hp n) (abs_le.mp hn.1)
  have hv : Tendsto (fun n => (p n).eval (f n (u n)) - f n (u n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (err.mono fun _ e => e.1) hsat
  have hd : Tendsto (fun n => deriv (p n).eval (f n (u n))) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (err.mono fun _ e => e.2) hsat
  have value : Tendsto (fun n => (p n).eval (f n (u n))) atTop (𝓝 y) := by
    simpa only [Pi.add_def,sub_add_cancel,zero_add] using hv.add h.value
  have smooth (n : ℕ) : Differentiable ℝ (p n).eval := by
    have hp' : ContDiff ℝ 1 (p n).eval := by simpa using (p n).contDiff_aeval (𝕜 := ℝ) 1
    exact hp'.differentiable (by norm_num)
  simpa only [one_smul] using h.comp (p := fun n => (p n).eval) smooth value hd

end QG.Scalar.Laboratory
