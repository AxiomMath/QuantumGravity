import QG.Scalar.Fields.Newton.Angular.HighShareFirst
import QG.Scalar.Laboratory.Newton.Flow.NewtonSaturationLimit

/-! First variation of the selected saturation at vanishing signed strength. -/

noncomputable section

open Filter
open scoped Topology Polynomial

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The normalized first variation survives the selected saturation and its
exponential prefactor. The strength may have either sign. -/
theorem high_share_saturation {u : ℕ → E} {f : ℕ → E → ℝ} {a S : ℝ} {g : E}
    {ρ : ℕ → ℝ} (h : NewtonFirstLimit u (fun n z => (ρ n)⁻¹ * f n z) a g)
    (hρne : ∀ᶠ n in atTop, ρ n ≠ 0) (hρ : Tendsto ρ atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (hS : 0 < S)
    (p : ℕ → ℝ[X]) (hp₀ : ∀ n, (p n).eval 0 = 0)
    (hp : ∀ n, ∀ i ≤ j n, ∀ x ∈ Set.Icc (-S) S,
      |iteratedDeriv i (p n).eval x - iteratedDeriv i id x| ≤ Real.exp (-8 * (j n : ℝ)^4) * S) :
    NewtonFirstLimit u
      (fun n z => (ρ n)⁻¹ * ((1 - 3 * Real.exp (-(j n : ℝ))) * (p n).eval (f n z))) a g := by
  let v (n : ℕ) := (ρ n)⁻¹ * f n (u n)
  have hv : Tendsto v atTop (𝓝 a) := h.value
  have hf : Tendsto (fun n => f n (u n)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n => ρ n * v n) atTop (𝓝 0) := by
      simpa only [zero_mul] using hρ.mul hv
    exact hprod.congr' (hρne.mono fun n hn => mul_inv_cancel_left₀ hn (f n (u n)))
  have hinterval : ∀ᶠ n in atTop, f n (u n) ∈ Set.Icc (-S) S :=
    (hf.abs.eventually_lt_const (by simpa only [abs_zero] using hS)).mono
      fun _ hn => abs_le.mp hn.le
  let ε (n : ℕ) := Real.exp (-8 * (j n : ℝ)^4) * S
  have hjReal : Tendsto (fun n => (j n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hpow := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hjReal).const_mul_atTop
      (by norm_num : 0 < (8 : ℝ))
    simpa only [ε, Function.comp_def, neg_mul, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)).mul_const S
  have hslope : ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (-S) S,
      |deriv (p n).eval x - 1| ≤ ε n :=
    (hj.eventually_ge_atTop 1).mono fun n hn x hx =>
      (newton_saturation_identity_error hn (hp n) hx).2
  have hrelative : ∀ᶠ n in atTop,
      |(p n).eval (f n (u n)) - f n (u n)| ≤ ε n * |f n (u n)| := by
    have hzero : (0 : ℝ) ∈ Set.Icc (-S) S := ⟨neg_nonpos.mpr hS.le, hS.le⟩
    filter_upwards [hinterval, hslope] with n hn hsn
    have hdiff : Differentiable ℝ (fun x => (p n).eval x - x) :=
      (p n).differentiable.sub differentiable_id
    have hbound (x : ℝ) (hx : x ∈ Set.Icc (-S) S) :
        ‖deriv (fun y => (p n).eval y - y) x‖ ≤ ε n := by
      change ‖deriv ((p n).eval - id) x‖ ≤ ε n
      rw [Real.norm_eq_abs, deriv_sub (p n).differentiableAt differentiableAt_id, deriv_id]
      exact hsn x hx
    simpa only [hp₀ n, sub_zero, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff x) hbound
        (convex_Icc (-S) S) hzero hn
  let P (n : ℕ) (x : ℝ) := (ρ n)⁻¹ * (p n).eval (ρ n * x)
  have hP (n : ℕ) (x : ℝ) :
      HasDerivAt (P n) ((ρ n)⁻¹ * (deriv (p n).eval (ρ n * x) * ρ n)) x :=
    (((p n).differentiableAt.hasDerivAt).comp x (hasDerivAt_const_mul (ρ n))).const_mul _
  have hvP : Tendsto (fun n => P n (v n)) atTop (𝓝 a) := by
    have hError : Tendsto (fun n => P n (v n) - v n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      have hsmall : Tendsto (fun n => ε n * |v n|) atTop (𝓝 0) := by
        simpa only [zero_mul] using hε.mul hv.abs
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hsmall
      filter_upwards [hρne, hrelative] with n hn herr
      change |(ρ n)⁻¹ * (p n).eval (ρ n * v n) - (ρ n)⁻¹ * f n (u n)| ≤ ε n * |v n|
      rw [show ρ n * v n = f n (u n) from mul_inv_cancel_left₀ hn _, ← mul_sub, abs_mul]
      calc
        _ ≤ |(ρ n)⁻¹| * (ε n * |f n (u n)|) := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
        _ = ε n * |v n| := by rw [mul_left_comm |(ρ n)⁻¹|, ← abs_mul]
    simpa only [Pi.add_def, sub_add_cancel, zero_add] using hError.add hv
  have hdP : Tendsto (fun n => deriv (P n) (v n)) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hε
    filter_upwards [hρne, hinterval, hslope] with n hn hx hsn
    rw [(hP n (v n)).deriv, show ρ n * v n = f n (u n) from mul_inv_cancel_left₀ hn _,
      mul_comm (deriv (p n).eval (f n (u n))) (ρ n), inv_mul_cancel_left₀ hn]
    exact hsn _ hx
  have hcomp := h.comp (p := P) (fun n x => (hP n x).differentiableAt) hvP hdP
  have hprefactor : Tendsto (fun n => 1 - 3 * Real.exp (-(j n : ℝ))) atTop (𝓝 1) := by
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hjReal)
    simpa only [Function.comp_def, mul_zero, sub_zero] using
      (hexp.const_mul (3 : ℝ)).const_sub 1
  apply high_share_congr (by simpa only [one_mul, one_smul] using high_share_factor hcomp hprefactor)
  filter_upwards [hρne] with n hn
  apply Eventually.of_forall
  intro z
  simp only [Function.comp_apply, P, mul_inv_cancel_left₀ hn, mul_left_comm]

end QG.Scalar.Fields
