import QG.Scalar.Measurements.Area.Traces.RadialAdjointL2
import QG.Scalar.Measurements.Area.Traces.ModeRadial

/-! Vanishing polynomial moments for the compact scalar outgoing data. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Measurements.Area.Exterior
open QG.Scalar.Measurements.Area.Cone

open private positiveTime from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private profileKernel profileResolvent profileCayley profileCayley_continuous
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram
open private expDilation_integ from QG.Scalar.Measurements.Area.Traces.RadialAdjointL2
open private lower_preserves_support from QG.Scalar.Measurements.Area.Traces.ModeRadial

private def momentMultiplier (k m : ℕ) : ℝ := 1 - 2/(1+(m+1)/(k : ℝ))

private theorem lower_polynomial_integral (k m : ℕ) (hk : 0 < k) {f : ℝ → ℝ}
    (hf : Continuous f) (hK : HasCompactSupport f) :
    (∫ r : ℝ, r^m * lower k f r) = momentMultiplier k m * ∫ r : ℝ, r^m * f r := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let F (r : ℝ) := r^m * f r
  have hF : Continuous F := (continuous_id.pow m).mul hf
  have hFI : Integrable F := hF.integrable_of_hasCompactSupport hK.mul_left
  let a : ℝ := 1+(m : ℝ)/(k : ℝ)
  let β : ℝ := 1/(k : ℝ)
  have hab : 0 < a+β := by dsimp [a,β]; positivity
  let G (s r : ℝ) := Real.exp (-a*s) * F (Real.exp (β*s)*r)
  have hG : Integrable (Function.uncurry G) (positiveTime.prod volume) :=
    expDilation_integ hF hFI hab
  have hG_eq (s r : ℝ) : G s r = r^m * profileKernel (k : ℝ) f s r := by
    have hp : (Real.exp (β*s))^m = Real.exp ((m : ℝ)*(β*s)) := by
      rw [← Real.exp_nat_mul]
    unfold G F profileKernel
    rw [mul_pow, hp, one_div_mul_eq_div]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
    have he : -a*s + (m : ℝ)*(s/(k : ℝ)) = -s := by dsimp [a]; ring
    rw [he]
    ring
  have hLine : Integrable (fun r : ℝ => r^m * profileResolvent (k : ℝ) f r) := by
    have hGI : Integrable (fun r : ℝ => ∫ s, G s r ∂positiveTime) := hG.integral_prod_right
    simpa only [hG_eq, integral_const_mul, profileResolvent] using hGI
  have hInner (s : ℝ) : (∫ r : ℝ, G s r) = Real.exp (-(a+β)*s) * ∫ r : ℝ, F r := by
    unfold G
    rw [integral_const_mul, Measure.integral_comp_mul_left F,
      abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg, smul_eq_mul,
      ← mul_assoc, ← Real.exp_add, show -a*s+ -(β*s) = -(a+β)*s by ring]
  have hRes : (∫ r : ℝ, r^m * profileResolvent (k : ℝ) f r) =
      (1+(m+1)/(k : ℝ))⁻¹ * ∫ r : ℝ, F r := by
    calc
      _ = ∫ r : ℝ, (∫ s, G s r ∂positiveTime) := by
        simp only [hG_eq, integral_const_mul, profileResolvent]
      _ = ∫ s, (∫ r : ℝ, G s r) ∂positiveTime := (integral_integral_swap hG).symm
      _ = _ := by
        simp_rw [hInner, integral_mul_const]
        unfold positiveTime
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hab)]
        simp only [mul_zero, Real.exp_zero]
        have he : a+β = 1+(m+1)/(k : ℝ) := by dsimp [a, β]; ring
        rw [show -(1 : ℝ)/(-(a+β)) = (a+β)⁻¹ by
          rw [div_neg, neg_div, neg_neg, one_div], he]
  have hSplit (r : ℝ) : r^m * lower k f r = F r - 2*(r^m * profileResolvent (k : ℝ) f r) := by
    unfold F lower profileCayley
    ring
  simp_rw [hSplit]
  rw [integral_sub hFI (hLine.const_mul 2), integral_const_mul, hRes]
  unfold momentMultiplier F
  ring

private theorem lowerAll_polynomial_integral (l m : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) {b : ℝ} (hb : 0 ≤ b) (h₀ : ∀ r ≤ 0, f r = 0)
    (hB : ∀ r > b, f r = 0) :
    (∫ r : ℝ, r^m * lowerAll l f r) =
      (∏ k ∈ Finset.range l, momentMultiplier (k+1) m) * ∫ r : ℝ, r^m * f r := by
  induction l generalizing f with
  | zero => simp [lowerAll]
  | succ l ih =>
    have hK : HasCompactSupport f := HasCompactSupport.intro
      (isCompact_Icc (a := 0) (b := b)) fun r hr => by
        by_cases h : r ≤ 0
        · exact h₀ r h
        · exact hB r (lt_of_not_ge (fun h' => hr ⟨(le_of_not_ge h), h'⟩))
    obtain ⟨A,hA⟩ := hK.exists_bound_of_continuous hf
    have hk := Nat.succ_pos l
    obtain ⟨h₀',hB'⟩ := lower_preserves_support (l+1) hk hb h₀ hB
    have hC : Continuous (lower (l+1) f) := profileCayley_continuous ((l+1 : ℕ) : ℝ) hf A hA
    change (∫ r : ℝ, r^m * lowerAll l (lower (l+1) f) r) = _
    rw [ih hC h₀' hB', lower_polynomial_integral (l+1) m hk hf hK, Finset.prod_range_succ]
    ring

/-- A compactly supported outgoing radial test of degree `l` kills every
polynomial moment strictly below that degree. -/
theorem lowerAll_polynomial_integral_zero {l m : ℕ} (hm : m < l)
    {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : 0 ≤ b)
    (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > b, f r = 0) :
    (∫ r : ℝ, r^m * lowerAll l f r) = 0 := by
  have hM : momentMultiplier (m+1) m = 0 := by
    unfold momentMultiplier
    push_cast
    rw [div_self (by positivity : (m : ℝ)+1 ≠ 0)]
    norm_num
  have hProd : (∏ k ∈ Finset.range l, momentMultiplier (k+1) m) = 0 :=
    Finset.prod_eq_zero (f := fun k => momentMultiplier (k+1) m) (Finset.mem_range.mpr hm) hM
  rw [lowerAll_polynomial_integral l m hf hb h₀ hB, hProd, zero_mul]

end QG.Scalar.Measurements.Area.Exterior
