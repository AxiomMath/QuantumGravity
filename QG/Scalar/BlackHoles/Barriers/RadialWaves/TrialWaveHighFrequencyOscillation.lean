import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencyData
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorWave
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic

/-! Oscillatory estimates with both affine endpoint contributions retained. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff Interval

namespace QG.Scalar.Barriers

/-- The endpoint values of the Rodrigues polynomial that appears in the
canonical shock. In particular, the zero-affine endpoint cancels the
initial endpoint of the prescribed incoming primitive. -/
theorem trialWave_legendre_endpoints (l : ℕ) :
    legendre l 1 = 1 ∧ legendre l (-1) = (-1)^l := by
  let R (x : ℝ) := (x^2-1)^l
  have hfactor (a b : ℝ) (hf : ∀ x, x^2-1 = (x-a)*(x+b)) :
      iteratedDeriv l R a = l.factorial * (a+b)^l := by
    have h₁ : ∀ x, AnalyticAt ℝ (fun y : ℝ => (y+b)^l) x := by intro x; fun_prop
    have h₂ (x : ℝ) : R x = (x-a)^(l+0)*(x+b)^l := by
      simp [R,hf x,mul_pow]
    obtain ⟨E,_,he⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := l) (t := 0) h₁ h₂
    simpa only [pow_zero,sub_self,zero_mul,add_zero,Nat.factorial_zero,Nat.cast_one,
      div_one,one_mul] using he a
  have hf₁ := hfactor 1 1 (by intro x; ring)
  have hf₂ := hfactor (-1) (-1) (by intro x; ring)
  have hne : (↑l.factorial : ℝ) ≠ 0 := by positivity
  constructor
  · change iteratedDeriv l R 1 / ((2:ℝ)^l*l.factorial) = 1
    rw [hf₁]
    norm_num
    field_simp
  · change iteratedDeriv l R (-1) / ((2:ℝ)^l*l.factorial) = (-1)^l
    rw [hf₂,show (-1:ℝ)+(-1) = (-1)*2 by norm_num,mul_pow]
    field_simp

/-- Size of the canonical affine primitive, with the incoming-current
normalization used for the moving wave. -/
theorem trialWave_incomingPrimitive_norm {k : ℝ} (hk : 0 < k) (v : ℝ) :
    ‖incomingPrimitive k v‖ = Real.sqrt ((4*Real.pi)⁻¹) / Real.sqrt k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  simp only [incomingPrimitive,norm_mul,norm_div,Complex.norm_real,Complex.norm_I,
    norm_cis,one_mul,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos hk,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_eq_mul_inv k,Real.sqrt_mul hk.le]
  field_simp
  nlinarith only [Real.sq_sqrt hk.le]

/-- Integration by parts for a real phase on an oriented interval. The
amplitude is written as the phase derivative times its normalized
amplitude, so shrinking or reversing the interval loses no endpoint. -/
theorem trialWave_phase_integral_parts {a b k : ℝ} (hk : 0 < k)
    {φ : ℝ → ℝ} {g : ℝ → ℂ}
    (hφ : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ φ t)
    (hg : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ g t) :
    (∫ t in a..b, ((deriv φ t : ℝ) : ℂ)*g t*cis (k*φ t)) =
      (Complex.I*(k : ℂ))⁻¹ *
        (g b*cis (k*φ b) - g a*cis (k*φ a) -
          ∫ t in a..b, deriv g t * cis (k*φ t)) := by
  let P (t : ℝ) := cis (k*φ t)
  let C : ℂ := Complex.I*(k : ℂ)
  have hC : C ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')
  have hP (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt P (C*((deriv φ t : ℝ) : ℂ)*P t) t := by
    have h := (hasDerivAt_cis k (φ t)).scomp t
      ((hφ t ht).differentiableAt (by simp)).hasDerivAt
    apply h.congr_deriv
    simp only [C,P,Complex.real_smul]
    ring
  have hpc : ContinuousOn P (uIcc a b) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (uIcc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hgdc : ContinuousOn (deriv g) (uIcc a b) := fun t ht =>
    ((hg t ht).derivWithin (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have hφdc : ContinuousOn (fun t => ((deriv φ t : ℝ) : ℂ)) (uIcc a b) :=
    Complex.continuous_ofReal.comp_continuousOn (fun t ht =>
      ((hφ t ht).derivWithin (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  have hint := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hgc hpc
    (fun t ht => ((hg t (Ioo_subset_Icc_self ht)).differentiableAt (by simp)).hasDerivAt)
    (fun t ht => hP t (Ioo_subset_Icc_self ht))
    hgdc.intervalIntegrable ((continuousOn_const.mul hφdc).mul hpc).intervalIntegrable
  have heq : (∫ t in a..b, g t * (C * ((deriv φ t : ℝ) : ℂ) * P t)) =
      C * (∫ t in a..b, ((deriv φ t : ℝ) : ℂ)*g t*P t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [heq] at hint
  change (∫ t in a..b, ((deriv φ t : ℝ) : ℂ)*g t*P t) = C⁻¹ * _
  rw [← hint,← mul_assoc,inv_mul_cancel₀ hC,one_mul]

/-- A single integration by parts bounds the oriented integral by the
normalized amplitude at both endpoints and its first derivative in the
interior. The constants are independent of frequency. -/
theorem trialWave_phase_integral_bound {a b k G G' : ℝ} (hk : 0 < k)
    {φ : ℝ → ℝ} {g : ℝ → ℂ}
    (hφ : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ φ t)
    (hg : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ g t)
    (hG : ∀ t ∈ uIcc a b, ‖g t‖ ≤ G ∧ ‖deriv g t‖ ≤ G') :
    ‖∫ t in a..b, ((deriv φ t : ℝ) : ℂ)*g t*cis (k*φ t)‖ ≤
      (G+G+G'*|b-a|)/k := by
  rw [trialWave_phase_integral_parts hk hφ hg,norm_mul,norm_inv,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_of_nonneg hk.le,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hk.le)
  have hI : ‖∫ t in a..b, deriv g t*cis (k*φ t)‖ ≤ G'*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    simpa only [norm_mul,norm_cis,mul_one] using (hG t (uIoc_subset_uIcc ht)).2
  apply (norm_sub_le _ _).trans
  apply add_le_add _ hI
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul,norm_cis,mul_one] using (hG b right_mem_uIcc).1
  · simpa only [norm_mul,norm_cis,mul_one] using (hG a left_mem_uIcc).1

end QG.Scalar.Barriers
