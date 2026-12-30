import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitWeight
import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The integrable part of the logarithmic chart kernel and its exact transform. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology FourierTransform ENNReal

namespace QG.Scalar.Laboratory

def areaLogitKernelDecay (x : ℝ) : ℝ := -Real.log (1 - Real.exp (-|x|))

private def areaLogitKernelTerm (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) + 1) * |x|) / ((n : ℝ) + 1)

private theorem areaLogitKernelTerm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ areaLogitKernelTerm n x := by
  unfold areaLogitKernelTerm
  positivity

private theorem areaLogitKernelTerm_expansion {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun n => areaLogitKernelTerm n x) (areaLogitKernelDecay x) := by
  have ht : |Real.exp (-|x|)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_neg_of_pos (abs_pos.mpr hx)
  convert Real.hasSum_pow_div_log_of_abs_lt_one ht using 2 with n
  · simp only [areaLogitKernelTerm, Nat.cast_add, Nat.cast_one, ← Real.exp_nat_mul]
    congr 2
    ring
  · rfl

private theorem areaExpAbs_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) := by
  rw [← integrableOn_univ, ← Ioi_union_Iic (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [abs_of_pos hx]
  · refine (integrableOn_exp_mul_Iic ha 0).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [abs_of_nonpos hx]
    ring_nf

private theorem areaExpAbs_fourier {a : ℝ} (ha : 0 < a) (p : ℝ) :
    (∫ x : ℝ, cis (-p*x) * (Real.exp (-a * |x|) : ℂ)) =
      ((2*a/(a^2+p^2) : ℝ) : ℂ) := by
  let F := fun x : ℝ => cis (-p*x) * (Real.exp (-a * |x|) : ℂ)
  let L : ℂ := (a : ℂ) - (p : ℂ) * Complex.I
  let R : ℂ := -(a : ℂ) - (p : ℂ) * Complex.I
  have hl : 0 < L.re := by simpa [L, Complex.sub_re, Complex.mul_re] using ha
  have hr : R.re < 0 := by simpa [R, Complex.sub_re, Complex.mul_re] using neg_lt_zero.mpr ha
  have hF : Integrable F := (areaExpAbs_integrable ha).mono'
    (by unfold F cis; fun_prop) (ae_of_all _ fun x => by
      simp [F, cis, Complex.norm_exp])
  have hL : (∫ x in Iic (0 : ℝ), F x) =
      ∫ x in Iic (0 : ℝ), Complex.exp (L * (x : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    have hx' : x ≤ 0 := hx
    simp only [F, L, abs_of_nonpos hx', cis, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.ofReal_mul, Complex.ofReal_neg]
    congr 1
    ring
  have hR : (∫ x in Ioi (0 : ℝ), F x) =
      ∫ x in Ioi (0 : ℝ), Complex.exp (R * (x : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    simp only [F, R, abs_of_pos hx', cis, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.ofReal_mul, Complex.ofReal_neg]
    congr 1
    ring
  change (∫ x, F x) = _
  rw [← integral_add_compl measurableSet_Ioi hF, compl_Ioi, hL, hR,
    integral_exp_mul_complex_Ioi hr, integral_exp_mul_complex_Iic hl]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_ofNat]
  have hL₀ : L ≠ 0 := fun h => by simp [h] at hl
  have hR₀ : R ≠ 0 := fun h => by simp [h] at hr
  have hD : (a : ℂ)^2 + (p : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show a^2 + p^2 ≠ 0 by positivity)
  field_simp [hL₀, hR₀, hD]
  dsimp [L, R]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem areaLogitKernelTerm_integrable (n : ℕ) : Integrable (areaLogitKernelTerm n) :=
  (areaExpAbs_integrable (Nat.cast_add_one_pos n)).div_const _

private theorem areaLogitKernelTerm_integral (n : ℕ) :
    (∫ x, areaLogitKernelTerm n x) = 2 / ((n : ℝ) + 1)^2 := by
  let a := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have h := congrArg Complex.re (areaExpAbs_fourier ha 0)
  simp only [neg_zero, zero_mul, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Complex.ofReal_re] at h
  have hEq := Complex.ofRealCLM.integral_comp_comm (areaExpAbs_integrable ha)
  change (∫ x, (Real.exp (-a * |x|) : ℂ)) =
    ((∫ x, Real.exp (-a * |x|) : ℝ) : ℂ) at hEq
  rw [hEq, Complex.ofReal_re] at h
  change (∫ x, Real.exp (-a * |x|) / a) = 2/a^2
  rw [integral_div, h]
  field_simp [ha.ne']

private theorem areaLogitKernel_norms_summable :
    Summable fun n => ∫ x, ‖areaLogitKernelTerm n x‖ := by
  simp_rw [Real.norm_of_nonneg (areaLogitKernelTerm_nonneg _ _), areaLogitKernelTerm_integral]
  have hs := (summable_nat_add_iff (f := fun n => 1 / (n : ℝ)^2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using hs.mul_left 2

theorem areaLogitKernelDecay_integrable : Integrable areaLogitKernelDecay := by
  have hM : Measurable areaLogitKernelDecay := by
    unfold areaLogitKernelDecay
    fun_prop
  refine ⟨hM.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hA : (fun x => ‖areaLogitKernelDecay x‖ₑ) =ᵐ[volume]
      fun x => ∑' n, ‖areaLogitKernelTerm n x‖ₑ := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    have h := areaLogitKernelTerm_expansion hx
    have hh := h.tsum_eq
    have h₀ : 0 ≤ areaLogitKernelDecay x := hh ▸ tsum_nonneg (fun n => areaLogitKernelTerm_nonneg n x)
    rw [← ofReal_norm, Real.norm_of_nonneg h₀, ← hh, ENNReal.ofReal_tsum_of_nonneg
      (fun n => areaLogitKernelTerm_nonneg n x) h.summable]
    congr with n
    rw [← ofReal_norm, Real.norm_of_nonneg (areaLogitKernelTerm_nonneg n x)]
  rw [lintegral_congr_ae hA, lintegral_tsum (fun n => (areaLogitKernelTerm_integrable n).aemeasurable.enorm)]
  have he (n : ℕ) : ∫⁻ x, ‖areaLogitKernelTerm n x‖ₑ =
      ENNReal.ofReal (∫ x, ‖areaLogitKernelTerm n x‖) := by
    simpa only [ofReal_norm] using
      (ofReal_integral_eq_lintegral_ofReal (areaLogitKernelTerm_integrable n).norm
        (ae_of_all _ fun x => norm_nonneg (areaLogitKernelTerm n x))).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun _ => norm_nonneg _))
    areaLogitKernel_norms_summable]
  exact ENNReal.ofReal_lt_top

private theorem areaLogitKernel_spectral_summable (p : ℝ) :
    Summable fun n : ℕ => 2 / (((n : ℝ)+1)^2+p^2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) areaLogitKernel_norms_summable
  rw [show (∫ x, ‖areaLogitKernelTerm n x‖) = 2 / ((n : ℝ)+1)^2 by
    simpa only [Real.norm_of_nonneg (areaLogitKernelTerm_nonneg _ _)] using areaLogitKernelTerm_integral n]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_add_of_nonneg_right (sq_nonneg p))

private theorem areaLogitKernel_rawFourier (p : ℝ) :
    (∫ x : ℝ, cis (-p*x) * (areaLogitKernelDecay x : ℂ)) =
      ((∑' n : ℕ, 2 / (((n : ℝ)+1)^2+p^2) : ℝ) : ℂ) := by
  let F (n : ℕ) (x : ℝ) := cis (-p*x) * (areaLogitKernelTerm n x : ℂ)
  have hFn (n : ℕ) (x : ℝ) : ‖F n x‖ = ‖areaLogitKernelTerm n x‖ := by
    simp [F, cis, Complex.norm_exp]
  have hFI (n : ℕ) : Integrable (F n) := (areaLogitKernelTerm_integrable n).mono
    (by unfold F areaLogitKernelTerm cis; fun_prop) (ae_of_all _ fun x => (hFn n x).le)
  have hS : Summable fun n => ∫ x, ‖F n x‖ := by simpa only [hFn] using areaLogitKernel_norms_summable
  have hEval (n : ℕ) : (∫ x, F n x) = ((2 / (((n : ℝ)+1)^2+p^2) : ℝ) : ℂ) := by
    let a := (n : ℝ) + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have hF : F n = fun x : ℝ => (cis (-p*x) * (Real.exp (-a * |x|) : ℂ)) / (a : ℂ) := by
      funext x
      change cis (-p*x) * ((Real.exp (-a * |x|) / a : ℝ) : ℂ) = _
      rw [Complex.ofReal_div, mul_div_assoc]
    rw [hF, integral_div, areaExpAbs_fourier ha p, ← Complex.ofReal_div]
    congr 1
    change 2*a/(a^2+p^2)/a = 2/(a^2+p^2)
    field_simp [ha.ne', show a^2+p^2 ≠ 0 by positivity]
  have hAE : (fun x : ℝ => cis (-p*x) * (areaLogitKernelDecay x : ℂ)) =ᵐ[volume]
      fun x => ∑' n, F n x := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    exact ((Complex.ofRealCLM.hasSum (areaLogitKernelTerm_expansion hx)).mul_left
      (cis (-p*x))).tsum_eq.symm
  rw [integral_congr_ae hAE, ← integral_tsum_of_summable_integral_norm hFI hS]
  simp_rw [hEval]
  exact (Complex.ofRealCLM.map_tsum (areaLogitKernel_spectral_summable p)).symm

private theorem areaLogitKernel_partialFraction {p : ℝ} (hp : p ≠ 0) :
    1 + p^2 * (∑' n : ℕ, 2 / (((n : ℝ)+1)^2+p^2)) =
      Real.pi * p * (Real.cosh (Real.pi*p) / Real.sinh (Real.pi*p)) := by
  let z : ℂ := (p : ℂ) * Complex.I
  have hz : z ∈ Complex.integerComplement := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact hp (by simpa [z, Complex.mul_im] using (congrArg Complex.im hk).symm)
  have h := cot_series_rep' hz
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hs : Real.sinh (Real.pi*p) ≠ 0 := fun h =>
    (mul_ne_zero Real.pi_ne_zero hp) (Real.sinh_injective (h.trans Real.sinh_zero.symm))
  have hTerm (n : ℕ) :
      1 / (z - (n + 1)) + 1 / (z + (n + 1)) =
        -z * ((2 / (((n : ℝ)+1)^2+p^2) : ℝ) : ℂ) := by
    let a : ℝ := n + 1
    have hl : z - (a : ℂ) ≠ 0 := fun he => hp (by
      simpa [z, Complex.sub_im, Complex.mul_im] using congrArg Complex.im he)
    have hr : z + (a : ℂ) ≠ 0 := fun he => hp (by
      simpa [z, Complex.add_im, Complex.mul_im] using congrArg Complex.im he)
    have hd : (a : ℂ)^2 + (p : ℂ)^2 ≠ 0 := by
      have ha : 0 < a := by dsimp [a]; positivity
      exact_mod_cast (show a^2 + p^2 ≠ 0 by positivity)
    have haC : (a : ℂ) = (n : ℂ)+1 := by dsimp [a]; push_cast; rfl
    rw [← haC]
    change 1 / (z - (a : ℂ)) + 1 / (z + (a : ℂ)) = -z * ((2/(a^2+p^2) : ℝ) : ℂ)
    push_cast
    field_simp [hl, hr, hd]
    dsimp [z]
    ring_nf
    have hI : Complex.I^3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq, neg_one_mul]
    rw [hI]
    ring
  simp_rw [hTerm, tsum_mul_left] at h
  rw [← show ((∑' n : ℕ, 2 / (((n : ℝ)+1)^2+p^2) : ℝ) : ℂ) =
    ∑' n : ℕ, ((2 / (((n : ℝ)+1)^2+p^2) : ℝ) : ℂ) from Complex.ofRealCLM.map_tsum (areaLogitKernel_spectral_summable p)] at h
  have hcot : Complex.cot ((Real.pi : ℂ) * z) =
      -Complex.I * (↑(Real.cosh (Real.pi*p) / Real.sinh (Real.pi*p)) : ℂ) := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi*p : ℝ) : ℂ) * Complex.I by push_cast; dsimp [z]; ring,
      Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.ofReal_div]
    have hsC : (Real.sinh (Real.pi*p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    field_simp [hsC, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [hcot] at h
  have hcast :
      (1 : ℂ) + (p : ℂ)^2 * ((∑' n : ℕ, 2 / (((n : ℝ)+1)^2+p^2) : ℝ) : ℂ) =
        (Real.pi : ℂ) * (p : ℂ) * (↑(Real.cosh (Real.pi*p) / Real.sinh (Real.pi*p)) : ℂ) := by
    have he := congrArg (fun w : ℂ => z * w) h
    have hz₀ : z ≠ 0 := mul_ne_zero hpC Complex.I_ne_zero
    change z * _ = z * _ at he
    rw [mul_sub, mul_one_div_cancel (a := z) hz₀] at he
    dsimp [z] at he
    ring_nf at he ⊢
    simp only [Complex.I_sq] at he
    linear_combination -he
  exact_mod_cast hcast

/-- The continuous real part of the physical symbol comes from the integrable
logarithmic kernel and the separate affine term. -/
def areaLogitKernelMultiplier (p : ℝ) : ℝ :=
  (∫ x : ℝ, cis (-p*x) * (areaLogitKernelDecay x : ℂ)).re

theorem areaLogitKernelMultiplier_fourier (p : ℝ) :
    (∫ x : ℝ, cis (-p*x) * (areaLogitKernelDecay x : ℂ)) =
      (areaLogitKernelMultiplier p : ℂ) := by
  rw [areaLogitKernelMultiplier, areaLogitKernel_rawFourier, Complex.ofReal_re]

/-- The angular Fourier multiplier of the logarithmic remainder has
an absolutely convergent expansion at every real frequency. -/
theorem areaLogitKernelMultiplier_series (p : ℝ) :
    areaLogitKernelMultiplier p = ∑' n : ℕ, 2 / (((n : ℝ)+1)^2+p^2) := by
  rw [areaLogitKernelMultiplier, areaLogitKernel_rawFourier, Complex.ofReal_re]

theorem areaLogitKernelMultiplier_continuous : Continuous areaLogitKernelMultiplier := by
  let F : ℝ → ℂ := fun x => areaLogitKernelDecay x
  have hI : Integrable F := Complex.ofRealCLM.integrable_comp areaLogitKernelDecay_integrable
  have hF : Continuous (𝓕 F) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hI)]
    exact BoundedContinuousFunction.continuous _
  have h (p : ℝ) : areaLogitKernelMultiplier p = (𝓕 F (p/(2*Real.pi))).re := by
    rw [Real.fourier_real_eq_integral_exp_smul, areaLogitKernelMultiplier]
    congr 1
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    have he : -2*Real.pi*x*(p/(2*Real.pi)) = -p*x := by field_simp [Real.pi_ne_zero]
    change cis (-p*x) * F x =
      Complex.exp (((-2 * Real.pi * x * (p/(2*Real.pi)) : ℝ) : ℂ) * Complex.I) * F x
    rw [he]
    simp only [cis, mul_comm Complex.I]
  rw [show areaLogitKernelMultiplier = fun p => (𝓕 F (p/(2*Real.pi))).re from funext h]
  exact Complex.continuous_re.comp (hF.comp (continuous_id.div_const _))

/-- Exact physical scalar symbol, with the regular zero-frequency value
supplied by the affine term. -/
theorem areaMonopoleLogitWeight_eq_kernel (c : Constants) (p : ℝ) :
    areaMonopoleLogitWeight c p =
      (1 + p^2 * areaLogitKernelMultiplier p) / (Real.pi * c.hbar) + p/c.hbar := by
  by_cases hp : p = 0
  · simp [hp, areaMonopoleLogitWeight]
  · rw [areaMonopoleLogitWeight_covariance c hp, areaLogitKernelMultiplier_series,
      areaLogitKernel_partialFraction hp]
    field_simp [Real.pi_ne_zero, c.quantum.ne']

theorem areaMonopoleLogitWeight_continuous (c : Constants) :
    Continuous (areaMonopoleLogitWeight c) := by
  rw [show areaMonopoleLogitWeight c = fun p =>
    (1 + p^2 * areaLogitKernelMultiplier p) / (Real.pi * c.hbar) + p/c.hbar from
      funext (areaMonopoleLogitWeight_eq_kernel c)]
  exact ((continuous_const.add ((continuous_id.pow 2).mul areaLogitKernelMultiplier_continuous)).div_const _).add
    (continuous_id.div_const _)

theorem areaMonopoleLogitWeight_zero (c : Constants) :
    areaMonopoleLogitWeight c 0 = 1 / (Real.pi * c.hbar) := by
  simp [areaMonopoleLogitWeight]

end QG.Scalar.Laboratory
