import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds

/-! Higher-order lattice cancellation for smooth compact pulses. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Classical Topology FourierTransform SchwartzMap ContDiff ComplexConjugate

namespace QG.Scalar.Records

private def powerSchwartzDeriv (n : ℕ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.derivCLM ℝ ℂ)^[n] f

private theorem powerSchwartzDeriv_apply (n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    (powerSchwartzDeriv n f : ℝ → ℂ) = iteratedDeriv n (f : ℝ → ℂ) := by
  induction n with
  | zero => rw [powerSchwartzDeriv, Function.iterate_zero_apply, iteratedDeriv_zero]
  | succ n ih =>
    have he : powerSchwartzDeriv (n+1) f = SchwartzMap.derivCLM ℝ ℂ (powerSchwartzDeriv n f) :=
      Function.iterate_succ_apply' _ _ _
    rw [he, iteratedDeriv_succ, ← ih]
    exact funext (SchwartzMap.derivCLM_apply ℝ _)

private theorem powerFourier_iteratedDeriv (n : ℕ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕 (powerSchwartzDeriv n f : ℝ → ℂ)) x =
      (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ n * (𝓕 (f : ℝ → ℂ)) x := by
  induction n with
  | zero => simp only [powerSchwartzDeriv, Function.iterate_zero_apply, pow_zero, one_mul]
  | succ n ih =>
    let g := powerSchwartzDeriv n f
    have he : (powerSchwartzDeriv (n+1) f : ℝ → ℂ) = deriv (g : ℝ → ℂ) := by
      have hh : powerSchwartzDeriv (n+1) f = SchwartzMap.derivCLM ℝ ℂ g := Function.iterate_succ_apply' _ _ _
      rw [hh]
      exact funext (SchwartzMap.derivCLM_apply ℝ g)
    rw [he, Real.fourier_deriv g.integrable g.differentiable]
    · change (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) * (𝓕 (g : ℝ → ℂ)) x = _
      rw [show g = powerSchwartzDeriv n f from rfl, ih, pow_succ']
      ring
    · simpa only [← he] using (powerSchwartzDeriv (n+1) f).integrable

private theorem powerFourier_norm_le (f : ℝ → ℂ) (x : ℝ) :
    ‖(𝓕 f) x‖ ≤ ∫ v, ‖f v‖ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (ae_of_all _ fun v => by
    dsimp only
    rw [norm_smul, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal, one_mul])

private theorem powerFourier_nonzero_decay (n : ℕ) (f : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : x ≠ 0) :
    ‖(𝓕 (f : ℝ → ℂ)) x‖ ≤ |x|⁻¹ ^ n * ∫ v, ‖iteratedDeriv n (f : ℝ → ℂ) v‖ := by
  have habs : 0 < |x| := abs_pos.mpr hx
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hi := powerFourier_norm_le (powerSchwartzDeriv n f : ℝ → ℂ) x
  rw [powerFourier_iteratedDeriv, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, powerSchwartzDeriv_apply] at hi
  have hc : |x| ≤ 2 * Real.pi * |x| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ habs.le
  have hb := ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ habs.le hc n) (norm_nonneg _)).trans hi)
  refine ((le_div_iff₀ (pow_pos habs n)).mpr (by simpa only [mul_comm] using hb)).trans_eq ?_
  rw [inv_pow, div_eq_inv_mul]

/-- The nonzero Fourier modes in Poisson summation are bounded by any
integrable derivative of order at least two. -/
theorem powerSchwartzPoisson_error (f : 𝓢(ℝ, ℂ)) (n : ℕ) (hn : 2 ≤ n) :
    ‖(∑' z : ℤ, f (z : ℝ)) - ∫ v, f v‖ ≤
      (∑' z : ℤ, |(z : ℝ)|⁻¹ ^ n) * ∫ v, ‖iteratedDeriv n (f : ℝ → ℂ) v‖ := by
  let H (z : ℤ) := if z = 0 then (0 : ℂ) else (𝓕 (f : ℝ → ℂ)) (z : ℝ)
  let A := ∫ v, ‖iteratedDeriv n (f : ℝ → ℂ) v‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hsum : Summable (fun z : ℤ => |(z : ℝ)|⁻¹ ^ n) := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    refine (Real.summable_abs_int_rpow hn').congr fun z => ?_
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, inv_pow]
  have hpoint (z : ℤ) : ‖H z‖ ≤ |(z : ℝ)|⁻¹ ^ n * A := by
    by_cases hz : z = 0
    · simp only [H, ite_eq_left hz, norm_zero]
      positivity
    · simp only [H, ite_eq_right hz]
      exact powerFourier_nonzero_decay n f (by exact_mod_cast hz)
  have hnorm : Summable (fun z => ‖H z‖) :=
    (hsum.mul_right A).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hsplit : (∑' z : ℤ, (𝓕 f) (z : ℝ)) = (𝓕 f) 0 + ∑' z : ℤ, H z := by
    have he (z : ℤ) : (𝓕 f) (z : ℝ) = (if z = 0 then (𝓕 f) 0 else 0) + H z := by
      by_cases hz : z = 0 <;> simp [H, hz, SchwartzMap.fourier_coe]
    simp_rw [he]
    calc
      _ = (∑' z : ℤ, if z = 0 then (𝓕 f) 0 else 0) + ∑' z : ℤ, H z :=
        (hasSum_ite_eq (0 : ℤ) ((𝓕 f) 0)).summable.tsum_add hnorm.of_norm
      _ = _ := by rw [tsum_ite_eq]
  have hzero : (𝓕 f) 0 = ∫ v, f v := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp
  have hpoisson := SchwartzMap.tsum_eq_tsum_fourier f 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hpoisson
  rw [hpoisson, hsplit, hzero, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  rw [← hsum.tsum_mul_right]
  exact hnorm.tsum_le_tsum hpoint (hsum.mul_right A)

private theorem powerIntegerSum_of_support {g : ℝ → ℂ} (N : ℕ)
    (hs : Function.support g ⊆ Ico 0 (N : ℝ)) :
    (∑' z : ℤ, g (z : ℝ)) = ∑ j : Fin N, g (j.val : ℝ) := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  rw [tsum_eq_sum (s := (Finset.range N).map e), Finset.sum_map]
  · exact (Fin.sum_univ_eq_sum_range (fun j => g ((j : ℤ) : ℝ)) N).symm
  · intro z hz
    by_contra hne
    obtain ⟨hz₀, hzN⟩ := hs hne
    have hi : (0 : ℤ) ≤ z := by exact_mod_cast hz₀
    have hj : z < (N : ℤ) := by exact_mod_cast hzN
    apply hz
    refine Finset.mem_map.mpr ⟨z.toNat, Finset.mem_range.mpr ?_, ?_⟩
    · exact_mod_cast (show (z.toNat : ℤ) < N by rwa [Int.toNat_of_nonneg hi])
    · exact Int.toNat_of_nonneg hi

private theorem power_integral_reflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a : ℝ) : (∫ v, f (a-v)) = ∫ v, f v := by
  simp_rw [sub_eq_add_neg]
  exact (integral_neg_eq_self (fun v => f (a+v)) volume).trans (integral_add_left_eq_self f a)

/-- A smooth compact pulse on the complete reflected physical lattice has
an error bounded by any even or odd derivative order at least two. -/
theorem powerReflectedPoisson_error {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {T : ℝ} (hT : 0 < T) (a u L : ℝ) (N k : ℕ) (hk : 2 ≤ k)
    (hleft : L ≤ u - a) (hright : u - (a + (N : ℝ) * T) < -L)
    (hs : Function.support f ⊆ Icc (-L) L) :
    ‖T • (∑ j : Fin N, f (u - (a + (j.val : ℝ) * T))) - ∫ v, f v‖ ≤
      (∑' z : ℤ, |(z : ℝ)|⁻¹ ^ k) * T ^ k * ∫ v, ‖iteratedDeriv k f v‖ := by
  let g (v : ℝ) := f (u - a - v)
  let F (v : ℝ) := g (T * v)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.sub contDiff_id)
  have hF : ContDiff ℝ ∞ F := hg.comp (contDiff_const.mul contDiff_id)
  have hsupport : Function.support F ⊆ Ico 0 (N : ℝ) := by
    intro v hv
    have hm : u - a - T * v ∈ Icc (-L) L := hs hv
    constructor
    · by_contra hn
      have ht := mul_neg_of_pos_of_neg hT (lt_of_not_ge hn)
      linarith only [hm.2, hleft, ht]
    · by_contra hn
      have ht := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hT.le
      linarith only [hm.1, hright, ht, mul_comm T (N : ℝ)]
  have hcompact : HasCompactSupport F :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (hsupport.trans Ico_subset_Icc_self) isClosed_Icc)
  let H := hcompact.toSchwartzMap hF
  have hsum : (∑' z : ℤ, H (z : ℝ)) = ∑ j : Fin N, f (u - (a + (j.val : ℝ) * T)) := by
    change (∑' z : ℤ, F (z : ℝ)) = _
    rw [powerIntegerSum_of_support N hsupport]
    refine Finset.sum_congr rfl fun j _ => ?_
    change f (u - a - T * (j.val : ℝ)) = _
    congr 1
    ring
  have hInt : (∫ v, H v) = T⁻¹ • (∫ v, f v) := by
    change (∫ v, g (T * v)) = _
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hT)]
    exact congrArg (T⁻¹ • ·) (power_integral_reflection f (u-a))
  have hD : (∫ v, ‖iteratedDeriv k (H : ℝ → ℂ) v‖) =
      (T ^ k * T⁻¹) * ∫ v, ‖iteratedDeriv k f v‖ := by
    let f' (v : ℝ) := ‖iteratedDeriv k f v‖
    have hg' : ContDiff ℝ k g := hg.of_le (by exact_mod_cast le_top)
    change (∫ v, ‖iteratedDeriv k (fun x => g (T * x)) v‖) = _
    rw [iteratedDeriv_comp_const_smul hg' T]
    have he (v : ℝ) : ‖T ^ k • iteratedDeriv k g (T * v)‖ = (T ^ k) * f' (u-a-T*v) := by
      have hs := congrFun (iteratedDeriv_comp_const_sub k f (u-a)) (T*v)
      change _ = _ at hs
      rw [hs, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hT.le _), norm_pow,
        norm_neg, norm_one, one_pow, one_mul]
    simp_rw [he]
    change (∫ v, T ^ k * (fun x : ℝ => f' (u-a-x)) (T*v)) = _
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => f' (u-a-x)) T,
      abs_of_pos (inv_pos.mpr hT), smul_eq_mul, power_integral_reflection, ← mul_assoc]
  have he := powerSchwartzPoisson_error H k hk
  have hI := mul_le_mul_of_nonneg_left he hT.le
  rw [← Real.norm_of_nonneg hT.le, ← norm_smul] at hI
  rw [Real.norm_of_nonneg hT.le, hsum, hInt, hD, smul_sub, smul_smul,
    mul_inv_cancel₀ hT.ne', one_smul] at hI
  refine hI.trans_eq ?_
  field_simp

end QG.Scalar.Records
