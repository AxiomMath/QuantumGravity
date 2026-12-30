import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Differentiation of the absolutely integrable covariance error. -/

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate ContDiff

namespace QG.Scalar.Barriers

/-- The real covariance pairing, with complex conjugation on the second mode. -/
def trialWaveModePairing : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) Complex.reCLM).comp
    ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp (ContinuousLinearMap.id ℝ ℂ)
      Complex.conjLIE.toLinearIsometry.toContinuousLinearMap)

@[simp] theorem trialWaveModePairing_apply (z w : ℂ) :
    trialWaveModePairing z w = (z*conj w).re := rfl

theorem trialWaveModePairing_norm_le : ‖trialWaveModePairing‖ ≤ 1 := by
  refine trialWaveModePairing.opNorm_le_bound₂ (by norm_num) fun z w => ?_
  simpa only [trialWaveModePairing_apply,Real.norm_eq_abs,one_mul,norm_mul,Complex.norm_conj]
    using Complex.abs_re_le_norm (z*conj w)

/-- A frequency family with uniform integrable majorants in value and
both parameter derivatives has a jointly `C²` integral. The parameter
space can be the product of the two observation charts. Both derivatives
are taken in operator norm over that full parameter space. -/
theorem trialWave_integral_contDiff_two {E G K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [MeasurableSpace K]
    {μ : Measure K} {U : Set E} (hU : IsOpen U) {F : K → E → G}
    (hF : ∀ᵐ k ∂μ, ContDiffOn ℝ 2 (F k) U) {b₀ b₁ b₂ : K → ℝ}
    (h₀ : Integrable b₀ μ) (h₁ : Integrable b₁ μ) (h₂ : Integrable b₂ μ)
    (hbound : ∀ᵐ k ∂μ, ∀ p ∈ U, ‖F k p‖ ≤ b₀ k ∧ ‖fderiv ℝ (F k) p‖ ≤ b₁ k ∧
      ‖fderiv ℝ (fderiv ℝ (F k)) p‖ ≤ b₂ k)
    (hM : ∀ p ∈ U, AEStronglyMeasurable (fun k => F k p) μ ∧
      AEStronglyMeasurable (fun k => fderiv ℝ (F k) p) μ ∧
      AEStronglyMeasurable (fun k => fderiv ℝ (fderiv ℝ (F k)) p) μ) :
    ContDiffOn ℝ 2 (fun p => ∫ k, F k p ∂μ) U := by
  let F₀ (p : E) := ∫ k, F k p ∂μ
  let F₁ (p : E) := ∫ k, fderiv ℝ (F k) p ∂μ
  let F₂ (p : E) := ∫ k, fderiv ℝ (fderiv ℝ (F k)) p ∂μ
  have hInt₀ (p : E) (hp : p ∈ U) : Integrable (fun k => F k p) μ :=
    h₀.mono' (hM p hp).1 (hbound.mono fun _ hk => (hk p hp).1)
  have hInt₁ (p : E) (hp : p ∈ U) : Integrable (fun k => fderiv ℝ (F k) p) μ :=
    h₁.mono' (hM p hp).2.1 (hbound.mono fun _ hk => (hk p hp).2.1)
  have hD₀ (p : E) (hp : p ∈ U) : HasFDerivAt F₀ (F₁ p) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hp)
      (Filter.Eventually.mono (hU.mem_nhds hp) fun q hq => (hM q hq).1) (hInt₀ p hp) (hM p hp).2.1
      (hbound.mono fun _ hk q hq => (hk q hq).2.1) h₁
      (hF.mono fun _ hk q hq => ((hk.contDiffAt (hU.mem_nhds hq)).differentiableAt
        (by decide)).hasFDerivAt)
  have hF' := hF.mono fun _ hk => hk.fderiv_of_isOpen hU (show (1 : ℕ∞ω)+1 ≤ 2 by norm_num)
  have hD₁ (p : E) (hp : p ∈ U) : HasFDerivAt F₁ (F₂ p) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hp)
      (Filter.Eventually.mono (hU.mem_nhds hp) fun q hq => (hM q hq).2.1) (hInt₁ p hp) (hM p hp).2.2
      (hbound.mono fun _ hk q hq => (hk q hq).2.2) h₂
      (hF'.mono fun _ hk q hq => ((hk.contDiffAt (hU.mem_nhds hq)).differentiableAt
        (by decide)).hasFDerivAt)
  have hC₂ : ContinuousOn F₂ U :=
    continuousOn_of_dominated (fun p hp => (hM p hp).2.2)
      (fun p hp => hbound.mono fun _ hk => (hk p hp).2.2) h₂
      (hF'.mono fun _ hk => (hk.fderiv_of_isOpen hU (show (0 : ℕ∞ω)+1 ≤ 1 by norm_num)).continuousOn)
  have hC₁ : ContDiffOn ℝ 1 F₁ U := by
    rw [show (1 : ℕ∞ω) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun p hp => (hD₁ p hp).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr (hC₂.congr fun p hp => (hD₁ p hp).fderiv)⟩
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨fun p hp => (hD₀ p hp).differentiableAt.differentiableWithinAt,by simp,
    hC₁.congr fun p hp => (hD₀ p hp).fderiv⟩

private theorem bilinear_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hB : ‖B‖ ≤ 1) {f g : E → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {x : E} {k A D : ℝ} (hk : 0 ≤ k) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hf' : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f x‖ ≤ A*k^i)
    (hg' : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i g x‖ ≤ D*k^i)
    {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun p => B (f p) (g p)) x‖ ≤ 4*A*D*k^n := by
  refine (B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x (by exact_mod_cast hn) hB).trans ?_
  have hsum : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = (2 : ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(A*D*k^n) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa using Finset.mem_range.mp hi
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul (hf' i (hin.trans hn)) (hg' (n-i) (by omega))
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show (A*k^i)*(D*k^(n-i)) = A*D*(k^i*k^(n-i)) by ring,
        ← pow_add,Nat.add_sub_of_le hin]
    _ = (2 : ℝ)^n*(A*D*k^n) := by rw [← Finset.sum_mul,hsum]
    _ ≤ 4*A*D*k^n := by
      rw [show 4*A*D*k^n = 4*(A*D*k^n) by ring]
      exact mul_le_mul_of_nonneg_right (by
        calc
          (2:ℝ)^n ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hn
          _ = 4 := by norm_num) (by positivity)

/-- An error of order `k⁻³` in normalized modes, with one power of `k`
per observation derivative, gives an absolutely integrable covariance
error through two joint derivatives. The covariance density includes its
`k⁻¹` normalization and is integrated against Lebesgue measure on `(1,∞)`. -/
theorem trialWave_covariance_error_tail_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hB : ‖B‖ ≤ 1) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    {w z w₀ z₀ : ℝ → E → ℂ}
    (hsmooth : ∀ k > 1, ContDiff ℝ 2 (w k) ∧ ContDiff ℝ 2 (z k) ∧
      ContDiff ℝ 2 (w₀ k) ∧ ContDiff ℝ 2 (z₀ k))
    (hjets : ∀ k > 1, ∀ p ∈ U, ∀ n : ℕ, n ≤ 2 →
      ‖iteratedFDeriv ℝ n (w₀ k) p‖ ≤ M*k^n ∧ ‖iteratedFDeriv ℝ n (z k) p‖ ≤ M*k^n ∧
      ‖iteratedFDeriv ℝ n (w k-w₀ k) p‖ ≤ (D/k^3)*k^n ∧
      ‖iteratedFDeriv ℝ n (z k-z₀ k) p‖ ≤ (D/k^3)*k^n) :
    let T (k : ℝ) (p : E) := k⁻¹ * (B (w k p) (z k p) - B (w₀ k p) (z₀ k p))
    (∀ p ∈ U, AEStronglyMeasurable (fun k => T k p) (volume.restrict (Ioi 1)) ∧
      AEStronglyMeasurable (fun k => fderiv ℝ (T k) p) (volume.restrict (Ioi 1)) ∧
      AEStronglyMeasurable (fun k => fderiv ℝ (fderiv ℝ (T k)) p) (volume.restrict (Ioi 1))) →
    ContDiffOn ℝ 2 (fun p => ∫ k in Ioi (1:ℝ), T k p) U := by
  intro T hmeas
  let bound (k : ℝ) := (8*M*D)*(k^2)⁻¹
  have hint : Integrable bound (volume.restrict (Ioi 1)) := by
    have hr : IntegrableOn (fun k : ℝ => k ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    simpa only [bound,Real.rpow_neg_eq_inv_rpow,show (2:ℝ) = ((2:ℕ) : ℝ) from rfl,
      Real.rpow_natCast,inv_pow] using hr.const_mul (8*M*D)
  have hsplit (k : ℝ) : T k = fun p => k⁻¹ •
      (B ((w k-w₀ k) p) (z k p) + B (w₀ k p) ((z k-z₀ k) p)) := by
    funext p
    simp only [T,smul_eq_mul,Pi.sub_apply,map_sub,sub_apply]
    ring
  have hs (k : ℝ) (hk : 1 < k) : ContDiff ℝ 2 (T k) := by
    obtain ⟨hw,hz,hw₀,hz₀⟩ := hsmooth k hk
    rw [hsplit]
    exact (((B.contDiff.comp (hw.sub hw₀)).clm_apply hz).add
      ((B.contDiff.comp hw₀).clm_apply (hz.sub hz₀))).const_smul _
  have hbound (k : ℝ) (hk : 1 < k) (p : E) (hp : p ∈ U) (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n (T k) p‖ ≤ bound k := by
    obtain ⟨hw,hz,hw₀,hz₀⟩ := hsmooth k hk
    let f (q : E) := B ((w k-w₀ k) q) (z k q)
    let g (q : E) := B (w₀ k q) ((z k-z₀ k) q)
    have hf : ContDiff ℝ 2 f := (B.contDiff.comp (hw.sub hw₀)).clm_apply hz
    have hg : ContDiff ℝ 2 g := (B.contDiff.comp hw₀).clm_apply (hz.sub hz₀)
    have hk₀ : 0 < k := zero_lt_one.trans hk
    have hC : 0 ≤ D/k^3 := by positivity
    have hfn := bilinear_jet_bound hB (hw.sub hw₀) hz hk₀.le hC hM
      (fun i hi => (hjets k hk p hp i hi).2.2.1) (fun i hi => (hjets k hk p hp i hi).2.1) hn
    have hgn := bilinear_jet_bound hB hw₀ (hz.sub hz₀) hk₀.le hM hC
      (fun i hi => (hjets k hk p hp i hi).1) (fun i hi => (hjets k hk p hp i hi).2.2.2) hn
    have hn' : (n : ℕ∞ω) ≤ 2 := by exact_mod_cast hn
    rw [show T k = fun q => k⁻¹ • (f q+g q) from hsplit k,
      iteratedFDeriv_const_smul_apply' ((hf.add hg).of_le hn').contDiffAt]
    change ‖k⁻¹ • iteratedFDeriv ℝ n (f+g) p‖ ≤ _
    rw [iteratedFDeriv_add_apply (hf.of_le hn').contDiffAt (hg.of_le hn').contDiffAt,
      norm_smul,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfn hgn))
      (by positivity)).trans ?_
    have hpow : k^n ≤ k^2 := pow_le_pow_right₀ hk.le hn
    calc
      _ = (8*M*D/k^4)*k^n := by field_simp; ring
      _ ≤ (8*M*D/k^4)*k^2 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = bound k := by dsimp [bound]; field_simp
  refine trialWave_integral_contDiff_two hU ?_ hint hint hint ?_ hmeas
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with k hk
    exact (hs k hk).contDiffOn
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with k hk
    intro p hp
    refine ⟨by simpa using hbound k hk p hp 0 (by decide),
      by simpa using hbound k hk p hp 1 (by decide),?_⟩
    rw [← norm_iteratedFDeriv_one (fderiv ℝ (T k)),norm_iteratedFDeriv_fderiv]
    exact hbound k hk p hp 2 (by decide)

end QG.Scalar.Barriers
