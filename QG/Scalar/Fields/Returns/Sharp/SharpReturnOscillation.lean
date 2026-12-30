import QG.Spectral.Translations
import QG.Spectral.Calculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Weak time suppression of the high spectral contribution to the return. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Interval

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Recognition QG.Spectral

variable {H : Hilbert}

private theorem waveGroup_norm (B : Spectrum H) (t : ℝ) (v : H.E) :
    ‖B.bounded (wave t) v‖ = ‖v‖ := by
  let U := unitaryPhase B (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  exact U.norm_map v

private theorem waveGroup_continuous (B : Spectrum H) (v : H.E) :
    Continuous (fun t : ℝ => B.bounded (wave t) v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine boundedTendsto B waveBB (waveBB t) v (C := 1) ?_ ?_
  · exact Eventually.of_forall fun s => ae_of_all _ fun e => (waveNorm s e).le
  · exact ae_of_all _ fun e =>
      (show Continuous (fun s : ℝ => wave s e) by unfold wave; fun_prop).tendsto t

private theorem waveGroup_derivative (B : Spectrum H) {v w : H.E}
    (h : Graph B.operator v w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => B.bounded (wave s) v) (Complex.I • B.bounded (wave t) w) t := by
  have hg : Graph B.operator (B.bounded (wave t) v) (B.bounded (wave t) w) := by
    change Graph (B.mult freq) _ _
    exact boundedPreserves freqMeas (waveBB t) h
  let U (t : ℝ) := unitaryPhase B (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hd := derivGraph B (U := U) (fun _ _ => rfl) _ _ hg
  change HasDerivAt (fun s => B.bounded (wave s) (B.bounded (wave t) v))
    (Complex.I • B.bounded (wave t) w) 0 at hd
  have hAdd (s : ℝ) : B.bounded (wave s) (B.bounded (wave t) v) =
      B.bounded (wave (t + s)) v := by
    rw [boundedMul B (waveBB s) (waveBB t), waveAdd, mul_comm]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [hAdd, zero_add, add_zero] using hd

private theorem gapInverse (B : Spectrum H) {S : Set ℝ} (hS : MeasurableSet S)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ e ∈ S, Δ ≤ |e|) (v : H.E) :
    ∃ u, Graph B.operator u (B.P S v) ∧ ‖u‖ ≤ Δ⁻¹ * ‖v‖ := by
  let g : ℝ → ℂ := S.indicator fun e => (freq e)⁻¹
  have hg (e : ℝ) : ‖g e‖ ≤ Δ⁻¹ := by
    by_cases he : e ∈ S
    · change ‖(S.indicator fun x => (freq x)⁻¹) e‖ ≤ _
      rw [indicator_of_mem he, norm_inv, freq, Complex.norm_real, Real.norm_eq_abs]
      exact (inv_le_inv₀ (hΔ.trans_le (hgap e he)) hΔ).mpr (hgap e he)
    · change ‖(S.indicator fun x => (freq x)⁻¹) e‖ ≤ _
      rw [indicator_of_notMem he, norm_zero]
      exact inv_nonneg.mpr hΔ.le
  have hb : IsBoundedBorel g := ⟨(freqMeas.inv).indicator hS, Δ⁻¹, hg⟩
  have he : freq * g = ind S := by
    funext e
    change freq e * g e = ind S e
    by_cases hx : e ∈ S
    · have hne : freq e ≠ 0 := by
        have hp := hΔ.trans_le (hgap e hx)
        intro h
        have hz : e = 0 := Complex.ofReal_eq_zero.mp h
        simp [hz] at hp
      simp [g, ind, hx, hne]
    · simp [g, ind, hx]
  refine ⟨B.bounded g v, ?_, ?_⟩
  · have hfg : IsBoundedBorel (freq * g) := he ▸ indBB hS
    have h := multOnBounded B freqMeas hb hfg v
    rwa [he, boundedInd B hS] at h
  · exact ((B.bounded g).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (boundedNorm B hb (inv_nonneg.mpr hΔ.le) hg) (norm_nonneg _))

/-- On a spectral set with a positive frequency gap, pairing the evolving
projection with a continuously differentiable test vanishing at both
endpoints costs one inverse power of the gap. -/
theorem spectralGapPairIntegral_bound (B : Spectrum H) {S : Set ℝ} (hS : MeasurableSet S)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ e ∈ S, Δ ≤ |e|) (v : H.E)
    {c d M : ℝ} (hcd : c ≤ d)
    {f f' : ℝ → H.E} (hf : ∀ t ∈ Icc c d, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc c d)) (hM : ∀ t ∈ Icc c d, ‖f' t‖ ≤ M)
    (hc : f c = 0) (hd : f d = 0) :
    ‖∫ t in c..d, ⟪f t, B.bounded (wave t) (B.P S v)⟫_ℂ‖ ≤
      (d - c) * (M * (Δ⁻¹ * ‖v‖)) := by
  obtain ⟨u, hu, hnorm⟩ := gapInverse B hS hΔ hgap v
  let g (t : ℝ) : ℂ := ⟪f t, B.bounded (wave t) (B.P S v)⟫_ℂ
  let k (t : ℝ) : ℂ := ⟪f' t, B.bounded (wave t) u⟫_ℂ
  have hDeriv (t : ℝ) (ht : t ∈ Icc c d) :
      HasDerivAt (fun t => ⟪f t, B.bounded (wave t) u⟫_ℂ) (Complex.I * g t + k t) t := by
    simpa only [g, k, inner_smul_right] using (hf t ht).inner ℂ (waveGroup_derivative B hu t)
  have hg : IntervalIntegrable g volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    have hfc : ContinuousOn f (Icc c d) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
    exact hfc.inner (waveGroup_continuous B _).continuousOn
  have hk : IntervalIntegrable k volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    exact hf'.inner (waveGroup_continuous B u).continuousOn
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hDeriv t (uIcc_of_le hcd ▸ ht)) ((hg.const_mul Complex.I).add hk)
  rw [intervalIntegral.integral_add (hg.const_mul Complex.I) hk,
    intervalIntegral.integral_const_mul, hc, hd, inner_zero_left, inner_zero_left, sub_self] at he
  have hh : Complex.I * (∫ t in c..d, g t) = -(∫ t in c..d, k t) := eq_neg_of_add_eq_zero_left he
  have hnk : ‖(∫ t in c..d, g t)‖ = ‖∫ t in c..d, k t‖ := by
    simpa only [norm_mul, Complex.norm_I, one_mul, norm_neg] using congrArg norm hh
  rw [show (∫ t in c..d, ⟪f t, B.bounded (wave t) (B.P S v)⟫_ℂ) = ∫ t in c..d, g t by rfl, hnk]
  have hub (t : ℝ) (ht : t ∈ Ι c d) : ‖k t‖ ≤ M * (Δ⁻¹ * ‖v‖) := by
    have ht' : t ∈ Icc c d := uIcc_of_le hcd ▸ uIoc_subset_uIcc ht
    have hM' := hM t ht'
    calc
      ‖k t‖ ≤ ‖f' t‖ * ‖B.bounded (wave t) u‖ := norm_inner_le_norm _ _
      _ ≤ M * (Δ⁻¹ * ‖v‖) := by
        rw [waveGroup_norm]
        exact mul_le_mul hM' hnorm (norm_nonneg _) ((norm_nonneg _).trans hM')
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd), mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hub

/-- The rephased complementary term from the initial spectrum above (2a).
The gap after the rephasing is (La). -/
theorem centredHighReturn_bound (B : Spectrum H) {L a : ℝ}
    (hL : 0 < L) (ha : 0 < a) (v : H.E)
    {c d M : ℝ} (hcd : c ≤ d)
    {f f' : ℝ → H.E} (hf : ∀ t ∈ Icc c d, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc c d)) (hM : ∀ t ∈ Icc c d, ‖f' t‖ ≤ M)
    (hc : f c = 0) (hd : f d = 0) :
    ‖∫ t in c..d, wave (L * t) a *
        ⟪f t, B.bounded (wave (-(L * t))) (B.P (Ioi (2 * a)) v)⟫_ℂ‖ ≤
      (d - c) * (M * ((L * a)⁻¹ * ‖v‖)) := by
  let q (e : ℝ) := L * (a - e)
  have hq : Measurable q := by unfold q; fun_prop
  let A : Spectrum H := (marginal B hq).spectral
  let S : Set ℝ := Iio (-(L * a))
  have hgap (x : ℝ) (hx : x ∈ S) : L * a ≤ |x| := by
    have hn : x < -(L * a) := hx
    rw [abs_of_neg (hn.trans (neg_neg_of_pos (mul_pos hL ha)))]
    linarith
  have hproj : A.P S = B.P (Ioi (2 * a)) := by
    change B.P (q ⁻¹' S) = _
    congr 1
    ext e
    change L * (a - e) < -(L * a) ↔ 2 * a < e
    rw [← mul_neg, mul_lt_mul_iff_right₀ hL]
    constructor <;> intro h <;> linarith
  have he (t : ℝ) : wave t ∘ q = wave (L * t) a • wave (-(L * t)) := by
    funext e
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, wave, q, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hW (t : ℝ) (w : H.E) :
      A.bounded (wave t) w = wave (L * t) a • B.bounded (wave (-(L * t))) w := by
    change (marginal B hq).spectral.bounded (wave t) w = _
    rw [marginalBounded B hq (waveBB t), he]
    let := (fromSpectral B).finite w
    rw [boundedEval B (bbSmul _ (waveBB _)), boundedEval B (waveBB _)]
    exact ((fromSpectral B).repr w).smul _ (bbLp _ (waveBB _))
  have h := spectralGapPairIntegral_bound A (S := S) measurableSet_Iio (mul_pos hL ha)
    hgap v hcd hf hf' hM hc hd
  simpa only [hW, hproj, inner_smul_right] using h

/-- Uniform annular test-derivative and incoming norm bounds yield weak
time convergence of the high complement at each fixed (L>0). -/
theorem centredHighReturn_tendsto_zero (B : Spectrum H) {L : ℝ} (hL : 0 < L)
    {c d M C : ℝ} (hcd : c ≤ d)
    {v : ℝ → H.E} (hv : ∀ a, ‖v a‖ ≤ C)
    {f f' : ℝ → ℝ → H.E}
    (hf : ∀ a t, t ∈ Icc c d → HasDerivAt (f a) (f' a t) t)
    (hf' : ∀ a, ContinuousOn (f' a) (Icc c d))
    (hM : ∀ a t, t ∈ Icc c d → ‖f' a t‖ ≤ M)
    (hc : ∀ a, f a c = 0) (hd : ∀ a, f a d = 0) :
    Tendsto (fun a => ∫ t in c..d, wave (L * t) a *
        ⟪f a t, B.bounded (wave (-(L * t))) (B.P (Ioi (2 * a)) (v a))⟫_ℂ)
      atTop (𝓝 (0 : ℂ)) := by
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM 0 c ⟨le_rfl, hcd⟩)
  have hT : Tendsto (fun a : ℝ => (d - c) * (M * ((L * a)⁻¹ * C))) atTop (𝓝 0) := by
    have hLtop : Tendsto (fun a : ℝ => L * a) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hL).mpr tendsto_id
    simpa only [zero_mul, mul_zero, Function.comp_apply] using
      (((tendsto_inv_atTop_zero.comp hLtop).mul_const C).const_mul M).const_mul (d - c)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hT
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (centredHighReturn_bound B hL ha (v a) hcd (hf a) (hf' a) (hM a) (hc a) (hd a)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv a)
      (inv_nonneg.mpr (mul_nonneg hL.le ha.le))) hMn) (sub_nonneg.mpr hcd))

/-- Weak suppression against every scalar (C^1) time test that vanishes at
the ends of the interval. The annular bra and its derivative can vary with
the high-row parameter, with uniform Hilbert norm bounds. -/
theorem centredHighReturn_weak (B : Spectrum H) {L : ℝ} (hL : 0 < L)
    {c d M₀ M₁ C : ℝ} (hcd : c ≤ d) {v : ℝ → H.E} (hv : ∀ a, ‖v a‖ ≤ C)
    {f f' : ℝ → ℝ → H.E}
    (hf : ∀ a t, t ∈ Icc c d → HasDerivAt (f a) (f' a t) t)
    (hf' : ∀ a, ContinuousOn (f' a) (Icc c d))
    (hM₀ : ∀ a t, t ∈ Icc c d → ‖f a t‖ ≤ M₀)
    (hM₁ : ∀ a t, t ∈ Icc c d → ‖f' a t‖ ≤ M₁)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : ψ c = 0) (hψd : ψ d = 0) :
    Tendsto (fun a => ∫ t in c..d, (ψ t : ℂ) * (wave (L * t) a *
        ⟪f a t, B.bounded (wave (-(L * t))) (B.P (Ioi (2 * a)) (v a))⟫_ℂ))
      atTop (𝓝 (0 : ℂ)) := by
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.bddAbove_image hψ.continuous.norm.continuousOn
  obtain ⟨D₁, hD₁⟩ := isCompact_Icc.bddAbove_image hψ'.norm.continuousOn
  let g (a t : ℝ) := ψ t • f a t
  let g' (a t : ℝ) := ψ t • f' a t + deriv ψ t • f a t
  have hD (a t : ℝ) (ht : t ∈ Icc c d) : HasDerivAt (g a) (g' a t) t :=
    ((hψ.differentiable (by norm_num) t).hasDerivAt).smul (hf a t ht)
  have hG (a : ℝ) : ContinuousOn (g' a) (Icc c d) :=
    (hψ.continuous.continuousOn.smul (hf' a)).add
      (hψ'.continuousOn.smul fun t ht => (hf a t ht).continuousAt.continuousWithinAt)
  have hB (a t : ℝ) (ht : t ∈ Icc c d) : ‖g' a t‖ ≤ D₀ * M₁ + D₁ * M₀ := by
    have h₀ : ‖ψ t‖ ≤ D₀ := hD₀ ⟨t, ht, rfl⟩
    have h₁ : ‖deriv ψ t‖ ≤ D₁ := hD₁ ⟨t, ht, rfl⟩
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul h₀ (hM₁ a t ht) (norm_nonneg _) ((norm_nonneg _).trans h₀))
        (mul_le_mul h₁ (hM₀ a t ht) (norm_nonneg _) ((norm_nonneg _).trans h₁)))
  have h := centredHighReturn_tendsto_zero B hL hcd hv hD hG hB
    (fun a => by simp [g, hψc]) (fun a => by simp [g, hψd])
  apply h.congr
  intro a
  apply intervalIntegral.integral_congr
  intro t _
  change wave (L * t) a *
    ⟪(ψ t : ℂ) • f a t, B.bounded (wave (-(L * t))) (B.P (Ioi (2 * a)) (v a))⟫_ℂ = _
  rw [inner_smul_left, Complex.conj_ofReal]
  ring

end QG.Scalar.Fields
