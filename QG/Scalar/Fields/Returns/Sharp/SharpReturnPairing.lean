import QG.Scalar.Fields.Returns.Sharp.SharpReturnOscillation
import QG.Scalar.Fields.Returns.Sharp.SharpClosingReturns
import QG.Scalar.Fields.Returns.Sharp.SharpRowBin

/-! A lower matrix element for the two-kick return from the centered row
wait and the annular tests. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ComplexConjugate Interval

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert}

private theorem return_projection_sum (B : Spectrum H) (a : ℝ) (v : H.E) :
    B.P (Iic a) v + B.P (Ioi a) v = v := by
  let p := indBB (s := Iic a) measurableSet_Iic
  let q := indBB (s := Ioi a) measurableSet_Ioi
  have h : ind (Iic a) + ind (Ioi a) = 1 := by
    funext e
    by_cases he : e ≤ a <;> simp [ind, he, lt_of_not_ge]
  have hsum : B.bounded (ind (Iic a) + ind (Ioi a)) v =
      B.bounded (ind (Iic a)) v + B.bounded (ind (Ioi a)) v := by
    let := (fromSpectral B).finite v
    rw [boundedEval B (bbAdd p q), boundedEval B p, boundedEval B q]
    exact ((fromSpectral B).repr v).add (bbLp _ p) (bbLp _ q)
  rw [h, boundedOne B, boundedInd B measurableSet_Iic, boundedInd B measurableSet_Ioi] at hsum
  exact hsum.symm

private theorem return_wait_norm (B : Spectrum H) (t : ℝ) (v : H.E) :
    ‖B.bounded (wave t) v‖ = ‖v‖ := by
  let U := unitaryPhase B (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  exact U.norm_map v

private theorem return_wait_continuous (B : Spectrum H) (v : H.E) :
    Continuous (fun t : ℝ => B.bounded (wave t) v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine boundedTendsto B waveBB (waveBB t) v (C := 1) ?_ ?_
  · exact Eventually.of_forall fun s => ae_of_all _ fun e => (waveNorm s e).le
  · exact ae_of_all _ fun e =>
      (show Continuous (fun s : ℝ => wave s e) by unfold wave; fun_prop).tendsto t

/-- The centered overlap on a compact duration interval has a pointwise
lower bound somewhere in that interval. The error from both the original
row wait and the low spectrum is in the Hilbert norm. Only the high
remainder needs averaging. -/
theorem sharpReturn_pairing_in_interval (B : Spectrum H) {L a c d : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hcd : c < d)
    (v ξ : H.E) {β δ ε η M₀ M₁ : ℝ} (hβ : 0 ≤ β)
    {f : ℝ → H.E} {F F' : ℝ → H.E} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc c d)) (hψpos : ∀ t ∈ Icc c d, 0 ≤ ψ t)
    (hF : ∀ t, F t = (ψ t : ℂ) • f t)
    (hderiv : ∀ t ∈ Icc c d, HasDerivAt F (F' t) t)
    (hF' : ContinuousOn F' (Icc c d)) (hM₁ : ∀ t ∈ Icc c d, ‖F' t‖ ≤ M₁)
    (hc : F c = 0) (hd : F d = 0)
    (hM₀ : ∀ t ∈ Icc c d, ‖f t‖ ≤ M₀)
    (hpos : ∀ t ∈ Icc c d, 2*δ ≤ β * (⟪f t,v⟫_ℂ).re)
    (hwait : ∀ t ∈ Icc c d,
      ‖B.bounded (wave (-(L*t))) v - wave (-(L*t)) a • v‖ ≤ ε)
    (hlow : ‖B.P (Iic (2*a)) ξ‖ ≤ η) (herrors : M₀ * (β*ε+η) ≤ δ/2)
    (hgap : (d-c) * (M₁ * ((L*a)⁻¹ * ‖ξ‖)) < δ/2 * (∫ t in c..d, ψ t)) :
    ∃ t ∈ Icc c d, δ ≤ ‖⟪f t,B.bounded (wave (-(L*t))) ((β : ℂ) • v + ξ)⟫_ℂ‖ := by
  let W (t : ℝ) := B.bounded (wave (-(L*t)))
  let Plo := B.P (Iic (2*a)) ξ
  let Phi := B.P (Ioi (2*a)) ξ
  let high (t : ℝ) : ℂ := wave (L*t) a * ⟪f t,W t Phi⟫_ℂ
  let weighted (t : ℝ) : ℂ := wave (L*t) a * ⟪F t,W t Phi⟫_ℂ
  have hweighted (t : ℝ) : weighted t = (ψ t : ℂ) * high t := by
    simp only [weighted, high, hF t, inner_smul_left, Complex.conj_ofReal]
    ring
  have hcW : Continuous (fun t => W t Phi) :=
    (return_wait_continuous B Phi).comp (by fun_prop)
  have hFCont : ContinuousOn F (Icc c d) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hweightedCont : ContinuousOn weighted (Icc c d) := by
    have hphase : Continuous (fun t : ℝ => wave (L*t) a) := by unfold wave; fun_prop
    exact hphase.continuousOn.mul (hFCont.inner hcW.continuousOn)
  have hbound := centredHighReturn_bound B hL ha ξ hcd.le hderiv hF' hM₁ hc hd
  change ‖∫ t in c..d, weighted t‖ ≤ _ at hbound
  by_contra! hsmall
  have hhi (t : ℝ) (ht : t ∈ Icc c d) : (high t).re ≤ -δ/2 := by
    let rem := W t v - wave (-(L*t)) a • v
    let err := wave (L*t) a * ⟪f t,(β : ℂ) • rem + W t Plo⟫_ℂ
    have hrem : ‖rem‖ ≤ ε := hwait t ht
    have hlo : ‖W t Plo‖ ≤ η := (return_wait_norm B _ Plo).trans_le hlow
    have herr : ‖err‖ ≤ δ/2 := by
      have hV : ‖(β : ℂ) • rem + W t Plo‖ ≤ β*ε+η := by
        apply (norm_add_le _ _).trans
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
        exact add_le_add (mul_le_mul_of_nonneg_left hrem hβ) hlo
      dsimp only [err]
      rw [norm_mul, waveNorm, one_mul]
      exact ((norm_inner_le_norm _ _).trans (mul_le_mul (hM₀ t ht) hV
        (norm_nonneg _) ((norm_nonneg _).trans (hM₀ t ht)))).trans herrors
    have hsum : Plo + Phi = ξ := return_projection_sum B (2*a) ξ
    have hphase : wave (L*t) a * wave (-(L*t)) a = 1 := by
      rw [← Pi.mul_apply, ← waveAdd, add_neg_cancel, waveZero, Pi.one_apply]
    have hexp : wave (L*t) a * ⟪f t,W t ((β : ℂ) • v + ξ)⟫_ℂ =
        (β : ℂ) * ⟪f t,v⟫_ℂ + high t + err := by
      have he : W t ((β : ℂ) • v + ξ) =
          (β : ℂ) • (wave (-(L*t)) a • v) + W t Phi + ((β : ℂ) • rem + W t Plo) := by
        rw [← hsum, map_add, map_smul, map_add]
        simp only [rem, smul_sub]
        abel
      rw [he]
      simp only [high, err, inner_add_right, inner_smul_right]
      linear_combination ((β : ℂ) * ⟪f t,v⟫_ℂ) * hphase
    have hz : (wave (L*t) a * ⟪f t,W t ((β : ℂ) • v + ξ)⟫_ℂ).re < δ := by
      apply (Complex.re_le_norm _).trans_lt
      rw [norm_mul, waveNorm, one_mul]
      exact hsmall t ht
    have herr' : -δ/2 ≤ err.re := by
      have hn := Complex.re_le_norm (-err)
      rw [Complex.neg_re, norm_neg] at hn
      linarith
    rw [hexp, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hz
    linarith [hpos t ht]
  have hweightedInt : IntervalIntegrable weighted volume c d :=
    hweightedCont.intervalIntegrable_of_Icc hcd.le
  have hreal : (∫ t in c..d, (weighted t).re) = (∫ t in c..d, weighted t).re :=
    intervalIntegral.intervalIntegral_re hweightedInt
  have hupper : (∫ t in c..d, weighted t).re ≤ -δ/2 * (∫ t in c..d, ψ t) := by
    rw [← hreal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hcd.le
      ((Complex.continuous_re.comp_continuousOn hweightedCont).intervalIntegrable_of_Icc hcd.le)
      ((continuousOn_const.mul hψ).intervalIntegrable_of_Icc hcd.le) ?_
    intro t ht
    rw [hweighted, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm (-δ/2)]
    exact mul_le_mul_of_nonneg_left (hhi t ht) (hψpos t ht)
  have hrealNeg := Complex.re_le_norm (-(∫ t in c..d, weighted t))
  rw [Complex.neg_re, norm_neg] at hrealNeg
  linarith [hbound.trans_lt hgap]

end QG.Scalar.Fields
