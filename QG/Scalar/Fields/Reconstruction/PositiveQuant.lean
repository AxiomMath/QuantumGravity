import QG.ScalarModel.StressSource
import QG.Scalar.Fields.Reconstruction.RankTests
import QG.Scalar.Fields.Operators.Continuity
import QG.Boson.LegActions
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The finite-rank physical Weyl integral in the positive quantization. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Fields
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {n : ℕ}

private def rankCoordinates : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ _

private theorem fourierWeight_schwartz {A : (Fin n → ℝ) → ℝ}
    (hA : HasCompactSupport A) (hs : ∀ k : ℕ, ContDiff ℝ k A) :
    ∃ F : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∀ ξ, fourierWeight A ξ =
        ((2 * Real.pi : ℝ) ^ n : ℝ)⁻¹ • F ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ξ)) ∧
      ∀ u, (𝓕⁻ F) (WithLp.toLp 2 u) = (A u : ℂ) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := rankCoordinates
  let B : EuclideanSpace ℝ (Fin n) → ℂ := fun z => (A (e z) : ℂ)
  have hcont : ContDiff ℝ ∞ A := contDiff_infty.mpr hs
  have hB : ContDiff ℝ ∞ B := Complex.ofRealCLM.contDiff.comp (hcont.comp e.contDiff)
  have hBc : HasCompactSupport B := by
    have h := hA.comp_homeomorph e.toHomeomorph
    apply h.mono
    intro z hz
    change (A (e z) : ℂ) ≠ 0 at hz
    exact fun hzero => hz (by rw [show A (e z) = 0 from hzero]; simp)
  let S := hBc.toSchwartzMap hB
  refine ⟨𝓕 S, ?_, ?_⟩
  swap
  · intro u
    rw [FourierTransform.fourierInv_fourier_eq]
    rfl
  intro ξ
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hphase (z : EuclideanSpace ℝ (Fin n)) :
      -2 * Real.pi * ⟪z, (2 * Real.pi)⁻¹ • WithLp.toLp 2 ξ⟫_ℝ =
        -(∑ i, ξ i * e z i) := by
    rw [real_inner_smul_right]
    have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, show (-2 : ℝ) * Real.pi = -(2 * Real.pi) by ring,
      neg_mul, mul_inv_cancel₀ hπ, neg_one_mul]
    congr 1
  have hi : (∫ z : EuclideanSpace ℝ (Fin n),
        Complex.exp (↑(-2 * Real.pi * ⟪z, (2 * Real.pi)⁻¹ • WithLp.toLp 2 ξ⟫_ℝ) *
          Complex.I) • S z) = ∫ z : Fin n → ℝ, A z * cis (-(∑ i, ξ i * z i)) := by
    rw [← hm.integral_comp']
    apply integral_congr_ae
    filter_upwards with z
    rw [hphase]
    change Complex.exp (↑(-(∑ i, ξ i * e z i)) * Complex.I) * (A (e z) : ℂ) =
      (A (e z) : ℂ) * Complex.exp (Complex.I * ↑(-(∑ i, ξ i * e z i)))
    rw [mul_comm _ Complex.I, mul_comm]
  rw [hi, fourierWeight, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_inv_mul]

/-- The exact normalizing constant and frequency convention give an integrable weight. -/
theorem fourierWeight_integrable {A : (Fin n → ℝ) → ℝ}
    (hA : HasCompactSupport A) (hs : ∀ k : ℕ, ContDiff ℝ k A) :
    Integrable (fourierWeight A) := by
  obtain ⟨F, hF, _⟩ := fourierWeight_schwartz hA hs
  have hπ : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by positivity
  rw [funext hF]
  exact ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_of_integrable
    (F.integrable.comp_smul hπ)).smul ((2 * Real.pi : ℝ) ^ n)⁻¹

/-- Fourier inversion in the unscaled rank variables and the exact convention. -/
theorem fourierWeight_inversion {A : (Fin n → ℝ) → ℝ}
    (hA : HasCompactSupport A) (hs : ∀ k : ℕ, ContDiff ℝ k A) (u : Fin n → ℝ) :
    (∫ ξ, fourierWeight A ξ * cis (∑ i, ξ i * u i)) = (A u : ℂ) := by
  obtain ⟨F, hF, hInv⟩ := fourierWeight_schwartz hA hs
  let V := EuclideanSpace ℝ (Fin n)
  let s : ℝ := 2 * Real.pi
  let p : V := WithLp.toLp 2 u
  let G (v : V) : ℂ := Complex.exp (↑(s * ⟪v, p⟫_ℝ) * Complex.I) • F v
  have hs0 : 0 < s := by positivity
  have hG : (∫ v, G v) = (A u : ℂ) := by
    rw [← hInv u, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hscale : (∫ v : V, G (s⁻¹ • v)) = s ^ n • ∫ v, G v := by
    rw [Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hs0 _)]
  have hm := PiLp.volume_preserving_toLp (Fin n)
  have hcomp : (∫ ξ : Fin n → ℝ, G (s⁻¹ • WithLp.toLp 2 ξ)) = ∫ v : V, G (s⁻¹ • v) :=
    hm.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun v : V => G (s⁻¹ • v))
  calc
    _ = (s ^ n)⁻¹ • ∫ ξ : Fin n → ℝ, G (s⁻¹ • WithLp.toLp 2 ξ) := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [hF]
      dsimp only [G]
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
      have hpair : ⟪(WithLp.toLp 2 ξ : V), p⟫_ℝ = ∑ i, ξ i * u i := by
        simp [p, PiLp.inner_apply, mul_comm]
      rw [hpair, cis, mul_comm Complex.I]
      simp only [Complex.real_smul, smul_eq_mul]
      ring
    _ = (A u : ℂ) := by
      rw [hcomp, hscale, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hs0.ne'), one_smul, hG]

private theorem fourierWeight_continuous {A : (Fin n → ℝ) → ℝ}
    (hA : HasCompactSupport A) (hs : ∀ k : ℕ, ContDiff ℝ k A) :
    Continuous (fourierWeight A) := by
  obtain ⟨F, hF, _⟩ := fourierWeight_schwartz hA hs
  rw [funext hF]
  exact (F.continuous.comp
    (rankCoordinates.symm.continuous.const_smul ((2 * Real.pi)⁻¹))).const_smul
      ((2 * Real.pi : ℝ) ^ n)⁻¹

private def rankLinear (c : Constants) (b : ℕ → Amp) : (Fin n → ℝ) →ₗ[ℝ] Amp where
  toFun := rankTest c b
  map_add' ξ ζ := by
    simp only [rankTest, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t ξ := by
    simp only [rankTest, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

private def responseLinear (L : ℝ) : Amp →ₗ[ℝ] Amp where
  toFun := responseProbe L
  map_add' f g := by
    funext k i
    simp only [responseProbe, dilate, Pi.smul_apply, Pi.add_apply, mul_add, smul_add]
  map_smul' t f := by
    funext k i
    simp only [responseProbe, dilate, Pi.smul_apply, Complex.real_smul, mul_left_comm,
      RingHom.id_apply]

private theorem ampLp_comp_continuous (F : (Fin n → ℝ) →ₗ[ℝ] Amp)
    (hF : ∀ ξ, Amplitude (F ξ)) : Continuous (fun ξ => ampLp (F ξ)) := by
  let T : (Fin n → ℝ) →ₗ[ℝ] RealFrameAmbient :=
    { toFun := fun ξ => ampLp (F ξ)
      map_add' := fun ξ ζ => by rw [map_add, ampLp_add (hF ξ) (hF ζ)]
      map_smul' := fun t ξ => by
        have h : ∀ f : Amp, t • f = (t : ℂ) • f := fun f => rfl
        rw [map_smul, h, ampLp_smul _ (hF ξ)]
        rfl }
  exact T.continuous_of_finiteDimensional

private theorem rank_valid {b : ℕ → Amp} (hb : XBasis b) (ξ : Fin n → ℝ) :
    Amplitude (rankTest c b ξ) :=
  (rankTest_probe c hb ξ).1

private theorem response_valid {b : ℕ → Amp} (hb : XBasis b) {L : ℝ} (hL : 0 < L)
    (ξ : Fin n → ℝ) : Amplitude (responseProbe L (rankTest c b ξ)) :=
  line_valid (dilate_valid hL (rank_valid hb ξ)) _

private theorem responseW_continuous (w : Field x) {b : ℕ → Amp} (hb : XBasis b)
    {L : ℝ} (hL : 0 < L) (v : x.H.E) :
    Continuous (fun ξ : Fin n → ℝ => w.W (responseProbe L (rankTest c b ξ)) v) := by
  let F := (responseLinear L).comp (rankLinear (n := n) c b)
  have hF : ∀ ξ, Amplitude (F ξ) := response_valid hb hL
  rw [continuous_iff_seqContinuous]
  intro u ξ hu
  have hLp := ((ampLp_comp_continuous F hF).continuousAt (x := ξ)).tendsto.comp hu
  exact w.strong _ _ ⟨hF ξ, Eventually.of_forall (fun j => hF (u j)),
    (ampLp_tendsto (fun j => hF (u j)) (hF ξ)).mp hLp⟩ v

private theorem rank_norm_continuous {b : ℕ → Amp} (hb : XBasis b) :
    Continuous (fun ξ : Fin n → ℝ => normAmp (rankTest c b ξ)) := by
  have hF : ∀ ξ, Amplitude (rankLinear (n := n) c b ξ) := rank_valid hb
  change Continuous (fun ξ => normAmp (rankLinear c b ξ))
  simpa only [ampLp_norm (hF _)] using (ampLp_comp_continuous _ hF).norm

private theorem fourierWeight_neg (A : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    fourierWeight A (-ξ) = conj (fourierWeight A ξ) := by
  simp only [fourierWeight, map_div₀, map_pow, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, cis, ← Complex.exp_conj]

open Recognition in
private theorem responseW_flip (w : Field x) {b : ℕ → Amp} (hb : XBasis b)
    {L : ℝ} (hL : 0 < L) (ξ : Fin n → ℝ) (u v : x.H.E) :
    ⟪w.W (responseProbe L (rankTest c b ξ)) u, v⟫_ℂ =
      ⟪u, w.W (responseProbe L (rankTest c b (-ξ))) v⟫_ℂ := by
  let F := (responseLinear L).comp (rankLinear (n := n) c b)
  let f := F ξ
  have hf : Amplitude f := response_valid hb hL ξ
  change ⟪w.W f u, v⟫_ℂ = ⟪u, w.W (F (-ξ)) v⟫_ℂ
  have hW : ∀ t z, w.W (t • f) z = (w.Φ f).bounded (wave t) z :=
    (w.physical f hf).1
  have hpos := hW 1 u
  have hneg := hW (-1) v
  rw [one_smul] at hpos
  rw [neg_one_smul] at hneg
  rw [map_neg, hpos, hneg, waveNeg, ← boundedAdj _ (waveBB 1),
    ContinuousLinearMap.adjoint_inner_right]

private def quantWeight (b : ℕ → Amp) (L : ℝ) (A : (Fin n → ℝ) → ℝ)
    (ξ : Fin n → ℝ) : ℂ :=
  fourierWeight A ξ * Real.exp (-normAmp (rankTest c b ξ) ^ 2 / (2 * L ^ 2))

private def quantKernel (w : Field x) (b : ℕ → Amp) (L : ℝ) (A : (Fin n → ℝ) → ℝ)
    (v : x.H.E) (ξ : Fin n → ℝ) : x.H.E :=
  quantWeight (c := c) b L A ξ • w.W (responseProbe L (rankTest c b ξ)) v

private theorem quantWeight_neg {b : ℕ → Amp} (hb : XBasis b)
    (L : ℝ) (A : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    quantWeight (c := c) b L A (-ξ) = conj (quantWeight (c := c) b L A ξ) := by
  have hξ := rank_valid (c := c) hb ξ
  have hneg : rankTest c b (-ξ) = -rankTest c b ξ := (rankLinear c b).map_neg ξ
  have hn : normAmp (-rankTest c b ξ) = normAmp (rankTest c b ξ) := by
    rw [← ampLp_norm (amplitude_neg hξ), ampLp_neg hξ, norm_neg, ampLp_norm hξ]
  simp only [quantWeight, hneg, hn, fourierWeight_neg, map_mul, Complex.conj_ofReal]

private theorem quantKernel_bound (w : Field x) (b : ℕ → Amp) (L : ℝ)
    (A : (Fin n → ℝ) → ℝ) (v : x.H.E) (ξ : Fin n → ℝ) :
    ‖quantKernel w b L A v ξ‖ ≤ ‖fourierWeight A ξ‖ * ‖v‖ := by
  rw [quantKernel, norm_smul, LinearIsometryEquiv.norm_map, quantWeight, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private theorem quantKernel_continuous (w : Field x) {b : ℕ → Amp} (hb : XBasis b)
    {L : ℝ} (hL : 0 < L) {A : (Fin n → ℝ) → ℝ}
    (hA : HasCompactSupport A) (hs : ∀ k : ℕ, ContDiff ℝ k A) (v : x.H.E) :
    Continuous (quantKernel w b L A v) := by
  have hN := rank_norm_continuous (c := c) (n := n) hb
  have hG : Continuous (fun ξ : Fin n → ℝ =>
      Real.exp (-normAmp (rankTest c b ξ) ^ 2 / (2 * L ^ 2))) :=
    Real.continuous_exp.comp ((hN.pow 2).neg.div_const _)
  exact ((fourierWeight_continuous hA hs).mul (Complex.continuous_ofReal.comp hG)).smul
    (responseW_continuous w hb hL v)

/-- A real smooth compactly supported symbol has the prescribed self-adjoint quantization
at every positive scale, with the operator norm bounded by the exact Fourier weight's L¹
norm. -/
theorem positiveQuant_exists (w : Field x) {b : ℕ → Amp} (hb : XBasis b)
    {L : ℝ} (hL : 0 < L) {A : (Fin n → ℝ) → ℝ}
    (hA : HasCompactSupport A) (hs : ∀ k : ℕ, ContDiff ℝ k A) :
    ∃ Q : Op x.H, PositiveQuant w b L A Q ∧ ‖Q‖ ≤ ∫ ξ, ‖fourierWeight A ξ‖ := by
  let K := quantKernel w b L A
  have hL1 := (fourierWeight_integrable hA hs).norm
  have hdom (v : x.H.E) : Integrable (fun ξ => ‖fourierWeight A ξ‖ * ‖v‖) :=
    hL1.mul_const _
  have hK (v : x.H.E) : Integrable (K v) :=
    (hdom v).mono' (quantKernel_continuous w hb hL hA hs v).aestronglyMeasurable
      (Eventually.of_forall (quantKernel_bound w b L A v))
  let T : x.H.E →ₗ[ℂ] x.H.E :=
    { toFun := fun v => ∫ ξ, K v ξ
      map_add' := fun u v => by
        rw [← integral_add (hK u) (hK v)]
        apply integral_congr_ae
        filter_upwards with ξ
        simp only [K, quantKernel, map_add, smul_add]
      map_smul' := fun t v => by
        change (∫ ξ, K (t • v) ξ) = t • ∫ ξ, K v ξ
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards with ξ
        simp only [K, quantKernel, map_smul, smul_comm (quantWeight (c := c) b L A ξ) t] }
  let M : ℝ := ∫ ξ, ‖fourierWeight A ξ‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hT (v : x.H.E) : ‖T v‖ ≤ M * ‖v‖ := by
    change ‖∫ ξ, K v ξ‖ ≤ M * ‖v‖
    simpa only [M, integral_mul_const] using
      norm_integral_le_of_norm_le (hdom v) (Eventually.of_forall (quantKernel_bound w b L A v))
  let Q := T.mkContinuous M hT
  refine ⟨Q, ⟨hA, hs, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_,
      fun v => ⟨hK v, rfl⟩⟩, T.mkContinuous_norm_le hM hT⟩
  intro u v
  change ⟪∫ ξ, K u ξ, v⟫_ℂ = ⟪u, ∫ ξ, K v ξ⟫_ℂ
  calc
    ⟪∫ ξ, K u ξ, v⟫_ℂ = ∫ ξ, ⟪K u ξ, v⟫_ℂ := by
      calc
        _ = conj ⟪v, ∫ ξ, K u ξ⟫_ℂ := (inner_conj_symm _ _).symm
        _ = ∫ ξ, conj ⟪v, K u ξ⟫_ℂ := by rw [← integral_inner (hK u), integral_conj]
        _ = _ := integral_congr_ae (Eventually.of_forall fun ξ => inner_conj_symm _ _)
    _ = ∫ ξ, ⟪u, K v (-ξ)⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [K, quantKernel, inner_smul_left, inner_smul_right, quantWeight_neg hb,
        responseW_flip w hb hL]
    _ = ∫ ξ, ⟪u, K v ξ⟫_ℂ := integral_neg_eq_self (fun ξ => ⟪u, K v ξ⟫_ℂ) volume
    _ = ⟪u, ∫ ξ, K v ξ⟫_ℂ := integral_inner (hK v) u

end QG.Scalar.Fields
