import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialDrift
import QG.Boson.Boost.Jacobian

/-! Localized amplitude motion under a pointwise imaginary diagonal. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

set_option autoImplicit false

variable {S : Set Space3}

private def openingIndicatorValue (hS : MeasurableSet S) (v : RealFrameAmbient) : RealFrameAmbient :=
  ((Lp.memLp v).indicator hS.nullMeasurableSet).toLp (S.indicator v)

private theorem openingIndicatorValue_ae (hS : MeasurableSet S) (v : RealFrameAmbient) :
    openingIndicatorValue hS v =ᵐ[volume] S.indicator v :=
  ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp

private def openingIndicator (hS : MeasurableSet S) : RealFrameAmbient →L[ℂ] RealFrameAmbient := by
  refine LinearMap.mkContinuous
    { toFun := openingIndicatorValue hS
      map_add' := fun u v => ?_
      map_smul' := fun z v => ?_ } 1 ?_
  · apply Lp.ext
    filter_upwards [openingIndicatorValue_ae hS (u + v), openingIndicatorValue_ae hS u,
      openingIndicatorValue_ae hS v, Lp.coeFn_add u v,
      Lp.coeFn_add (openingIndicatorValue hS u) (openingIndicatorValue hS v)] with k ha hu hv huv hs
    change openingIndicatorValue hS (u + v) k = (openingIndicatorValue hS u + openingIndicatorValue hS v) k
    rw [ha, hs, Pi.add_apply, hu, hv]
    by_cases hk : k ∈ S
    · simpa only [indicator_of_mem hk, Pi.add_apply] using huv
    · simp only [indicator_of_notMem hk, add_zero]
  · apply Lp.ext
    filter_upwards [openingIndicatorValue_ae hS (z • v), openingIndicatorValue_ae hS v,
      Lp.coeFn_smul z v, Lp.coeFn_smul z (openingIndicatorValue hS v)] with k hs hv hz hzCut
    change openingIndicatorValue hS (z • v) k = ((RingHom.id ℂ) z • openingIndicatorValue hS v) k
    rw [hs, RingHom.id_apply, hzCut, Pi.smul_apply, hv]
    by_cases hk : k ∈ S
    · simpa only [indicator_of_mem hk, Pi.smul_apply] using hz
    · simp only [indicator_of_notMem hk, smul_zero]
  · intro v
    change ‖openingIndicatorValue hS v‖ ≤ 1 * ‖v‖
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [openingIndicatorValue_ae hS v] with k hk
    rw [hk]
    by_cases h : k ∈ S <;> simp [h]

private theorem openingIndicator_ampLp (hS : MeasurableSet S) {a : Amp} (ha : Amplitude a) :
    openingIndicator hS (ampLp a) = ampLp (S.indicator a) := by
  apply frameRep_ext
  filter_upwards [openingIndicatorValue_ae hS (ampLp a), frameRep_ampLp ha,
    frameRep_ampLp (annulus_indicator_valid hS ha)] with k hCut haK hRep
  rw [hRep]
  change WithLp.ofLp (openingIndicatorValue hS (ampLp a) k) = S.indicator a k
  rw [hCut]
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk, indicator_of_mem hk]
    exact haK
  · simp only [indicator_of_notMem hk]
    rfl

private theorem opening_indicator_pair_re (hS : MeasurableSet S) {a g u : Amp}
    (ha : Amplitude a) (hg : Amplitude g) (hu : Amplitude u) {m : Space3 → ℝ}
    (h : ∀ᵐ k ∂volume, g k = u k + Complex.I • ((m k : ℂ) • a k)) :
    (pairAmp (S.indicator a) (S.indicator g)).re = (pairAmp (S.indicator a) (S.indicator u)).re := by
  have haS := annulus_indicator_valid hS ha
  have hgS := annulus_indicator_valid hS hg
  have huS := annulus_indicator_valid hS hu
  unfold pairAmp
  simp only [← RCLike.re_eq_complex_re]
  rw [← integral_re (amplitude_integrable haS hgS), ← integral_re (amplitude_integrable haS huS)]
  apply integral_congr_ae
  filter_upwards [h] with k hk
  by_cases hMem : k ∈ S
  · simp only [RCLike.re_eq_complex_re, map_sum, indicator_of_mem hMem, hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [indicator_of_notMem hMem]

/-- The imaginary diagonal contributes zero to the localized norm derivative.
A uniform bound on the localized forcing controls growth on either signed unit arc. -/
theorem opening_interval_motion (hS : MeasurableSet S) {f : ℝ → Amp}
    (hf : ∀ s, Amplitude (f s)) {t A : ℝ} (ht : |t| ≤ 1) (hA : 0 ≤ A)
    (hd : ∀ s ∈ uIcc 0 t, ∃ g u : Amp, Amplitude g ∧ Amplitude u ∧
      HasDerivAt (fun q => ampLp (f q)) (ampLp g) s ∧
      (∃ m : Space3 → ℝ, ∀ᵐ k ∂volume, g k = u k + Complex.I • ((m k : ℂ) • f s k)) ∧
      normAmp (S.indicator u) ≤ A) :
    normAmp (S.indicator (f t)) ≤ normAmp (S.indicator (f 0)) + A := by
  let : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal
  let p (s : ℝ) := ampLp (S.indicator (f s))
  have hfS (s : ℝ) := annulus_indicator_valid hS (hf s)
  rw [← ampLp_norm (hfS t), ← ampLp_norm (hfS 0)]
  change ‖p t‖ ≤ ‖p 0‖ + A
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let F (s : ℝ) := Real.sqrt (‖p s‖ ^ 2 + ε^2)
  have hLower (s : ℝ) : ‖p s‖ ≤ F s :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  have hUpper : F 0 ≤ ‖p 0‖ + ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [mul_nonneg (norm_nonneg (p 0)) hε.le]
  have hDerivative (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivWithinAt F (deriv F s) (uIcc 0 t) s ∧ ‖deriv F s‖ ≤ A := by
    obtain ⟨g, u, hg, hu, hD, ⟨m, hImag⟩, hPrice⟩ := hd s hs
    have hCut : HasDerivAt p (ampLp (S.indicator g)) s := by
      have h :=
        ((openingIndicator hS).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hD
      change HasDerivAt (fun q => openingIndicator hS (ampLp (f q)))
        (openingIndicator hS (ampLp g)) s at h
      simpa only [p, openingIndicator_ampLp hS hg, fun q => openingIndicator_ampLp hS (hf q)] using h
    let r := (pairAmp (S.indicator (f s)) (S.indicator u)).re
    have hSq : HasDerivAt (fun q => ‖p q‖ ^ 2) (2 * r) s := by
      have h := hCut.norm_sq
      change HasDerivAt (fun q => ‖p q‖ ^ 2)
        (2 * (⟪p s, ampLp (S.indicator g)⟫_ℂ).re) s at h
      simpa only [p, r, ampLp_inner (hfS s) (annulus_indicator_valid hS hg),
        opening_indicator_pair_re hS (hf s) hg hu hImag] using h
    have hArg : 0 < ‖p s‖ ^ 2 + ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
    have hPos : 0 < F s := Real.sqrt_pos.mpr hArg
    have hSmooth : HasDerivAt F (r / F s) s := by
      have h := (hSq.add_const (ε^2)).sqrt hArg.ne'
      change HasDerivAt F (2 * r / (2 * F s)) s at h
      rwa [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    rw [hSmooth.deriv]
    refine ⟨hSmooth.hasDerivWithinAt, ?_⟩
    rw [norm_div, Real.norm_of_nonneg hPos.le, div_le_iff₀ hPos]
    calc
      ‖r‖ ≤ normAmp (S.indicator (f s)) * normAmp (S.indicator u) :=
        (Complex.abs_re_le_norm _).trans (pair_bound (hfS s) (annulus_indicator_valid hS hu))
      _ ≤ ‖p s‖ * A := by
        rw [← ampLp_norm (hfS s)]
        exact mul_le_mul_of_nonneg_left hPrice (norm_nonneg _)
      _ ≤ A * F s := by
        rw [mul_comm A]
        exact mul_le_mul_of_nonneg_right (hLower s) hA
  have hMove := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hDerivative s hs).1) (fun s hs => (hDerivative s hs).2) left_mem_uIcc right_mem_uIcc
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hMove
  have hBound := (le_abs_self (F t - F 0)).trans (hMove.trans (mul_le_of_le_one_right hA ht))
  linarith only [hLower t, hUpper, hBound]

end QG.Scalar.Dynamics.Einstein
