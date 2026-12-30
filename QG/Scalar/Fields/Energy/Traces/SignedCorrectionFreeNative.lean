import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace
import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeFibre
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

/-! The installed Wick fibre prices the free trace in the native energy norm. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal
open private signedFree_fibreWeight_nonneg from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeFibre
open private weightAmp_of_ae_ball from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

private def signedFreeLogPrice (b L : ℝ) : ℝ :=
  2 + (1+b) * Real.log (2 + 2*L)

private theorem signedFreeLogPrice_nonneg {b L : ℝ} (hb : 0 ≤ b) (hL : 1 ≤ L) :
    0 ≤ signedFreeLogPrice b L := by
  unfold signedFreeLogPrice
  have h := Real.log_nonneg (show 1 ≤ 2 + 2*L by linarith)
  positivity

private theorem signedFree_scaled_log {b L t : ℝ} (hb : 0 ≤ b) (hL : 1 ≤ L)
    (ht : 0 ≤ t) (htB : t ≤ b^2) :
    t * Real.log (2 + 2*L/t) ≤ signedFreeLogPrice b L * Real.sqrt t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let r := Real.sqrt t
  let a := Real.log (2 + 2*L)
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hra : r*r = t := Real.mul_self_sqrt ht.le
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  have hPos : 0 < 2 + 2*L/t := by positivity
  suffices h : r * Real.log (2 + 2*L/t) ≤ signedFreeLogPrice b L by
    calc
      _ = (r * Real.log (2 + 2*L/t)) * r := by nlinarith only [congrArg (· * Real.log (2 + 2*L/t)) hra]
      _ ≤ _ := mul_le_mul_of_nonneg_right h hr.le
  by_cases hs : t ≤ 1
  · have hr1 : r ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
    have hLog : Real.log (2 + 2*L/t) ≤ a + Real.log t⁻¹ := by
      rw [← Real.log_mul (by positivity : (2 + 2*L : ℝ) ≠ 0) (inv_ne_zero ht.ne')]
      apply Real.log_le_log hPos
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ ht).mpr
      have h : (2 + 2*L/t)*t = 2*t + 2*L := by field_simp
      rw [h]
      linarith
    have hLogSmall : r * Real.log t⁻¹ ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
      have he : Real.log t⁻¹ = 2 * Real.log r⁻¹ := by
        rw [← hra, mul_inv, Real.log_mul (inv_ne_zero hr.ne') (inv_ne_zero hr.ne')]
        ring
      rw [he, show r * (2 * Real.log r⁻¹) = (2*r) * Real.log r⁻¹ by ring]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
      rw [show 2 * r * (r⁻¹ - 1) = 2 - 2*r by field_simp]
      linarith
    calc
      _ ≤ r*(a+Real.log t⁻¹) := mul_le_mul_of_nonneg_left hLog hr.le
      _ ≤ a + 2 := by
        rw [mul_add]
        exact add_le_add (mul_le_of_le_one_left ha hr1) hLogSmall
      _ ≤ signedFreeLogPrice b L := by
        unfold signedFreeLogPrice
        linarith [mul_nonneg hb ha]
  · have ht1 : 1 < t := lt_of_not_ge hs
    have hLog : Real.log (2 + 2*L/t) ≤ a := Real.log_le_log hPos
      (add_le_add_right (div_le_self (by positivity : 0 ≤ 2*L) ht1.le) 2)
    have hRb : r ≤ b := (Real.sqrt_le_iff.mpr ⟨hb, htB⟩)
    calc
      _ ≤ r*a := mul_le_mul_of_nonneg_left hLog hr.le
      _ ≤ b*a := mul_le_mul_of_nonneg_right hRb ha
      _ ≤ signedFreeLogPrice b L := by unfold signedFreeLogPrice; linarith

private theorem signedFree_norm_mono_ae {f g : Amp} (hg : Amplitude g)
    (hfMeas : ∀ i, AEStronglyMeasurable (fun k => f k i) volume)
    (hfScreen : ∀ᵐ k ∂volume, Screen k (f k))
    (h : ∀ᵐ k ∂volume, ∀ i, ‖f k i‖ ≤ ‖g k i‖) :
    Amplitude f ∧ normAmp f ≤ normAmp g := by
  have hf : Amplitude f :=
    ⟨fun i => (hg.1 i).mono (hfMeas i) (h.mono fun _ hk => hk i), hfScreen⟩
  refine ⟨hf, ?_⟩
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re,
    ← integral_re (amplitude_integrable hf hf), ← integral_re (amplitude_integrable hg hg)]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (amplitude_integrable hf hf).re (amplitude_integrable hg hg).re
  filter_upwards [h] with k hk
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (hk i) 2

/-- Native active-band price of the deterministic physical displacement under
the exact dilation and coherent strength. -/
theorem signedFree_dilated_fibreWeight {b L : ℝ} (hb : 0 ≤ b) (hL : 1 ≤ L)
    (strength : ℝ) {f : Amp} (hf : Amplitude f)
    (hB : ∀ᵐ p ∂volume, b^2 < ‖p‖ → f p = 0) :
    let v := dilate L ((strength : ℂ) • f)
    let e := weightAmp (fun p => Real.sqrt ‖p‖) f
    Amplitude (weightAmp signedFree_fibreWeight v) ∧
    normAmp (weightAmp signedFree_fibreWeight v) ≤
      signedFreeLogPrice b L * (|strength| / L) * normAmp e := by
  have hL₀ : 0 < L := by linarith
  let P := signedFreeLogPrice b L
  have hP : 0 ≤ P := signedFreeLogPrice_nonneg hb hL
  let v := dilate L ((strength : ℂ) • f)
  let e := weightAmp (fun p => Real.sqrt ‖p‖) f
  let F := weightAmp signedFree_fibreWeight v
  let G := dilate L (((P / L * strength : ℝ) : ℂ) • e)
  have hv := dilate_valid hL₀ (amplitude_smul (strength : ℂ) hf)
  have he : Amplitude e := weightAmp_of_ae_ball hf hB (by fun_prop)
    (Real.sqrt_nonneg (b^2)) (fun k hk => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr)
  have hG : Amplitude G := dilate_valid hL₀ (amplitude_smul _ he)
  have hfMeas (i : Component) : AEStronglyMeasurable (fun k => F k i) volume := by
    have hm : Measurable signedFree_fibreWeight := by unfold signedFree_fibreWeight; fun_prop
    exact hm.complex_ofReal.aestronglyMeasurable.mul (hv.1 i).aestronglyMeasurable
  have hfScreen : ∀ᵐ k ∂volume, Screen k (F k) := by
    filter_upwards [hv.2] with k hk using screen_smul (signedFree_fibreWeight k : ℂ) hk
  have hDom : ∀ᵐ k ∂volume, ∀ i, ‖F k i‖ ≤ ‖G k i‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL₀.ne').ae hB]
      with k hk i
    by_cases hp : ‖L • k‖ ≤ b^2
    · have hu : L * ‖k‖ * Real.log (2 + 2/‖k‖) ≤ P * Real.sqrt ‖L • k‖ := by
        have hh := signedFree_scaled_log hb hL (norm_nonneg (L • k)) hp
        rw [norm_smul, Real.norm_of_nonneg hL₀.le] at hh ⊢
        have heq : 2 * L / (L * ‖k‖) = 2 / ‖k‖ := by
          rw [mul_comm L ‖k‖, mul_div_mul_right _ _ hL₀.ne']
        rwa [heq] at hh
      have hW : signedFree_fibreWeight k ≤ (P/L) * Real.sqrt ‖L • k‖ := by
        apply (mul_le_mul_iff_right₀ hL₀).mp
        unfold signedFree_fibreWeight
        calc
          _ = L * ‖k‖ * Real.log (2 + 2/‖k‖) := by ring
          _ ≤ P * Real.sqrt ‖L • k‖ := hu
          _ = _ := by field_simp
      simp only [F, G, v, e, weightAmp, dilate, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg hP,
        abs_of_pos hL₀, abs_of_nonneg (signedFree_fibreWeight_nonneg k),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ ((P/L) * Real.sqrt ‖L • k‖) *
            (|L ^ (3/2 : ℝ)| * (|strength| * ‖f (L • k) i‖)) :=
          mul_le_mul_of_nonneg_right hW (by positivity)
        _ = _ := by ring
    · simp [F, G, v, e, weightAmp, dilate, hk (lt_of_not_ge hp)]
  obtain ⟨hF, hNorm⟩ := signedFree_norm_mono_ae hG hfMeas hfScreen hDom
  refine ⟨hF, hNorm.trans_eq ?_⟩
  change normAmp (dilate L (((P / L * strength : ℝ) : ℂ) • e)) = _
  have hUnscaled : Amplitude (((P / L * strength : ℝ) : ℂ) • e) := amplitude_smul _ he
  have hn : normAmp (dilate L (((P / L * strength : ℝ) : ℂ) • e)) =
      normAmp (((P / L * strength : ℝ) : ℂ) • e) := by simp [normAmp, dilate_pair hL₀]
  rw [hn, ← ampLp_norm hUnscaled, ampLp_smul _ he, norm_smul, ampLp_norm he,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hP hL₀.le)]
  ring

/-- The free trace on the actual pullback of the installed physical shear,
uniform on the whole native band with no lower radius constraint. -/
theorem signedFree_nativeTrace (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) (B : WhiteBasis)
      {b L : ℝ} (_hb : 1 ≤ b) (hL : 1 ≤ L) (strength t : ℝ)
      {f : Amp}, Amplitude f →
      (∀ᵐ p ∂volume, b^2 < ‖p‖ → f p = 0) →
      ∀ {w : Space3 → ℝ}, Measurable w → (∀ k, |w k| ≤ b) →
      let hL₀ : 0 < L := zero_lt_one.trans_le hL
      let v := dilate L ((strength : ℂ) • f)
      let P := ((A.form (shift v)).quadraticPart).pullback (dilationFrame hL₀)
      let u (i : ℕ) := weightAmp w
        ((t : ℂ) • P.quadraticVelocity (Complex.I • configuration (B i)))
      let e := weightAmp (fun p => Real.sqrt ‖p‖) f
      (∀ i, Amplitude (u i)) ∧ Summable (fun i => (1/4 : ℝ) * normAmp (u i)^2) ∧
      (∑' i, (1/4 : ℝ) * normAmp (u i)^2) ≤
        C * t^2 * b^2 * (signedFreeLogPrice b L)^2 * (|strength|/L)^2 * normAmp e ^2 := by
  obtain ⟨C, hC, hSq⟩ := signedFree_installedWickSquares c
  refine ⟨16*C, by positivity, fun A B b L hb hL strength t f hf hs w hw hW => ?_⟩
  let hL₀ : 0 < L := zero_lt_one.trans_le hL
  let v := dilate L ((strength : ℂ) • f)
  let e := weightAmp (fun p => Real.sqrt ‖p‖) f
  let P := ((A.form (shift v)).quadraticPart).pullback (dilationFrame hL₀)
  let BB : WhiteBasis := ⟨(dilationFrame hL₀).symm.trans B.repr⟩
  have hBB (i : ℕ) : BB i = dilationFrame hL₀ (B i) := rfl
  have hv := dilate_valid hL₀ (amplitude_smul (strength : ℂ) hf)
  obtain ⟨hFV, hFN⟩ := signedFree_dilated_fibreWeight (zero_le_one.trans hb) hL strength hf hs
  obtain ⟨hd, hn⟩ := weighted_shift_bound signedFree_fibreWeight
    (fun k => by simp [signedFree_fibreWeight, norm_neg]) hv hFV
  have hMatrix : (∑' ij : ℕ × ℕ, P.matrix B ij.1 ij.2^2) ≤
      C * normAmp (weightAmp signedFree_fibreWeight (frameRep (shift v)))^2 := by
    change (∑' ij : ℕ × ℕ, (A.form (shift v)).B (dilationFrame hL₀ (B ij.1))
      (dilationFrame hL₀ (B ij.2)) ^ 2) ≤ _
    simpa only [WickForm.matrix, hBB] using hSq A BB (shift v) hd
  obtain ⟨ha, hsum, hle⟩ := signedFree_quadraticTrace_le hw (zero_le_one.trans hb) hW P B t
  refine ⟨ha, hsum, hle.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hMatrix (by positivity)).trans ?_
  have hPaid : normAmp (weightAmp signedFree_fibreWeight (frameRep (shift v))) ≤
      2 * (signedFreeLogPrice b L * (|strength|/L) * normAmp e) :=
    hn.trans (mul_le_mul_of_nonneg_left hFN (by norm_num))
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hPaid 2
  calc
    _ ≤ 4 * t^2 * b^2 * (C * (2 * (signedFreeLogPrice b L * (|strength|/L) * normAmp e))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hC.le) (by positivity)
    _ = _ := by ring


/-- The square-root weight of the original band-tapered free multiplier
is measurable, even and uniformly bounded by the native band parameter. -/
theorem signedFree_taperWeight {b : ℝ} (hb : 1 ≤ b) {H : ℝ → ℝ}
    (hMeas : Measurable H) (hLe : ∀ t, |H t| ≤ 1)
    (hSupp : ∀ t, b < t → H t = 0) :
    let w (k : Space3) := Real.sqrt ‖k‖ * H ‖k‖
    Measurable w ∧ (∀ k, w (-k) = w k) ∧ ∀ k, |w k| ≤ b := by
  dsimp only
  refine ⟨(Real.continuous_sqrt.measurable.comp measurable_norm).mul (hMeas.comp measurable_norm),
    fun k => by simp [norm_neg], fun k => ?_⟩
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  by_cases hk : ‖k‖ ≤ b
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (hLe _)).trans ?_
    apply Real.sqrt_le_iff.mpr
    exact ⟨hb₀, hk.trans (by nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr hb)])⟩
  · simp [hSupp _ (lt_of_not_ge hk), hb₀]

end QG.Scalar.Fields
