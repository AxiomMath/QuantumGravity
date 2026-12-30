import QG.Scalar.Integration.Propagation.RegisteredComovingTest
import QG.Scalar.Integration.Propagation.RegisteredComovingDual
import QG.Scalar.Fields.Returns.Laws.ScalarParity

/-! The selected ordinary Wick drift in comoving Fourier coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private dilate_smul_amp dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The exact normalized ordinary drift has the full label weight in Fourier
Lebesgue L², with the comoving shear price on the incident amplitude. -/
theorem selectedCutDrift_comoving_weighted {c : Constants} (E : Shear c)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hPrice : ContractionPrice E m (labelWeight (m + 2)) (fun _ => 1) C) :
    ∃ C' ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (m + 2)) f) →
      let g := dilate L (L • f)
      let a := L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift g)).drift (-1 / c.hbar)))
      let z := weightAmp (labelWeight m) a
      Amplitude z ∧
        normAmp z ≤ C' * normAmp (weightAmp (labelWeight (m + 2)) f) ^ 2 := by
  let C' := (3 / c.hbar) * C
  have hc : 0 < c.hbar := c.quantum
  refine ⟨C', mul_nonneg (div_nonneg (by norm_num) hc.le) hC, ?_⟩
  intro L hL f hf hWeight g a z
  let U := dilationFrame hL
  let v := shift (dilate L f)
  let w := (E.form v).drift (-1 / c.hbar)
  let q := U.symm w
  let P := normAmp (weightAmp (labelWeight (m + 2)) f) ^ 2
  have hBudget : 0 ≤ C' / L * P := by
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hC) hL.le) (sq_nonneg _)
  have hUq : U q = w := U.apply_symm_apply w
  have hInner (d : realFrameSpace) : ⟪q, d⟫_ℝ = (3 / c.hbar) * E.A v v (U d) := by
    calc
      _ = ⟪w, U d⟫_ℝ := by
        rw [← hUq]
        exact (U.inner_map_map q d).symm
      _ = _ := by
        let F : realFrameSpace →L[ℝ] ℝ := (E.form v).L
        change ⟪(-(-1 / c.hbar)) • riesz F, U d⟫_ℝ = _
        calc
          _ = (-(-1 / c.hbar)) * ⟪riesz F, U d⟫_ℝ :=
            real_inner_smul_left (riesz F) (U d) _
          _ = (-(-1 / c.hbar)) * F (U d) :=
            congrArg ((-(-1 / c.hbar)) * ·) (riesz_apply F (U d))
          _ = _ := by
            dsimp only [F]
            rw [E.form_L]
            ring
  have hTest : ∀ u d : realFrameSpace,
      frameRep d =ᵐ[volume] weightAmp (labelWeight m) (frameRep u) →
      |⟪q, d⟫_ℝ| ≤ (C' / L * P) * ‖u‖ := by
    intro u d hd
    have hj := hPrice hL hf hWeight u d hd
    dsimp only at hj
    rw [hInner, abs_mul, abs_of_nonneg (div_nonneg (by norm_num) hc.le)]
    refine (mul_le_mul_of_nonneg_left hj (div_nonneg (by norm_num) hc.le)).trans_eq ?_
    dsimp only [C', P]
    ring
  obtain ⟨hValid, hNorm⟩ := weighted_dual m q hBudget hTest
  have hPull : dilate L⁻¹ (configuration w) =ᵐ[volume] configuration q := by
    have he := dilate_congr_amp (inv_pos.mpr hL) (dilationFrame_configuration hL q)
    rw [hUq] at he
    simpa only [show dilate L⁻¹ (dilate L (configuration q)) = configuration q from by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (configuration q)] using he
  have hDrift : (E.form (shift g)).drift (-1 / c.hbar) = L ^ 2 • w := by
    change (E.form (shift (dilate L (L • f)))).drift (-1 / c.hbar) = _
    rw [show L • f = (L : ℂ) • f by rfl, dilate_smul_amp]
    exact E.wick_drift_smul (dilate_valid hL hf) L _
  have ha : a =ᵐ[volume] (L : ℂ) • configuration q := by
    have he := dilate_congr_amp (inv_pos.mpr hL) (config_smul (L ^ 2) w)
    filter_upwards [he, hPull] with k hk hp
    dsimp only [a]
    rw [hDrift]
    change (L⁻¹ : ℝ) • dilate L⁻¹ (configuration (L ^ 2 • w)) k = _
    rw [hk, dilate_smul_amp]
    simp only [Pi.smul_apply]
    rw [hp]
    change ((L⁻¹ : ℝ) : ℂ) • ((↑(L ^ 2) : ℂ) • configuration q k) = _
    rw [smul_smul, ← Complex.ofReal_mul, pow_two, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  let W := weightAmp (labelWeight m) (configuration q)
  have hz : z =ᵐ[volume] (L : ℂ) • W := by
    filter_upwards [ha] with k hk
    change (labelWeight m k : ℂ) • a k = (L : ℂ) • ((labelWeight m k : ℂ) • configuration q k)
    rw [hk]
    simpa only [Pi.smul_apply] using
      (smul_comm (labelWeight m k : ℂ) (L : ℂ) (configuration q k))
  have hLW := amplitude_smul (L : ℂ) hValid
  refine ⟨(amplitude_congr hz).mpr hLW, ?_⟩
  rw [normAmp_congr hz, ← ampLp_norm hLW, ampLp_smul _ hValid, norm_smul, ampLp_norm hValid,
    Complex.norm_real, Real.norm_of_nonneg hL.le]
  refine (mul_le_mul_of_nonneg_left hNorm hL.le).trans_eq ?_
  change L * (C' / L * P) = C' * P
  field_simp

end QG.Scalar.Integration.RegisteredQuiet
