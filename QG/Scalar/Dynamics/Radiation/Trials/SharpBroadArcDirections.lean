import QG.Scalar.Fields.Newton.Readings.HighDirection
import QG.Scalar.Geometry.Dirichlet.FluxLaw

/-! Label directions for testing the two conservation laws on an arc. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Scalar.Geometry.Dirichlet
open private fluxAmp_X0 fluxAmp_vectorField xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The free velocity plus the signed gradient correction has a direction
amplitude valid at every label order. -/
theorem broad_signed_direction (c : Constants) {y D : Amp} (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp c y)) (hD : Amplitude D)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) D)) :
    ∃ v : Amp, Amplitude v ∧ (∀ m, Amplitude (weightAmp (labelWeight m) v)) ∧
      toEnergy c v = vectorField (y + (-Complex.I) • toAmp c D) := by
  let f := Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (toAmp c y)
  let v := (-1/c.hbar : ℝ) • (f + D)
  have hFree := high_free_line c hy hf
  refine ⟨v, line_valid (amplitude_add hFree.1 hD) _, ?_, ?_⟩
  · intro m
    have he : weightAmp (labelWeight m) v =
        (-1/c.hbar : ℝ) • (weightAmp (labelWeight m) f + weightAmp (labelWeight m) D) := by
      funext k
      change (labelWeight m k : ℂ) • ((-1/c.hbar : ℝ) • (f k + D k)) =
        (-1/c.hbar : ℝ) • ((labelWeight m k : ℂ) • f k + (labelWeight m k : ℂ) • D k)
      rw [smul_comm (labelWeight m k : ℂ) (-1/c.hbar : ℝ), smul_add]
    rw [he]
    exact line_valid (amplitude_add (hFree.2 m) (hw m)) _
  · funext k i
    by_cases hk : ‖k‖ = 0
    · simp [toEnergy, weightedAmp, vectorField, hk]
    let w : ℂ := Real.sqrt (c.hbar * ‖k‖)
    have hh : (c.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.quantum.ne'
    have hNorm : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk)
    have hW : w ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (mul_pos c.quantum hNorm)).ne'
    have hSquare : w * w = (c.hbar : ℂ) * (‖k‖ : ℂ) := by
      simpa only [w, Complex.ofReal_mul] using congrArg (fun x : ℝ => (x : ℂ))
        (Real.mul_self_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)))
    have hRatio : (‖k‖ : ℂ) * w⁻¹ = w / (c.hbar : ℂ) := by
      calc
        _ = (((c.hbar : ℂ) * (‖k‖ : ℂ)) / (c.hbar : ℂ)) * w⁻¹ := by
          rw [mul_comm (c.hbar : ℂ), mul_div_cancel_right₀ _ hh]
        _ = _ := by
          rw [← hSquare]
          field_simp
    have hFreeTerm :
        w * ((-1 / (c.hbar : ℂ)) *
          (Complex.I * (((c.hbar : ℂ) * (‖k‖ : ℂ)) * (w⁻¹ * y k i)))) =
            -Complex.I * (‖k‖ : ℂ) * y k i := by
      calc
        _ = ((-Complex.I * (‖k‖ : ℂ)) * ((c.hbar : ℂ) * (c.hbar : ℂ)⁻¹)) *
            ((w * w⁻¹) * y k i) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hh, mul_inv_cancel₀ hW, mul_one, one_mul]
    have hSignedTerm :
        -Complex.I * (‖k‖ : ℂ) * (-Complex.I * (w⁻¹ * D k i)) =
          w * ((-1 / (c.hbar : ℂ)) * D k i) := by
      calc
        _ = (Complex.I * Complex.I) * (((‖k‖ : ℂ) * w⁻¹) * D k i) := by ring
        _ = _ := by rw [Complex.I_mul_I, hRatio]; ring
    simp only [toEnergy, v, f, weightedAmp, vectorField, weightAmp, toAmp, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [mul_add, mul_add, hFreeTerm, mul_add, hSignedTerm]

/-- A spatial direction is obtained by applying the bounded flux multiplier
to the free velocity direction. -/
theorem broad_spatial_direction (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp c y)) (j : Axis) :
    ∃ v : Amp, Amplitude v ∧ (∀ m, Amplitude (weightAmp (labelWeight m) v)) ∧
      toEnergy c v = spatialAxis j y := by
  have hZero (m : ℕ) : Amplitude (weightAmp (labelWeight m) (0 : Amp)) := by
    have he : weightAmp (labelWeight m) (0 : Amp) = 0 := by
      funext k
      simp [weightAmp]
    rw [he]
    exact zero_amplitude
  obtain ⟨v, hv, hW, he⟩ := broad_signed_direction c hy hf zero_amplitude hZero
  have hFlux {u : Amp} (hu : Amplitude u) : Amplitude (fluxAmp j u) := by
    have hX : X 0 u := by simpa only [X, xWeight_zero] using hu
    simpa only [X, xWeight_zero] using fluxAmp_X0 j hX
  refine ⟨fluxAmp j v, hFlux hv, ?_, ?_⟩
  · intro m
    have hCommute : weightAmp (labelWeight m) (fluxAmp j v) =
        fluxAmp j (weightAmp (labelWeight m) v) := by
      funext k
      exact smul_comm _ _ _
    rw [hCommute]
    exact hFlux (hW m)
  · calc
      toEnergy c (fluxAmp j v) = fluxAmp j (toEnergy c v) := by
        funext k
        exact smul_comm _ _ _
      _ = spatialAxis j y := by
        have hToAmp : toAmp c (0 : Amp) = 0 := by
          funext k
          simp [toAmp, weightedAmp]
        rw [he, hToAmp, smul_zero, add_zero, fluxAmp_vectorField]

end QG.Scalar.Dynamics.Radiation
