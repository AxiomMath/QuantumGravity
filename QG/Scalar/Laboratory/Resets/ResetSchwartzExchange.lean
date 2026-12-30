import QG.Scalar.Laboratory.Resets.ResetSchwartzQuadratures

/-! The Weyl-normalized Fourier exchange and its inverse on Schwartz vectors. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace SchwartzMap FourierTransform LineDeriv

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Geometry.PriorGaussian
open private configuration_apply from QG.Scalar.Laboratory.Resets.ResetSchwartzQuadratures
open private resetExchangeScale from QG.Scalar.Laboratory.Resets.ResetCoordinateFourier

variable {n : ℕ}

def resetExchangeSchwartz {h : ℝ} (hh : h ≠ 0) :
    𝓢(Coord n, ℂ) →L[ℂ] 𝓢(Coord n, ℂ) :=
  (resetConfigurationSchwartz (resetExchangeScale n hh)).comp (FourierTransform.fourierCLM ℂ _)

def resetExchangeInvSchwartz {h : ℝ} (hh : h ≠ 0) :
    𝓢(Coord n, ℂ) →L[ℂ] 𝓢(Coord n, ℂ) :=
  (FourierTransform.fourierInvCLM ℂ _).comp
    (resetConfigurationSchwartz (resetExchangeScale n hh).symm)

theorem resetExchangeSchwartz_toLp {h : ℝ} (hh : h ≠ 0) (f : 𝓢(Coord n, ℂ)) :
    (resetExchangeSchwartz hh f).toLp 2 volume = resetCoordinateExchange n hh (f.toLp 2 volume) :=
  resetCoordinateExchangeSchwartz_toLp hh f

theorem resetExchangeSchwartz_inverse {h : ℝ} (hh : h ≠ 0) (f : 𝓢(Coord n, ℂ)) :
    resetExchangeInvSchwartz hh (resetExchangeSchwartz hh f) = f := by
  change 𝓕⁻ (resetConfigurationSchwartz (resetExchangeScale n hh).symm
    (resetConfigurationSchwartz (resetExchangeScale n hh) (𝓕 f))) = f
  rw [resetConfigurationSchwartz_inverse, FourierTransform.fourierInv_fourier_eq]

theorem resetExchangeInvSchwartz_inverse {h : ℝ} (hh : h ≠ 0) (f : 𝓢(Coord n, ℂ)) :
    resetExchangeSchwartz hh (resetExchangeInvSchwartz hh f) = f := by
  change resetConfigurationSchwartz (resetExchangeScale n hh)
    (𝓕 (𝓕⁻ (resetConfigurationSchwartz (resetExchangeScale n hh).symm f))) = f
  rw [FourierTransform.fourier_fourierInv_eq]
  simpa only [ContinuousLinearEquiv.symm_symm] using
    resetConfigurationSchwartz_inverse (resetExchangeScale n hh).symm f

theorem resetExchangeInvSchwartz_toLp {h : ℝ} (hh : h ≠ 0) (f : 𝓢(Coord n, ℂ)) :
    (resetExchangeInvSchwartz hh f).toLp 2 volume =
      (resetCoordinateExchange n hh).symm (f.toLp 2 volume) := by
  apply (resetCoordinateExchange n hh).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← resetExchangeSchwartz_toLp, resetExchangeInvSchwartz_inverse]

private theorem position_eq_real (v : Coord n) (f : 𝓢(Coord n, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) f = resetPosition v f := by
  ext x
  have ht : (fun y : Coord n => ⟪y, v⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ (E := Coord n)).flip v).hasTemperateGrowth
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, resetPosition_apply,
    ← Complex.coe_smul, smul_eq_mul]

private theorem position_smul (r : ℝ) (v : Coord n) (f : 𝓢(Coord n, ℂ)) :
    resetPosition (r • v) f = (r : ℂ) • resetPosition v f := by
  ext x
  simp only [resetPosition_apply, real_inner_smul_right, Complex.ofReal_mul, smul_apply,
    smul_eq_mul, mul_assoc]

private theorem configuration_position_map (e : Coord n ≃L[ℝ] Coord n) (v : Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    resetConfigurationSchwartz e (resetPosition v f) =
      resetPosition (e.toContinuousLinearMap.adjoint v) (resetConfigurationSchwartz e f) := by
  ext x
  simp only [resetPosition_apply, configuration_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rw [show e.toContinuousLinearMap x = e x from rfl]
  ring

private theorem exchangeScale_adjoint {h : ℝ} (hh : h ≠ 0) (v : Coord n) :
    (resetExchangeScale n hh).toContinuousLinearMap.adjoint v = (-(2 * Real.pi * h)⁻¹) • v := by
  have he : (resetExchangeScale n hh).toContinuousLinearMap =
      (-(2 * Real.pi * h)⁻¹) • ContinuousLinearMap.id ℝ (Coord n) := by
    ext x i
    rfl
  rw [he]
  simp [ContinuousLinearMap.adjoint_id]

theorem resetExchange_derivative {h : ℝ} (hh : h ≠ 0) (v : Coord n) (f : 𝓢(Coord n, ℂ)) :
    ∂_{v} (resetExchangeSchwartz hh f) =
      (Complex.I / (h : ℂ)) • resetExchangeSchwartz hh (resetPosition v f) := by
  let e := resetExchangeScale n hh
  change ∂_{v} (resetConfigurationSchwartz e (𝓕 f)) = _
  rw [resetConfiguration_derivative, SchwartzMap.lineDerivOp_fourier_eq, position_eq_real]
  change resetConfigurationSchwartz e (𝓕 (-(2 * Real.pi * Complex.I) • resetPosition (e v) f)) = _
  rw [show e v = (-(2 * Real.pi * h)⁻¹) • v from rfl, position_smul]
  simp only [smul_smul, FourierTransform.fourier_smul, map_smul]
  change _ • resetExchangeSchwartz hh (resetPosition v f) = _
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  push_cast
  field_simp

theorem resetExchange_position {h : ℝ} (hh : h ≠ 0) (v : Coord n) (f : 𝓢(Coord n, ℂ)) :
    resetPosition v (resetExchangeSchwartz hh f) =
      (Complex.I * (h : ℂ)) • resetExchangeSchwartz hh (∂_{v} f) := by
  let e := resetExchangeScale n hh
  have he : resetExchangeSchwartz hh (∂_{v} f) =
      (-(Complex.I / (h : ℂ))) • resetPosition v (resetExchangeSchwartz hh f) := by
    change resetConfigurationSchwartz e (𝓕 (∂_{v} f)) = _
    rw [SchwartzMap.fourier_lineDerivOp_eq, position_eq_real]
    change resetConfigurationSchwartz e ((2 * Real.pi * Complex.I) • resetPosition v (𝓕 f)) = _
    rw [map_smul, configuration_position_map, exchangeScale_adjoint, position_smul, smul_smul]
    change _ • resetPosition v (resetExchangeSchwartz hh f) = _
    congr 1
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    push_cast
    field_simp
  rw [he, smul_smul]
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hs : (Complex.I * (h : ℂ)) * -(Complex.I / (h : ℂ)) = 1 := by
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hs, one_smul]

theorem resetExchangeInv_derivative {h : ℝ} (hh : h ≠ 0) (v : Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    ∂_{v} (resetExchangeInvSchwartz hh f) =
      (-(Complex.I / (h : ℂ))) • resetExchangeInvSchwartz hh (resetPosition v f) := by
  have he := resetExchange_position hh v (resetExchangeInvSchwartz hh f)
  rw [resetExchangeInvSchwartz_inverse] at he
  rw [he, map_smul, resetExchangeSchwartz_inverse, smul_smul]
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hs : -(Complex.I / (h : ℂ)) * (Complex.I * (h : ℂ)) = 1 := by
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hs, one_smul]

theorem resetExchangeInv_position {h : ℝ} (hh : h ≠ 0) (v : Coord n)
    (f : 𝓢(Coord n, ℂ)) :
    resetPosition v (resetExchangeInvSchwartz hh f) =
      (-(Complex.I * (h : ℂ))) • resetExchangeInvSchwartz hh (∂_{v} f) := by
  have he := resetExchange_derivative hh v (resetExchangeInvSchwartz hh f)
  rw [resetExchangeInvSchwartz_inverse] at he
  rw [he, map_smul, resetExchangeSchwartz_inverse, smul_smul]
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hs : -(Complex.I * (h : ℂ)) * (Complex.I / (h : ℂ)) = 1 := by
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hs, one_smul]

end QG.Scalar.Laboratory
