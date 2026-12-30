import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

/-! The inverse Fourier action in the moving packet's scaled coordinates. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped InnerProductSpace SchwartzMap

open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private fourierFactor from QG.Boson.Labels.Fourier
open private grazingIntegrated_scaled_slice from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

set_option autoImplicit false

theorem pilotGrazingSymbolScale {l : ℝ} (hl : 0 < l) (y p : Space3)
    (g f : 𝓢(Space3, ℂ))
    (hf : ∀ k, faceFlatComplexFourier f k =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-k) y *
        faceFlatComplexFourier g (l⁻¹ • (k-l^2 • p)))
    (R : Space3 × Space3 → ℂ) (hR : R.HasTemperateGrowth) (x : Space3) :
    let X := l • (x-y)
    faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
        (fun k : Space3 => R (x-y,(l^2)⁻¹ • k-p)) (faceFlatComplexFourier f)) (-x) =
      ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (x-y) *
        faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
          (fun z : Space3 => pilotGrazingScaledSymbol l 0 R (X,z))
          (faceFlatComplexFourier g)) (-X) := by
  let X := l • (x-y)
  let center := l^2 • p
  let B := l * Real.sqrt l
  let freq (k : Space3) := l⁻¹ • (k-center)
  let scaled (z : Space3) := pilotGrazingScaledSymbol l 0 R (X,z)
  have hScaled : scaled.HasTemperateGrowth := grazingIntegrated_scaled_slice l 0 R hR X
  have hFreq : freq.HasTemperateGrowth := by
    have hId := (ContinuousLinearMap.id ℝ Space3).hasTemperateGrowth
    have hSub : (fun k : Space3 => k-center).HasTemperateGrowth :=
      hId.sub (Function.HasTemperateGrowth.const center)
    exact (Function.HasTemperateGrowth.const l⁻¹).smul hSub
  have hSymbol (k : Space3) : R (x-y,(l^2)⁻¹ • k-p) = scaled (freq k) := by
    simp only [scaled, pilotGrazingScaledSymbol, pow_zero, one_smul, Prod.smul_mk]
    have hX : l⁻¹ • X = x-y := by
      dsimp only [X]
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    have hP : l⁻¹ • freq k = (l^2)⁻¹ • k-p := by
      dsimp only [freq, center]
      rw [smul_smul, ← pow_two, smul_sub, smul_smul, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hl.ne'), one_smul]
    rw [hX, hP]
  have hGrowth : (fun k : Space3 => R (x-y,(l^2)⁻¹ • k-p)).HasTemperateGrowth := by
    simp_rw [hSymbol]
    exact hScaled.comp hFreq
  have hFreqShift (z : Space3) : freq (center + l • z) = z := by
    dsimp only [freq]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  have hPhase (k : Space3) :
      Complex.exp (-Complex.I * ⟪-x,k⟫_ℝ) * grazingCarrierPhase (-k) y =
        grazingCarrierPhase k (x-y) := by
    unfold grazingCarrierPhase
    rw [← Complex.exp_add, inner_neg_left, inner_neg_left, real_inner_comm k x, inner_sub_right]
    push_cast
    congr 1
    ring
  have hPhaseShift (z : Space3) :
      grazingCarrierPhase (center + l • z) (x-y) =
        grazingCarrierPhase center (x-y) * Complex.exp (-Complex.I * ⟪-X,z⟫_ℝ) := by
    unfold grazingCarrierPhase
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left z (x-y) l, inner_neg_left]
    dsimp only [X]
    rw [real_inner_smul_left (x-y) z l, real_inner_comm (x-y) z]
    push_cast
    congr 1
    ring
  let sourceKernel (k : Space3) := Complex.exp (-Complex.I * ⟪-x,k⟫_ℝ) *
    (R (x-y,(l^2)⁻¹ • k-p) * faceFlatComplexFourier f k)
  let scaledKernel (z : Space3) := Complex.exp (-Complex.I * ⟪-X,z⟫_ℝ) *
    (scaled z * faceFlatComplexFourier g z)
  have hKernel (z : Space3) : sourceKernel (center + l • z) =
      (B⁻¹ : ℝ) * grazingCarrierPhase center (x-y) * scaledKernel z := by
    dsimp only [sourceKernel, scaledKernel]
    rw [hf, hSymbol, hFreqShift]
    rw [show l⁻¹ • (center + l • z - l^2 • p) = z from hFreqShift z]
    calc
      _ = (Complex.exp (-Complex.I * ⟪-x,center + l • z⟫_ℝ) *
          grazingCarrierPhase (-(center + l • z)) y) *
          ((B⁻¹ : ℝ) * (scaled z * faceFlatComplexFourier g z)) := by ring
      _ = _ := by rw [hPhase, hPhaseShift]; ring
  have hChange : (∫ k, sourceKernel k) =
      (l^3 : ℝ) • ∫ z, sourceKernel (center + l • z) := by
    have hScale := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3)
      (fun k => sourceKernel (k + center)) l (hR := hl.le)
    rw [finrank_euclideanSpace_fin, integral_add_right_eq_self] at hScale
    simp_rw [add_comm _ center] at hScale
    rw [hScale, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hl.ne'), one_smul]
  have hSq : B^2 = l^3 := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hl.le]
    ring
  have hB : B ≠ 0 := (mul_pos hl (Real.sqrt_pos.mpr hl)).ne'
  have hNorm : l^3 * B⁻¹ = B := by
    rw [← hSq, pow_two, mul_assoc, mul_inv_cancel₀ hB, mul_one]
  change faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
      (fun k : Space3 => R (x-y,(l^2)⁻¹ • k-p)) (faceFlatComplexFourier f)) (-x) =
    (B : ℂ) * grazingCarrierPhase center (x-y) *
      faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ scaled (faceFlatComplexFourier g)) (-X)
  rw [faceFlatComplexFourier_apply, faceFlatComplexFourier_apply]
  simp_rw [SchwartzMap.smulLeftCLM_apply_apply hGrowth,
    SchwartzMap.smulLeftCLM_apply_apply hScaled, smul_eq_mul]
  change (fourierFactor : ℂ) * (∫ k, sourceKernel k) =
    (B : ℂ) * grazingCarrierPhase center (x-y) * ((fourierFactor : ℂ) * ∫ z, scaledKernel z)
  rw [hChange]
  simp_rw [hKernel]
  rw [integral_const_mul, Complex.real_smul]
  calc
    _ = (fourierFactor : ℂ) * ((l^3 * B⁻¹ : ℝ) : ℂ) *
        grazingCarrierPhase center (x-y) * (∫ z, scaledKernel z) := by push_cast; ring
    _ = _ := by rw [hNorm]; ring

end QG.Scalar.Measurements.Stations
