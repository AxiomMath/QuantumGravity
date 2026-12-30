import QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

/-! The normalized single grazing carrier and its radian Fourier transform. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped InnerProductSpace SchwartzMap
open private phase_circle from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private fourierFactor from QG.Boson.Labels.Fourier

set_option autoImplicit false
set_option maxHeartbeats 500000

def pilotGrazingWave (l : ℝ) (y ξ : Space3) (a : (Fin 3 → ℝ) → ℂ) (z : Space3) : ℂ :=
  ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase ξ (z-y) *
    a (fun i => (l • (z-y)) i)

private theorem grazingWave_phase_growth (ξ : Space3) : (grazingCarrierPhase ξ).HasTemperateGrowth := by
  convert Complex.hasTemperateGrowth_exp_mul_I.comp ((innerSL ℝ ξ).hasTemperateGrowth) using 1
  funext x
  simp only [Function.comp_def, grazingCarrierPhase, innerSL_apply_apply, mul_comm Complex.I]

theorem pilotGrazingWave_fourier {l : ℝ} (hl : 0 < l) (y ξ : Space3)
    (a : (Fin 3 → ℝ) → ℂ) (g : 𝓢(Space3, ℂ)) (hg : ∀ X, g X = a (fun i => X i)) :
    ∃ f : 𝓢(Space3, ℂ), (∀ z, f z = pilotGrazingWave l y ξ a z) ∧
    ∀ k : Space3, faceFlatComplexFourier f k =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-k) y *
        faceFlatComplexFourier g (l⁻¹ • (k-ξ)) := by
  let B := l * Real.sqrt l
  let scale : Space3 ≃L[ℝ] Space3 :=
    (LinearEquiv.smulOfNeZero ℝ Space3 l hl.ne').toContinuousLinearEquiv
  let f : 𝓢(Space3, ℂ) := (B : ℂ) • SchwartzMap.compSubConstCLM ℂ y
    (SchwartzMap.smulLeftCLM ℂ (grazingCarrierPhase ξ)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale g))
  have hProfile (z : Space3) :
      f z = (B : ℂ) * grazingCarrierPhase ξ (z-y) * g (l • (z-y)) := by
    simp only [f, smul_apply, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (grazingWave_phase_growth ξ), smul_eq_mul,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, mul_assoc]
    rfl
  refine ⟨f, fun z => ?_, ?_⟩
  · rw [hProfile, hg, pilotGrazingWave]
  intro k
  rw [faceFlatComplexFourier_apply, faceFlatComplexFourier_apply]
  let d := l⁻¹
  have hd : 0 < d := inv_pos.mpr hl
  let G (z : Space3) := grazingCarrierPhase (-k) z * f z
  let P (x : Space3) := grazingCarrierPhase (-(d • (k-ξ))) x * g x
  have hNeg (k x : Space3) : Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) = grazingCarrierPhase (-k) x := by
    rw [grazingCarrierPhase, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]
  simp_rw [hNeg]
  change (fourierFactor : ℂ) * (∫ z, G z) =
    (((B⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-k) y) * ((fourierFactor : ℂ) * ∫ x, P x)
  have hJac : (∫ z, G z) = (d ^ 3 : ℝ) • ∫ x, G (y + d • x) := by
    have hScale := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3)
      (fun x : Space3 => G (x + y)) d (hR := hd.le)
    rw [finrank_euclideanSpace_fin, integral_add_right_eq_self] at hScale
    simp_rw [add_comm _ y] at hScale
    rw [hScale, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hd.ne'), one_smul]
  have hShift (x : Space3) : G (y + d • x) = (B : ℂ) * grazingCarrierPhase (-k) y * P x := by
    have hAdd : grazingCarrierPhase (-k) (y + d • x) =
        grazingCarrierPhase (-k) y * grazingCarrierPhase (-k) (d • x) := by
      unfold grazingCarrierPhase
      rw [← Complex.exp_add, inner_add_right]
      push_cast
      ring_nf
    have hPhase : grazingCarrierPhase (-k) (d • x) * grazingCarrierPhase ξ (d • x) =
        grazingCarrierPhase (-(d • (k-ξ))) x := by
      rw [phase_circle]
      unfold grazingCarrierPhase
      congr 2
      rw [inner_smul_right, inner_neg_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
      ring_nf
    have hScale : l • (d • x) = x := by
      rw [smul_smul, show l*d = 1 from mul_inv_cancel₀ hl.ne', one_smul]
    simp only [G, hProfile, hAdd, add_sub_cancel_left, hScale, P]
    rw [← hPhase]
    ring
  have hSq : B ^ 2 = l ^ 3 := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hl.le]
    ring
  have hB : B ≠ 0 := (mul_pos hl (Real.sqrt_pos.mpr hl)).ne'
  have hNorm : d ^ 3 * B = B⁻¹ := by
    dsimp only [d]
    rw [inv_pow, ← hSq, ← inv_pow, pow_two]
    exact inv_mul_cancel_right₀ hB _
  rw [hJac]
  simp_rw [hShift]
  rw [integral_const_mul, Complex.real_smul]
  calc
    _ = (((d ^ 3 * B : ℝ) : ℂ) * grazingCarrierPhase (-k) y) *
        ((fourierFactor : ℂ) * ∫ x, P x) := by push_cast; ring
    _ = _ := by rw [hNorm]

end QG.Scalar.Measurements.Stations
