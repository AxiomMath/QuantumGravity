import QG.Scalar.Geometry.Flow.AmplitudeDerivative
import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Fields.Operators.InfraredGenerator

/-! Compare the Hamiltonian velocity and half-energy costs with the ordinary amplitude graph. -/

open Filter MeasureTheory QG.ScalarModel QG.Boson

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Geometry (weighted_amplitude_of_X)
open QG.Scalar.Geometry.Dirichlet (amplitude_velocity)
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private norm_congr from QG.Scalar.Geometry.Flow.Composition
open private infrared_scale_eq from QG.Scalar.Fields.Operators.InfraredGenerator

theorem stationVary_weights (c : Constants) {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ (1:ℝ),
      (∀ {g : Amp}, X 2 g →
        normAmp (toAmp c (vectorField g)) ≤ C *
          normAmp (weightedAmp g (fun p => Real.sqrt (ScalarModel.bracket p)))) ∧
      ∀ {v : Amp}, Geometry.AmpCore c v →
        Amplitude (weightedAmp (toAmp c v) (fun p => 1+b*‖p‖)) →
        normAmp (weightedAmp v (fun p => Real.sqrt (ScalarModel.bracket p))) ≤
          C * normAmp (weightedAmp (toAmp c v) (fun p => 1+b*‖p‖)) := by
  let w (p : Space3) := 1+b*‖p‖
  let half (p : Space3) := Real.sqrt (ScalarModel.bracket p)
  let outputWeight (p : Space3) := (Real.sqrt c.hbar)⁻¹ * Real.sqrt ‖p‖ / half p
  let inputWeight (p : Space3) := Real.sqrt (c.hbar * ‖p‖) * half p / w p
  let outputCost := (Real.sqrt c.hbar)⁻¹
  let inputCost := Real.sqrt c.hbar * (1+b⁻¹)
  let C := max 1 (max outputCost inputCost)
  have hOutCost : outputCost ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hInCost : inputCost ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hBracketOne (p : Space3) : 1 ≤ ScalarModel.bracket p :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hBracketPos (p : Space3) : 0 < ScalarModel.bracket p := zero_lt_one.trans_le (hBracketOne p)
  have hNormBracket (p : Space3) : ‖p‖ ≤ ScalarModel.bracket p :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hBracketAdd (p : Space3) : ScalarModel.bracket p ≤ 1+‖p‖ := by
    unfold ScalarModel.bracket
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg p]⟩
  have hHalfPos (p : Space3) : 0 < half p := Real.sqrt_pos.mpr (hBracketPos p)
  have hWPos (p : Space3) : 0 < w p := by dsimp only [w]; positivity
  have hHalfBound (p : Space3) : |half p| ≤ ScalarModel.bracket p ^ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hRoot : half p ≤ ScalarModel.bracket p :=
      Real.sqrt_le_iff.mpr ⟨(hBracketPos p).le, by nlinarith [sq_nonneg (ScalarModel.bracket p - 1), hBracketOne p]⟩
    exact hRoot.trans (by simpa only [pow_one] using pow_le_pow_right₀ (hBracketOne p) (by decide : 1 ≤ 2))
  have hOutBound (p : Space3) : |outputWeight p| ≤ outputCost := by
    have hNonneg : 0 ≤ outputWeight p := by dsimp only [outputWeight]; positivity
    rw [abs_of_nonneg hNonneg]
    change ((Real.sqrt c.hbar)⁻¹ * Real.sqrt ‖p‖) / half p ≤ outputCost
    rw [div_le_iff₀ (hHalfPos p)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hNormBracket p)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hInBound (p : Space3) : |inputWeight p| ≤ inputCost := by
    have hNonneg : 0 ≤ inputWeight p := by dsimp only [inputWeight]; positivity
    have hRoot : Real.sqrt ‖p‖ * half p ≤ ScalarModel.bracket p :=
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hNormBracket p)) (Real.sqrt_nonneg _)).trans_eq
        (by rw [← pow_two, Real.sq_sqrt (hBracketPos p).le])
    have hRadial : 1+‖p‖ ≤ (1+b⁻¹)*w p := by
      dsimp only [w]
      rw [add_mul, one_mul, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
      linarith only [mul_nonneg hb.le (norm_nonneg p), inv_nonneg.mpr hb.le]
    rw [abs_of_nonneg hNonneg]
    change (Real.sqrt (c.hbar * ‖p‖) * half p) / w p ≤ inputCost
    rw [div_le_iff₀ (hWPos p)]
    calc
      _ = Real.sqrt c.hbar * (Real.sqrt ‖p‖ * half p) := by rw [Real.sqrt_mul c.quantum.le, mul_assoc]
      _ ≤ Real.sqrt c.hbar * ScalarModel.bracket p := mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt c.hbar * ((1+b⁻¹)*w p) :=
        mul_le_mul_of_nonneg_left ((hBracketAdd p).trans hRadial) (Real.sqrt_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hBounded {f : Amp} (hf : Amplitude f) {q : Space3 → ℝ} (hq : Measurable q)
      {A : ℝ} (hA : ∀ p, |q p| ≤ A) :
      Amplitude (weightedAmp f q) ∧ normAmp (weightedAmp f q) ≤ A * normAmp f := by
    have hX : X 0 f := by simpa only [X, xWeight_zero_eq] using hf
    simpa only [xNorm, xWeight_zero_eq] using
      weighted_amplitude_of_X hX hq (fun p => by simpa only [pow_zero, mul_one] using hA p)
  have hHalfMeas : Measurable half := by unfold half ScalarModel.bracket; fun_prop
  have hOutMeas : Measurable outputWeight := by unfold outputWeight half ScalarModel.bracket; fun_prop
  have hInMeas : Measurable inputWeight := by unfold inputWeight half w ScalarModel.bracket; fun_prop
  refine ⟨C, le_max_left _ _, ?_, ?_⟩
  · intro g hg
    have hHalf := (weighted_amplitude_of_X hg hHalfMeas (B := 1) (fun p => by
      simpa only [one_mul] using hHalfBound p)).1
    obtain ⟨hOut, hOutNorm⟩ := hBounded hHalf hOutMeas hOutBound
    have hEq : toAmp c (vectorField g) = (-Complex.I) • weightedAmp (weightedAmp g half) outputWeight := by
      funext p i
      change (Real.sqrt (c.hbar * ‖p‖))⁻¹ • (-Complex.I * (‖p‖:ℂ) * g p i) =
        (-Complex.I) • (outputWeight p • (half p • g p i))
      have hCancel : outputWeight p * half p = outputCost * Real.sqrt ‖p‖ :=
        div_mul_cancel₀ _ (hHalfPos p).ne'
      rw [smul_smul, hCancel, show outputCost = (Real.sqrt c.hbar)⁻¹ from rfl, ← infrared_scale_eq c p]
      simp only [Complex.real_smul, Complex.ofReal_mul, smul_eq_mul]
      ring
    rw [← ampLp_norm (amplitude_velocity c hg), hEq, ampLp_smul _ hOut,
      norm_smul, norm_neg, Complex.norm_I, one_mul, ampLp_norm hOut]
    exact hOutNorm.trans (mul_le_mul_of_nonneg_right hOutCost (Real.sqrt_nonneg _))
  · intro v _ hV
    have hEq : weightedAmp v half =ᵐ[volume]
        weightedAmp (weightedAmp (toAmp c v) w) inputWeight := by
      filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with p hp
      have hEnergy : Real.sqrt (c.hbar * ‖p‖) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hp))).ne'
      change half p • v p = inputWeight p • (w p • ((Real.sqrt (c.hbar * ‖p‖))⁻¹ • v p))
      have hCancel : inputWeight p * w p = Real.sqrt (c.hbar * ‖p‖) * half p :=
        div_mul_cancel₀ _ (hWPos p).ne'
      rw [smul_smul (inputWeight p) (w p), hCancel, smul_smul,
        mul_comm (Real.sqrt (c.hbar * ‖p‖)) (half p), mul_assoc, mul_inv_cancel₀ hEnergy, mul_one]
    rw [norm_congr hEq]
    exact (hBounded hV hInMeas hInBound).2.trans
      (mul_le_mul_of_nonneg_right hInCost (Real.sqrt_nonneg _))

end QG.Scalar.Measurements.Stations
