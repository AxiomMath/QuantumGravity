import QG.Boson.Gaussian.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A second-order bound for the Gaussian phase after subtracting its linear term. -/

noncomputable section
open MeasureTheory
namespace QG.Boson
open Recognition

private theorem phase_remainder_le (s : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)‖ ≤ 2 * s ^ 2 := by
  have hnorm : ‖Complex.I * (s : ℂ)‖ = ‖s‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  suffices h : ‖Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)‖ ≤
      2 * ‖s‖ ^ 2 by
    simpa only [Real.norm_eq_abs, sq_abs] using h
  by_cases hs : ‖s‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le (by rwa [hnorm] :
        ‖Complex.I * (s : ℂ)‖ ≤ 1)
    rw [hnorm] at h
    linarith [sq_nonneg ‖s‖]
  · calc
      _ ≤ ‖Complex.exp (Complex.I * (s : ℂ)) - 1‖ + ‖Complex.I * (s : ℂ)‖ :=
        norm_sub_le _ _
      _ ≤ ‖s‖ + ‖s‖ := add_le_add Real.norm_exp_I_mul_ofReal_sub_one_le hnorm.le
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (le_of_not_ge hs) (norm_nonneg s)
        rw [one_mul, ← pow_two] at h
        linarith

/-- The Gaussian character weighted by a real phase has a quadratic error after
subtracting its constant and linear terms. -/
theorem gauss_remainder {n : ℕ} (a : Fin n → ℝ) {p : (Fin n → ℝ) → ℝ}
    (hp : MemLp p 2 (gaussLaw 0)) (t : ℝ) :
    ‖(∫ x, gaussChar a x * wave t (p x) ∂gaussLaw 0) -
      (∫ x, gaussChar a x ∂gaussLaw 0) -
      Complex.I * (t : ℂ) * (∫ x, gaussChar a x * (p x : ℂ) ∂gaussLaw 0)‖ ≤
      2 * t ^ 2 * ∫ x, p x ^ 2 ∂gaussLaw 0 := by
  have hnorm (x : Fin n → ℝ) : ‖gaussChar a x‖ = 1 := by
    simpa only [gaussChar, wave, neg_one_mul, one_mul, Complex.ofReal_neg, mul_neg, neg_mul] using
      waveNorm (-1) (∑ i, a i * x i)
  have hCharM : AEStronglyMeasurable (gaussChar a) (gaussLaw 0) :=
    (gaussBB a).1.aestronglyMeasurable
  have hChar := Integrable.of_bound hCharM 1 (ae_of_all _ fun x => (hnorm x).le)
  have hWaveM := (waveBB t).1.comp_aemeasurable hp.aestronglyMeasurable.aemeasurable
  have hWave : Integrable (fun x => gaussChar a x * wave t (p x)) (gaussLaw 0) := by
    apply Integrable.of_bound (hCharM.mul hWaveM.aestronglyMeasurable) 1
    exact ae_of_all _ fun x => by
      change ‖gaussChar a x * wave t (p x)‖ ≤ 1
      rw [norm_mul, hnorm, waveNorm, mul_one]
  have hp₁ : Integrable p (gaussLaw 0) := hp.integrable (by norm_num)
  have hLinear := hp₁.ofReal.bdd_mul hCharM (ae_of_all _ fun x => (hnorm x).le)
  let c := Complex.I * (t : ℂ)
  let R (x : Fin n → ℝ) := gaussChar a x * (wave t (p x) - 1 - c * (p x : ℂ))
  have hR_eq (x : Fin n → ℝ) :
      R x = gaussChar a x * wave t (p x) - gaussChar a x - c * (gaussChar a x * (p x : ℂ)) := by
    dsimp [R]
    ring
  have hDifference : Integrable (fun x => gaussChar a x * wave t (p x) - gaussChar a x)
      (gaussLaw 0) := hWave.sub hChar
  have hR : Integrable R (gaussLaw 0) :=
    (hDifference.sub (hLinear.const_mul c)).congr (ae_of_all _ fun x => (hR_eq x).symm)
  have hIntegral : (∫ x, R x ∂gaussLaw 0) =
      (∫ x, gaussChar a x * wave t (p x) ∂gaussLaw 0) -
        (∫ x, gaussChar a x ∂gaussLaw 0) -
        c * (∫ x, gaussChar a x * (p x : ℂ) ∂gaussLaw 0) := by
    calc
      _ = ∫ x, (gaussChar a x * wave t (p x) - gaussChar a x) -
          c * (gaussChar a x * (p x : ℂ)) ∂gaussLaw 0 := integral_congr_ae (ae_of_all _ hR_eq)
      _ = (∫ x, gaussChar a x * wave t (p x) - gaussChar a x ∂gaussLaw 0) -
          (∫ x, c * (gaussChar a x * (p x : ℂ)) ∂gaussLaw 0) :=
        integral_sub hDifference (hLinear.const_mul c)
      _ = _ := by rw [integral_sub hWave hChar, integral_const_mul]
  change ‖_ - _ - c * _‖ ≤ _
  rw [← hIntegral, ← integral_const_mul]
  refine (norm_integral_le_integral_norm R).trans
    (integral_mono hR.norm (hp.integrable_sq.const_mul (2 * t ^ 2)) (fun x => ?_))
  simpa only [R, norm_mul, hnorm, one_mul, wave, c, Complex.ofReal_mul, mul_pow, mul_assoc]
    using phase_remainder_le (t * p x)

end QG.Boson
