import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSchwartz
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! One normalized Gaussian envelope for all physical grazing launch waves. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped Matrix SchwartzMap ENNReal

open private grazingGaussianImag_initial from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati
open private grazingEval_quadratic from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEval
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private faceFlatComplexFourier_parseval from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality

set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem pilotGrazingLaunch :
    let Z := Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    ∃ b > (0:ℝ), ∃ g : 𝓢(Space3, ℂ),
      (∀ X, g X = pilotGrazingEval Z (MvPolynomial.C (b:ℂ)) (fun j => X j)) ∧
      (∫ X, ‖g X‖^2) = 1 ∧
      ∀ l > (0:ℝ), ∀ y p : Space3, ∃ f : 𝓢(Space3, ℂ),
        (∀ z, f z = pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z (MvPolynomial.C (b:ℂ))) z) ∧
        (∫ z, ‖f z‖^2) = 1 ∧ (∫ u, ‖faceFlatComplexFourier f u‖^2) = 1 := by
  intro Z
  obtain ⟨_, _, make⟩ := pilotGrazingSchwartz 0 (R := 1) le_rfl
  have hSym : Zᵀ = Z := by simp [Z, Matrix.transpose_smul]
  have hEntry (i j : Fin 3) : ‖Z i j‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [Z, Matrix.smul_apply, hij, smul_eq_mul]
  have hImag (x : Space3) : (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag Z x := by
    change (1/2 : ℝ) * ‖x‖^2 ≤ grazingGaussianImag (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) x
    rw [grazingGaussianImag_initial]
    exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)
  obtain ⟨g₀, hg₀, _⟩ := make Z (MvPolynomial.C 1) hSym hEntry hImag (by simp) (fun h => by
    rw [MvPolynomial.coeff_C]
    split <;> simp)
  have hg₀zero : g₀ (0 : Space3) = 1 := by
    rw [hg₀]
    dsimp only [pilotGrazingEval]
    rw [grazingEval_quadratic]
    simp
  let M := ∫ X, ‖g₀ X‖^2
  have hM : 0 < M := by
    have hInt : Integrable (fun X : Space3 => ‖g₀ X‖^2) volume :=
      (g₀.memLp 2 (volume : Measure Space3)).integrable_norm_pow (by decide)
    exact integral_pos_of_integrable_nonneg_nonzero (g₀.continuous.norm.pow 2) hInt
      (fun X => sq_nonneg ‖g₀ X‖) (x := 0) (by simp [hg₀zero])
  let b := (Real.sqrt M)⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hM)
  have hbSq : b^2 = M⁻¹ := by
    dsimp only [b]
    rw [inv_pow, Real.sq_sqrt hM.le]
  let g : 𝓢(Space3, ℂ) := b • g₀
  have hg (X : Space3) : g X = pilotGrazingEval Z (MvPolynomial.C (b : ℂ)) (fun j => X j) := by
    change b • g₀ X = _
    rw [hg₀]
    simp only [Complex.real_smul, pilotGrazingEval, MvPolynomial.eval_C, mul_one]
    exact mul_comm _ _
  have hgNorm : (∫ X, ‖g X‖^2) = 1 := by
    have hSq (X : Space3) : ‖g X‖^2 = b^2 * ‖g₀ X‖^2 := by
      change ‖b • g₀ X‖^2 = _
      rw [norm_smul, Real.norm_of_nonneg hb.le, mul_pow]
    simp_rw [hSq]
    rw [integral_const_mul, hbSq]
    exact inv_mul_cancel₀ hM.ne'
  refine ⟨b, hb, g, hg, hgNorm, ?_⟩
  intro l hl y p
  obtain ⟨f, hf, _⟩ :=
    pilotGrazingWave_fourier hl y (l^2 • p) (pilotGrazingEval Z (MvPolynomial.C (b : ℂ))) g hg
  let w (X : Space3) := ‖g X‖^2
  have hDensity (z : Space3) : ‖f z‖^2 = l^3 * w (l • (z-y)) := by
    rw [hf z, pilotGrazingWave, ← hg (l • (z-y))]
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hl.le (Real.sqrt_nonneg l)), phase_norm, mul_one]
    rw [mul_pow, mul_pow, Real.sq_sqrt hl.le]
    change l^2 * l * w (l • (z-y)) = _
    rw [← pow_succ]
  have hfNorm : (∫ z, ‖f z‖^2) = 1 := by
    simp_rw [hDensity]
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => w (l • z)) y,
      Measure.integral_comp_smul_of_nonneg volume w l (hR := hl.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
    change l^3 * ((l^3)⁻¹ * ∫ X, w X) = _
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]
    exact hgNorm
  refine ⟨f, hf, hfNorm, ?_⟩
  have hParseval := faceFlatComplexFourier_parseval f f
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal,
    Complex.ofReal_inj] at hParseval
  exact hParseval.trans hfNorm

end QG.Scalar.Measurements.Stations
