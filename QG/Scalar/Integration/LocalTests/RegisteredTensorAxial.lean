import QG.Scalar.Integration.LocalTests.RegisteredTensorRotation
import QG.Scalar.Integration.LocalTests.RegisteredTensorSmooth

/-! Rotation through π/4 interchanges the two real screen directions.
Their contractions have real coefficients and the same overlap, so
the sum of the two squared profiles also determines the complex norm. -/

noncomputable section

open MeasureTheory
open scoped Matrix

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel QG.Scalar.Binding
open BindingInternalRotation (spatial)
open BindingSourceRotation (spinEntry)
open private spatial_axis from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

set_option autoImplicit false
set_option maxHeartbeats 1200000

private def eighthTurn (u : ℝ) (hu : 2 * u ^ 2 = 1) : VacancySO3 := by
  refine ⟨!![1, 0, 0; 0, u, -u; 0, u, u], Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' Axis ℝ).mpr ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · rw [Matrix.det_fin_three]
    simp
    nlinarith

private theorem turn_axial (u : ℝ) (hu : 2 * u ^ 2 = 1) (x y : ℂ) :
    turn (eighthTurn u hu) (axialTensor x y) = axialTensor (-y) x := by
  have h : 2 * (u : ℂ) ^ 2 = 1 := by exact_mod_cast hu
  funext d
  rcases d with ⟨i, j⟩ | d
  · fin_cases i <;> fin_cases j <;>
      simp [turn, axialTensor, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
        spinEntry, spatial_axis, eighthTurn] <;>
      first | linear_combination -y * h | linear_combination x * h | linear_combination y * h
  · simp [turn, axialTensor, Fintype.sum_sum_type, spinEntry]

private theorem axial_rotate (a : ℝ) (j : ℕ) (ρ : ℝ) (x y : ℂ) :
    power a j (ρ • axis 0) (axialTensor (-y) x) = power a j (ρ • axis 0) (axialTensor x y) := by
  let u := Real.sqrt 2 / 2
  have hu : 2 * u ^ 2 = 1 := by
    unfold u
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hFix : spatial (eighthTurn u hu) (axis 0) = axis 0 := by
    ext i
    rw [spatial_axis]
    fin_cases i <;> simp [axis, eighthTurn]
  simpa only [map_smul, hFix, turn_axial] using
    power_rotation a j (eighthTurn u hu) (ρ • axis 0) (axialTensor x y)

private def plus (k : Space3) : ℝ := k 1 ^ 2 - k 2 ^ 2

private def cross (k : Space3) : ℝ := 2 * k 1 * k 2

private theorem contract_axial (k : Space3) (x y : ℂ) :
    contraction (axialTensor x y) k = (plus k : ℂ) * x + (cross k : ℂ) * y := by
  simp [contraction, Fin.sum_univ_three, axialTensor, tt, plus, cross]
  ring

private theorem norm_axial (u v : ℝ) (x y : ℂ) :
    ‖(u : ℂ) * x + (v : ℂ) * y‖ ^ 2 + ‖(u : ℂ) * (-y) + (v : ℂ) * x‖ ^ 2 =
      (‖x‖ ^ 2 + ‖y‖ ^ 2) * (u ^ 2 + v ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im]
  ring

private theorem axial_raw_sq (a : ℝ) (j : ℕ) (p k : Space3) (x y : ℂ) (s : Spins 2) :
    ‖raw a j p k (axialTensor x y) s‖ ^ 2 + ‖raw a j p k (axialTensor (-y) x) s‖ ^ 2 =
      (‖x‖ ^ 2 + ‖y‖ ^ 2) *
        (‖raw a j p k (axialTensor 1 0) s‖ ^ 2 + ‖raw a j p k (axialTensor 0 1) s‖ ^ 2) := by
  let u := plus k + plus (p - k)
  let v := cross k + cross (p - k)
  let m := (Fields.ScalarConversion.bump a j k * Fields.ScalarConversion.bump a j (p - k) : ℝ)
  let z := (m : ℂ) * overlap k (p - k) s
  have h (b d : ℂ) :
      raw a j p k (axialTensor b d) s = z * ((u : ℂ) * b + (v : ℂ) * d) := by
    simp only [raw, contract_axial, z, u, v, m, Complex.ofReal_add]
    ring
  simp only [h, norm_mul, mul_pow, ← mul_add, norm_axial]
  simp only [mul_one, mul_zero, zero_add, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Exact scalar norm form on the complexified transverse screen. -/
theorem power_axial {a : ℝ} (ha : 0 < a) (j : ℕ) (ρ : ℝ) (x y : ℂ) :
    power a j (ρ • axis 0) (axialTensor x y) =
      (‖x‖ ^ 2 + ‖y‖ ^ 2) * power a j (ρ • axis 0) (axialTensor 1 0) := by
  let p := ρ • axis 0
  let P (v : Fibre) := power a j p v
  have pair : P (axialTensor x y) + P (axialTensor (-y) x) =
      (‖x‖ ^ 2 + ‖y‖ ^ 2) * (P (axialTensor 1 0) + P (axialTensor 0 1)) := by
    unfold P power
    rw [← integral_add (density_integrable ha j p _) (density_integrable ha j p _),
      ← integral_add (density_integrable ha j p _) (density_integrable ha j p _),
      ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun k => by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum, axial_raw_sq]
  have h₁ : P (axialTensor 0 1) = P (axialTensor 1 0) := by
    simpa only [neg_zero] using axial_rotate a j ρ 1 0
  have h₂ : P (axialTensor (-y) x) = P (axialTensor x y) := axial_rotate a j ρ x y
  rw [h₁, h₂] at pair
  change P (axialTensor x y) = _ * P (axialTensor 1 0)
  linarith only [pair]

end QG.Scalar.Integration.RegisteredTensor
