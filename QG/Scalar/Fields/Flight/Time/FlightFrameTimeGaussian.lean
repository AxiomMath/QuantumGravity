import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunch
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! A grazing launch probe with a unit-amplitude Gaussian Fourier transform. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Measurements.Stations MeasureTheory
open scoped Matrix SchwartzMap InnerProductSpace

open private grazingEval_quadratic from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEval
open private faceFlatComplexFourier_apply from QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
open private fourierFactor fourierFactor_ne from QG.Boson.Labels.Fourier

set_option autoImplicit false

private theorem timeGaussian_eval (c : ℂ) (x : Space3) :
    pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) (MvPolynomial.C c) (fun j => x j) =
      Complex.exp (-(‖x‖ : ℂ)^2 / 2) * c := by
  have hEntry (i j : Axis) :
      (Complex.I • (1 : Matrix Axis Axis ℂ)) i j * ((x i : ℂ) * (x j : ℂ)) =
        if j = i then Complex.I * (x i : ℂ)^2 else 0 := by
    by_cases h : j = i
    · subst j
      simp [Matrix.smul_apply, pow_two]
    · simp [Matrix.smul_apply, h, Ne.symm h]
  have hNorm : (∑ i : Axis, (x i : ℂ)^2) = (‖x‖ : ℂ)^2 := by
    exact_mod_cast (EuclideanSpace.real_norm_sq_eq x).symm
  simp only [pilotGrazingEval, grazingEval_quadratic, map_one, mul_one, MvPolynomial.eval_C]
  apply congrArg (fun z : ℂ => Complex.exp z * c)
  simp_rw [hEntry, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, hNorm]
  calc
    _ = Complex.I^2 * (‖x‖ : ℂ)^2 / 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

theorem flight_frame_time_gaussian :
    ∃ (p : MvPolynomial Axis ℂ) (g : 𝓢(Space3, ℂ)),
      (∀ x : Space3, g x = pilotGrazingEval (Complex.I • (1 : Matrix Axis Axis ℂ)) p
        (fun j => x j)) ∧
      ∀ k : Space3, faceFlatComplexFourier g k = (Real.exp (-‖k‖^2/2) : ℂ) := by
  obtain ⟨r, hr, f, hf, _, _⟩ := pilotGrazingLaunch
  let g₀ : 𝓢(Space3, ℂ) := ((r : ℂ)⁻¹) • f
  have hg₀ (x : Space3) : g₀ x = Complex.exp (-(‖x‖ : ℂ)^2 / 2) := by
    change (r : ℂ)⁻¹ * f x = _
    rw [hf x, timeGaussian_eval]
    calc
      _ = ((r : ℂ)⁻¹ * (r : ℂ)) * Complex.exp (-(‖x‖ : ℂ)^2 / 2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
  let b : ℂ := 1/2
  have hb : 0 < b.re := by norm_num [b, Complex.div_re]
  let C : ℂ := (fourierFactor : ℂ) *
    ((Real.pi : ℂ) / b) ^ (Module.finrank ℝ Space3 / 2 : ℂ)
  have hC : C ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr fourierFactor_ne) ?_
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl
      (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num [b])))
  let g : 𝓢(Space3, ℂ) := C⁻¹ • g₀
  have hg (x : Space3) : g x = Complex.exp (-(‖x‖ : ℂ)^2 / 2) * C⁻¹ := by
    change C⁻¹ * g₀ x = _
    rw [hg₀ x, mul_comm]
  refine ⟨MvPolynomial.C C⁻¹, g, fun x => (hg x).trans (timeGaussian_eval C⁻¹ x).symm, ?_⟩
  intro k
  have hIntegrand (x : Space3) :
      Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * g x =
        C⁻¹ * Complex.exp (-b * (‖x‖ : ℂ)^2 + (-Complex.I) * ⟪k,x⟫_ℝ) := by
    rw [hg x]
    calc
      _ = C⁻¹ * (Complex.exp (-(‖x‖ : ℂ)^2 / 2) * Complex.exp (-Complex.I * ⟪k,x⟫_ℝ)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        dsimp [b]
        ring
  have hExponent :
      (-Complex.I)^2 * (‖k‖ : ℂ)^2 / (4*b) = ((-‖k‖^2/2 : ℝ) : ℂ) := by
    push_cast
    rw [neg_sq, Complex.I_sq]
    dsimp [b]
    ring
  rw [faceFlatComplexFourier_apply]
  simp_rw [hIntegrand]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb,
    hExponent, ← Complex.ofReal_exp]
  calc
    _ = C⁻¹ * (C * (Real.exp (-‖k‖^2/2) : ℂ)) := by dsimp [C]; ring
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]

end QG.Scalar.Fields
