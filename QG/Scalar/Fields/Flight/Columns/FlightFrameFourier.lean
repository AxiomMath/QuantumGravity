import QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
import QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical

/-! Pointwise inversion in angular momentum coordinates. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Geometry
open private frequencyScale frequencyScale_pos fourierFactor fourierFactor_jacobian
  from QG.Boson.Labels.Fourier

set_option autoImplicit false

private theorem frame_fourier_inv_conj_reflect (f : Space3 → ℂ) (y : Space3) :
    𝓕⁻ (fun k => conj (f (-k))) y = conj (𝓕⁻ f y) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_conj]
  rw [← integral_neg_eq_self (fun k : Space3 =>
    conj (Complex.exp (↑(2 * Real.pi * ⟪k, y⟫_ℝ) * Complex.I) • f k)) volume]
  apply integral_congr_ae
  exact .of_forall fun k => by
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul, map_neg, neg_neg]

theorem flight_frame_fourier (g : 𝓢(Space3, ℂ)) (x : Space3) :
    radialAngularInverse (faceFlatComplexFourier g) x = g x ∧
    radialAngularInverse (fun k => conj (faceFlatComplexFourier g (-k))) x = conj (g x) := by

  let F (k : Space3) := Complex.exp (↑(frequencyScale * ⟪k, x⟫_ℝ) * Complex.I) • (𝓕 g) k
  have hTerm (k : Space3) :
      Complex.exp (↑(frequencyScale * ⟪k, frequencyScale⁻¹ • x⟫_ℝ) * Complex.I) •
        faceFlatComplexFourier g k = fourierFactor • F (frequencyScale⁻¹ • k) := by
    change (_ : ℂ) • (fourierFactor • (𝓕 g) (frequencyScale⁻¹ • k)) = _
    dsimp only [F]
    rw [real_inner_smul_right, real_inner_smul_left, smul_comm]
  have hF : (∫ k, F k) = g x := by
    calc
      (∫ k, F k) = 𝓕⁻ ((𝓕 g : 𝓢(Space3, ℂ)) : Space3 → ℂ) x := by
        rw [Real.fourierInv_eq']; rfl
      _ = (𝓕⁻ (𝓕 g)) x := (congrFun (SchwartzMap.fourierInv_coe (𝓕 g)) x).symm
      _ = g x := by rw [FourierTransform.fourierInv_fourier_eq]
  have hInv : radialAngularInverse (faceFlatComplexFourier g) x = g x := by
    change fourierFactor • 𝓕⁻ (faceFlatComplexFourier g : Space3 → ℂ) (frequencyScale⁻¹ • x) = _
    rw [Real.fourierInv_eq']
    change fourierFactor • (∫ k,
      Complex.exp (↑(frequencyScale * ⟪k, frequencyScale⁻¹ • x⟫_ℝ) * Complex.I) •
        faceFlatComplexFourier g k) = _
    rw [integral_congr_ae (.of_forall hTerm), integral_smul,
      Measure.integral_comp_inv_smul_of_nonneg volume F frequencyScale_pos.le,
      finrank_euclideanSpace_fin, hF, smul_smul, smul_smul, ← pow_two,
      fourierFactor_jacobian, one_smul]
  refine ⟨hInv, ?_⟩
  rw [← hInv, radialAngularInverse, radialAngularInverse, map_mul, Complex.conj_ofReal,
    frame_fourier_inv_conj_reflect]

end QG.Scalar.Fields
