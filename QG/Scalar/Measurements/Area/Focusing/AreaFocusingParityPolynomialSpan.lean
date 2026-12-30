import QG.Scalar.Measurements.Area.Focusing.AreaFocusingConstantParity
import QG.Scalar.Measurements.Area.Focusing.FischerDecomposition

/-! Unnormalized polar and odd fields of harmonic polynomials lie in the canonical span. -/

noncomputable section

open Set Matrix MvPolynomial QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers

namespace QG.Scalar.Laboratory

open private tensorMode from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private harmonicPolynomial_hessian_sum from QG.Scalar.Measurements.Area.Focusing.AreaFocusingConstantParity
open private pderiv_degree_zero from QG.Scalar.Measurements.Area.Focusing.FischerDecomposition

private def parityPolynomialSpan : Submodule ℝ (Angle → Mat3) :=
  Submodule.span ℝ (Set.range (tensorMode modes))

private def polarPolynomialField {l : ℕ} (P : HarmonicPolynomial l) : Angle → Mat3 :=
  fun n => sphereHess (harmonicFunction P) n.val

private def oddPolynomialField {l : ℕ} (P : HarmonicPolynomial l) : Angle → Mat3 :=
  fun n => crossMatrix n.val * polarPolynomialField P n

private def parityPolynomialIndex (t : Species) {l : ℕ} (hl : 2 ≤ l) (j : Fin (2*l+1)) :
    ModeIndex := ⟨t,l,j,fun _ => hl⟩

private def tensorModeNormalization (l : ℕ) : ℝ :=
  Real.sqrt (2 / (((l : ℝ) * (l+1)) * ((l : ℝ) * (l+1)-2)))

private theorem tensorModeNormalization_ne_zero {l : ℕ} (hl : 2 ≤ l) :
    tensorModeNormalization l ≠ 0 := by
  have hℝ : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hPos : 0 < (l : ℝ) * ((l : ℝ)+1) - 2 := by nlinarith
  exact (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by positivity) hPos))).ne'

private theorem tensorMode_polar_polynomial {l : ℕ} (hl : 2 ≤ l) (j : Fin (2*l+1)) :
    tensorMode modes (parityPolynomialIndex .polar hl j) =
      tensorModeNormalization l • polarPolynomialField (normalizedHarmonicPolynomial l j) := by
  funext n
  simp [tensorMode,parityPolynomialIndex,tensorHarmonic,angular,Harmonics.atMode,
    tensorModeNormalization,polarPolynomialField,modes]

private theorem tensorMode_odd_polynomial {l : ℕ} (hl : 2 ≤ l) (j : Fin (2*l+1)) :
    tensorMode modes (parityPolynomialIndex .odd hl j) =
      tensorModeNormalization l • oddPolynomialField (normalizedHarmonicPolynomial l j) := by
  have hS (n : Angle) :
      (crossMatrix n.val * sphereHess (modes.Y l j) n.val)ᵀ =
        crossMatrix n.val * sphereHess (modes.Y l j) n.val :=
    crossMatrix_ttproject_symm _ (mem_sphere_zero_iff_norm.mp n.property) _
      (cartesianHessian_symm (modes.smooth l j 2) n.val)
  funext n
  have hScale (A : Mat3) : (2 : ℝ)⁻¹ • (A+A) = A := by
    rw [← two_smul ℝ A,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
  change tensorModeNormalization l • ((2 : ℝ)⁻¹ •
      (crossMatrix n.val * sphereHess (modes.Y l j) n.val +
        (crossMatrix n.val * sphereHess (modes.Y l j) n.val)ᵀ)) =
    tensorModeNormalization l • (crossMatrix n.val * sphereHess (modes.Y l j) n.val)
  rw [hS,hScale]

private theorem polarPolynomialField_low {l : ℕ} (hl : l < 2) (P : HarmonicPolynomial l) :
    polarPolynomialField P = 0 := by
  funext n
  have hh : cartesianHessian (harmonicFunction P) n.val = 0 := by
    ext i j
    have hd : (pderiv i P.val.val).IsHomogeneous 0 := by
      have h : l - 1 = 0 := by omega
      simpa only [h] using P.val.property.pderiv (i := i)
    simp only [cartesianHessian, Matrix.of_apply, harmonicFunction, partialD_polynomialFunction,
      pderiv_degree_zero hd j, polynomialFunction_zero, Pi.zero_apply, Matrix.zero_apply]
  change TTproject n.val (cartesianHessian (harmonicFunction P) n.val) = 0
  simp [hh,TTproject]

private theorem polarPolynomialField_basis_mem {l : ℕ} (hl : 2 ≤ l) (j : Fin (2*l+1)) :
    polarPolynomialField (normalizedHarmonicPolynomial l j) ∈ parityPolynomialSpan := by
  have hm : tensorMode modes (parityPolynomialIndex .polar hl j) ∈ parityPolynomialSpan :=
    Submodule.subset_span ⟨_,rfl⟩
  rw [tensorMode_polar_polynomial hl j] at hm
  have h := parityPolynomialSpan.smul_mem (tensorModeNormalization l)⁻¹ hm
  rwa [smul_smul,inv_mul_cancel₀ (tensorModeNormalization_ne_zero hl),one_smul] at h

private theorem oddPolynomialField_basis_mem {l : ℕ} (hl : 2 ≤ l) (j : Fin (2*l+1)) :
    oddPolynomialField (normalizedHarmonicPolynomial l j) ∈ parityPolynomialSpan := by
  have hm : tensorMode modes (parityPolynomialIndex .odd hl j) ∈ parityPolynomialSpan :=
    Submodule.subset_span ⟨_,rfl⟩
  rw [tensorMode_odd_polynomial hl j] at hm
  have h := parityPolynomialSpan.smul_mem (tensorModeNormalization l)⁻¹ hm
  rwa [smul_smul,inv_mul_cancel₀ (tensorModeNormalization_ne_zero hl),one_smul] at h

private theorem polarPolynomialField_mem {l : ℕ} (P : HarmonicPolynomial l) :
    polarPolynomialField P ∈ parityPolynomialSpan := by
  by_cases hl : 2 ≤ l
  · have he : polarPolynomialField P =
        ∑ j : Fin (2*l+1), (normalizedHarmonicBasis l).repr P j •
          polarPolynomialField (normalizedHarmonicPolynomial l j) := by
      funext n
      simpa only [polarPolynomialField,Finset.sum_apply,Pi.smul_apply,modes] using harmonicPolynomial_hessian_sum P n.val
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (polarPolynomialField_basis_mem hl j)
  · rw [polarPolynomialField_low (by omega)]
    exact parityPolynomialSpan.zero_mem

private theorem oddPolynomialField_mem {l : ℕ} (P : HarmonicPolynomial l) :
    oddPolynomialField P ∈ parityPolynomialSpan := by
  by_cases hl : 2 ≤ l
  · have he : oddPolynomialField P =
        ∑ j : Fin (2*l+1), (normalizedHarmonicBasis l).repr P j •
          oddPolynomialField (normalizedHarmonicPolynomial l j) := by
      funext n
      simp only [oddPolynomialField,polarPolynomialField,Finset.sum_apply,Pi.smul_apply]
      rw [harmonicPolynomial_hessian_sum P n.val, Finset.mul_sum]
      simp only [Matrix.mul_smul,modes]
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (oddPolynomialField_basis_mem hl j)
  · have he : oddPolynomialField P = 0 := by
      funext n
      simp [oddPolynomialField,polarPolynomialField_low (by omega) P]
    rw [he]
    exact parityPolynomialSpan.zero_mem

private theorem parityCurl_double (n : Angle) (A : Mat3) :
    crossMatrix n.val * (crossMatrix n.val * TTproject n.val A) = -TTproject n.val A := by
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have h := crossMatrix_transpose_mul n.val hn
  rw [crossMatrix_transpose,Matrix.neg_mul,neg_eq_iff_eq_neg] at h
  rw [← Matrix.mul_assoc,h,Matrix.neg_mul,project_mul_ttproject _ hn]

end QG.Scalar.Laboratory
