import QG.Scalar.Measurements.Area.Synthesis.MeshQuadraticMoment
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Matrix.Spectrum

/-! Orthogonal diagonalization of a finite Wick quadratic on the original
standard Gaussian product measure. -/

noncomputable section

open MeasureTheory ProbabilityTheory QG.Boson Matrix Finset WithLp
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

variable {n : ℕ}

private theorem wickQuad_trace (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    wickQuad B x = dotProduct x (B *ᵥ x) - B.trace := by
  simp_rw [wickQuad, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  change (∑ i : Fin n, ∑ j : Fin n, B i j * (x i * x j)) - (∑ i, B i i) =
    (∑ i : Fin n, x i * ∑ j : Fin n, B i j * x j) - (∑ i, B i i)
  simp_rw [mul_sum]
  refine congrArg₂ (· - ·) (sum_congr rfl fun i _ => ?_) rfl
  exact sum_congr rfl fun j _ => by ring

private theorem wickQuad_diag_eq (eig : Fin n → ℝ) (x : Fin n → ℝ) :
    wickQuad (Matrix.diagonal eig) x = ∑ i, eig i * (x i^2 - 1) := by
  unfold wickQuad
  apply sum_congr rfl
  intro i _
  simp [Matrix.diagonal_apply, ite_mul, Finset.sum_ite_eq, pow_two]

private theorem wickQuad_eigenbasis (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (x : Fin n → ℝ) :
    wickQuad B (ofLp (∑ j, x j • hB.eigenvectorBasis j)) =
      ∑ i, hB.eigenvalues i * (x i^2 - 1) := by
  have hEig (j : Fin n) :
      B.toEuclideanLin (hB.eigenvectorBasis j) = hB.eigenvalues j • hB.eigenvectorBasis j := by
    apply WithLp.ofLp_injective 2
    exact hB.mulVec_eigenvectorBasis j
  let u : EuclideanSpace ℝ (Fin n) := ∑ j, x j • hB.eigenvectorBasis j
  have hu : B.toEuclideanLin u = ∑ j, (x j * hB.eigenvalues j) • hB.eigenvectorBasis j := by
    simp only [u, map_sum, map_smul, hEig, smul_smul]
  change wickQuad B (ofLp u) = _
  rw [wickQuad_trace, hB.trace_eq_sum_eigenvalues]
  have hi : dotProduct (ofLp u) (B *ᵥ ofLp u) = ⟪u, B.toEuclideanLin u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [hi, hu]
  change ⟪(∑ j, x j • hB.eigenvectorBasis j),
    (∑ j, (x j * hB.eigenvalues j) • hB.eigenvectorBasis j)⟫_ℝ - ∑ i, hB.eigenvalues i = _
  rw [hB.eigenvectorBasis.orthonormal.inner_sum]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  refine congrArg₂ (· - ·) (sum_congr rfl fun i _ => ?_) rfl
  change x i * (x i * hB.eigenvalues i) = hB.eigenvalues i * x i^2
  ring

/-- Integrating a function of the Wick quadratic is the same as using
its diagonal version on independent standard coordinates. -/
theorem wickQuad_integral_diag (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ x, g (wickQuad B x) ∂gaussLaw 0) =
      ∫ x, g (wickQuad (Matrix.diagonal hB.eigenvalues) x) ∂gaussLaw 0 := by
  let f := fun x : EuclideanSpace ℝ (Fin n) => g (wickQuad B (ofLp x))
  have hf₀ : Continuous (fun x : EuclideanSpace ℝ (Fin n) => wickQuad B (ofLp x)) := by
    unfold wickQuad
    fun_prop
  have hf : Measurable f := hg.comp hf₀.measurable
  calc
    _ = ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) hf.aestronglyMeasurable]
      rfl
    _ = _ := by
      rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
        integral_map ((Finset.measurable_sum _
          (fun i _ => (measurable_pi_apply i).smul_const (hB.eigenvectorBasis i))).aemeasurable)
          hf.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [show f (∑ j, x j • hB.eigenvectorBasis j) =
        g (wickQuad B (ofLp (∑ j, x j • hB.eigenvectorBasis j))) by rfl,
        wickQuad_eigenbasis B hB, wickQuad_diag_eq]

private theorem wickQuad_eigen_sq_sum (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    (∑ i, hB.eigenvalues i ^ 2) = ∑ i, ∑ j, B i j ^ 2 := by
  have hd : ∀ i j, (Matrix.diagonal hB.eigenvalues) i j =
      (Matrix.diagonal hB.eigenvalues) j i := by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [h, Ne.symm h]
  have he := wickQuad_integral_diag B hB (fun t => t^2) (by fun_prop)
  rw [wickQuad_sq B (fun i j => hB.isSymm.apply j i), wickQuad_sq _ hd] at he
  have hi (i : Fin n) : (∑ j, (Matrix.diagonal hB.eigenvalues) i j ^ 2) =
      hB.eigenvalues i ^ 2 := by
    simp [Matrix.diagonal_apply, ite_pow]
  simp only [hi] at he
  linarith only [he]

theorem wickQuad_exp_integrable (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (t : ℝ) (ht : ∀ i, t * hB.eigenvalues i < 1/2) :
    Integrable (fun x => Real.exp (t * wickQuad B x)) (gaussLaw 0) := by
  let f := fun x : EuclideanSpace ℝ (Fin n) => Real.exp (t * wickQuad B (ofLp x))
  have hf : Continuous f := by
    unfold f wickQuad
    fun_prop
  have hto : Measurable (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
  have hExpand : Measurable (fun (x : Fin n → ℝ) => ∑ i, x i • hB.eigenvectorBasis i) :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).smul_const _)
  change Integrable (f ∘ toLp 2) (gaussLaw 0)
  rw [← integrable_map_measure hf.aestronglyMeasurable hto.aemeasurable]
  change Integrable f ((Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (toLp 2))
  rw [map_pi_eq_stdGaussian, stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    integrable_map_measure hf.aestronglyMeasurable hExpand.aemeasurable]
  simp_rw [Function.comp_def, f, wickQuad_eigenbasis, mul_sum, ← mul_assoc t, Real.exp_sum]
  exact Integrable.fintype_prod fun i => gaussian_centeredSquare_exp_integrable (ht i)

theorem wickQuad_exp_bound (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    {σ : ℝ} (hσ : 0 ≤ σ) (hSize : ∑ i, ∑ j, B i j ^ 2 ≤ σ^2)
    (t : ℝ) (ht : |t| * σ ≤ 1/4) :
    (∫ x, Real.exp (t * wickQuad B x) ∂gaussLaw 0) ≤ Real.exp (4 * t^2 * σ^2) := by
  rw [wickQuad_integral_diag B hB (fun z => Real.exp (t*z)) (by fun_prop)]
  simp_rw [wickQuad_diag_eq]
  have he (i : Fin n) : |t * hB.eigenvalues i| ≤ 1/4 := by
    have hh : hB.eigenvalues i ^ 2 ≤ σ^2 :=
      (single_le_sum (f := fun j => hB.eigenvalues j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans
        ((wickQuad_eigen_sq_sum B hB).trans_le hSize)
    have hEig : |hB.eigenvalues i| ≤ σ := by
      apply (sq_le_sq₀ (abs_nonneg _) hσ).mp
      simpa only [sq_abs] using hh
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hEig (abs_nonneg _)).trans ht
  refine (gaussian_diag_exp_bound _ t he).trans (Real.exp_le_exp.mpr ?_)
  rw [wickQuad_eigen_sq_sum]
  gcongr

end QG.Scalar.Measurements.Area.Synthesis
