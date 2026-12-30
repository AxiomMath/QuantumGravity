import QG.Scalar.Measurements.Area.Synthesis.MeshJetTransfer

/-! The real parameter exponent in finite coordinates. Ordinary jet
operator norms can be bounded by absolute sums of entries. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

variable {ι : Type*} [Fintype ι]

private def coordinateLinear (a : ι → ℂ) : (ι → ℝ) →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (a i)

private theorem coordinateLinear_apply (a : ι → ℂ) (u : ι → ℝ) :
    coordinateLinear a u = ∑ i, (u i : ℂ) * a i := by
  simp only [coordinateLinear, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Complex.real_smul]

private def coordinateHessian (a : ι → ι → ℂ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (coordinateLinear (a i))

private theorem coordinateHessian_apply (a : ι → ι → ℂ) (u v : ι → ℝ) :
    coordinateHessian a u v = ∑ i, ∑ j, (u i : ℂ) * v j * a i j := by
  simp only [coordinateHessian, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_apply, coordinateLinear_apply, Complex.real_smul, mul_sum,
    mul_assoc]

/-- The canonical continuous quadratic polynomial attached to a symmetric
matrix of complex coefficient functions at a single Gaussian point. -/
def AffineQuadratic.ofCoordinates (c : ℂ) (l : ι → ℂ) (h : ι → ι → ℂ)
    (hs : ∀ i j, h i j = h j i) : AffineQuadratic (ι → ℝ) where
  constant := c
  linear := coordinateLinear l
  hessian := coordinateHessian h
  symmetric := by
    intro u v
    simp only [coordinateHessian_apply]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring

theorem AffineQuadratic.ofCoordinates_value (c : ℂ) (l : ι → ℂ) (h : ι → ι → ℂ)
    (hs : ∀ i j, h i j = h j i) (u : ι → ℝ) :
    (AffineQuadratic.ofCoordinates c l h hs).value u =
      c + (∑ i, (u i : ℂ) * l i) + (∑ i, ∑ j, (u i : ℂ) * u j * h i j) / 2 := by
  simp only [AffineQuadratic.value, AffineQuadratic.ofCoordinates,
    coordinateLinear_apply, coordinateHessian_apply]

theorem AffineQuadratic.ofCoordinates_slope (c : ℂ) (l : ι → ℂ) (h : ι → ι → ℂ)
    (hs : ∀ i j, h i j = h j i) (a u : ι → ℝ) :
    (AffineQuadratic.ofCoordinates c l h hs).slope a u =
      ∑ j, (u j : ℂ) * (l j + ∑ i, (a i : ℂ) * h i j) := by
  simp only [AffineQuadratic.slope, AffineQuadratic.ofCoordinates, add_apply,
    coordinateLinear_apply, coordinateHessian_apply, mul_add, sum_add_distrib]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem AffineQuadratic.ofCoordinates_hessian_bound (c : ℂ) (l : ι → ℂ) (h : ι → ι → ℂ)
    (hs : ∀ i j, h i j = h j i) :
    ‖(AffineQuadratic.ofCoordinates c l h hs).hessian‖ ≤ ∑ i, ∑ j, ‖h i j‖ := by
  have hb : 0 ≤ ∑ i, ∑ j, ‖h i j‖ :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb (norm_nonneg _))
  intro v
  simp only [AffineQuadratic.ofCoordinates, coordinateHessian_apply]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)).trans ?_
  simp only [norm_mul, Complex.norm_real]
  simp_rw [sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  calc
    _ ≤ ‖u‖ * ‖v‖ * ‖h i j‖ := by gcongr <;> apply norm_le_pi_norm
    _ = _ := by ring

theorem AffineQuadratic.ofCoordinates_slope_bound (c : ℂ) (l : ι → ℂ) (h : ι → ι → ℂ)
    (hs : ∀ i j, h i j = h j i) (a : ι → ℝ) :
    ‖(AffineQuadratic.ofCoordinates c l h hs).slope a‖ ≤
      ∑ j, ‖l j + ∑ i, (a i : ℂ) * h i j‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun _ _ => norm_nonneg _)
  intro u
  rw [AffineQuadratic.ofCoordinates_slope]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (norm_nonneg _)

omit [Fintype ι]

private theorem norm_gaussian_product_le (f : ι → ℂ) (A : ι → ℝ)
    (hA : ∀ i, ‖f i‖ ≤ A i) (s : Multiset ι) :
    ‖(s.map f).prod‖ ≤ (s.map A).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (hA i) ih (norm_nonneg _) ((norm_nonneg _).trans (hA i))

/-- Convert coefficient bounds on a common Gaussian good event into
bounds on a finite polynomial, counting repeated factors with their
multiplicity. The factors may be linear coordinates or Wick quadratics. -/
theorem mesh_gaussian_polynomial_bound {τ : Type*}
    (f : ι → ℂ) (A : ι → ℝ) (hA : ∀ i, ‖f i‖ ≤ A i)
    (s : Finset τ) (c : τ → ℂ) (powers : τ → Multiset ι) :
    ‖∑ j ∈ s, c j * ((powers j).map f).prod‖ ≤
      ∑ j ∈ s, ‖c j‖ * ((powers j).map A).prod := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_gaussian_product_le f A hA (powers j)) (norm_nonneg _)

end QG.Scalar.Measurements.Area.Synthesis
