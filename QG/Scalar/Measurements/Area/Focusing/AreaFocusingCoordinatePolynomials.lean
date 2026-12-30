import QG.Scalar.Measurements.Area.Focusing.FischerDecomposition
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorDerivatives
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

/-! The homogeneous harmonic polynomials occurring in multiplication by a coordinate. -/

noncomputable section

open Matrix MvPolynomial QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers QG.Geometry

namespace QG.Scalar.Laboratory

open private radius_Laplacian_mul laplacian_C_mul hom_C_mul pderiv_radiusSquared
  from QG.Scalar.Measurements.Area.Focusing.FischerDecomposition

private theorem cartesianPDeriv_comm (P : CartesianPolynomial) (i j : Axis) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  apply polynomialFunction_injective
  simpa only [partialD_polynomialFunction] using
    (partialD_comm (polynomialFunction_contDiff P 2) j i)

private theorem coordinateLaplacian_pderiv (P : CartesianPolynomial) (i : Axis) :
    polynomialLaplacian (pderiv i P) = pderiv i (polynomialLaplacian P) := by
  rw [polynomialLaplacian_apply, polynomialLaplacian_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [cartesianPDeriv_comm P j i, cartesianPDeriv_comm (pderiv j P) j i]

private theorem coordinateLaplacian_X_mul (P : CartesianPolynomial) (i : Axis) :
    polynomialLaplacian (MvPolynomial.X i * P) = MvPolynomial.X i * polynomialLaplacian P + C 2 * pderiv i P := by
  rw [polynomialLaplacian_apply, polynomialLaplacian_apply, Finset.mul_sum]
  have hsum : (∑ j : Axis, if j = i then C 2 * pderiv i P else 0) =
      C 2 * pderiv i P := by simp
  nth_rw 1 [← hsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp only [pderiv_mul,pderiv_X_self,one_mul,map_add,ite_true,map_ofNat]
    ring
  · simp [pderiv_X_of_ne (Ne.symm h),h]

private theorem harmonicPolynomial_laplacian {l : ℕ} (P : HarmonicPolynomial l) :
    polynomialLaplacian P.val.val = 0 :=
  congrArg Subtype.val P.property

private def mkHarmonicPolynomial {l : ℕ} (P : CartesianPolynomial)
    (hP : P.IsHomogeneous l) (hΔ : polynomialLaplacian P = 0) : HarmonicPolynomial l :=
  ⟨⟨P,hP⟩, Subtype.ext hΔ⟩

/-- Lowering one degree by the indicated Cartesian derivative. -/
def harmonicCoordinateDerivative {l : ℕ} (P : HarmonicPolynomial l) (i : Axis) :
    HarmonicPolynomial (l-1) :=
  mkHarmonicPolynomial (pderiv i P.val.val) P.val.property.pderiv (by
    rw [coordinateLaplacian_pderiv,harmonicPolynomial_laplacian P,map_zero])

/-- The homogeneous harmonic part of multiplying by a coordinate. -/
def harmonicCoordinateRaise {l : ℕ} (hl : 1 ≤ l) (P : HarmonicPolynomial l) (i : Axis) :
    HarmonicPolynomial (l+1) := by
  let Q := harmonicCoordinateDerivative P i
  let c : ℝ := (2 * (l : ℝ) + 1)⁻¹
  have hDeg : 2 + (l - 1) = l + 1 := by omega
  have hC : c * (4 * ((l-1 : ℕ) : ℝ) + 6) = 2 := by
    dsimp [c]
    rw [Nat.cast_sub hl]
    push_cast
    have h : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  refine mkHarmonicPolynomial (MvPolynomial.X i * P.val.val - C c * (radiusSquared * Q.val.val))
    ((by simpa only [Nat.add_comm 1 l] using
      (isHomogeneous_X ℝ i).mul P.val.property : (MvPolynomial.X i * P.val.val).IsHomogeneous (l+1)).sub
      (hom_C_mul (hDeg ▸ radiusSquared_homogeneous.mul Q.val.property) c)) ?_
  rw [map_sub, coordinateLaplacian_X_mul, laplacian_C_mul,
    radius_Laplacian_mul Q.val.property, harmonicPolynomial_laplacian P,
    harmonicPolynomial_laplacian Q, mul_zero, zero_add, mul_zero, zero_add,
    ← mul_assoc, ← map_mul, hC]
  exact sub_self _

private def angularPolynomial (v : Space3) (P : CartesianPolynomial) : CartesianPolynomial :=
  ∑ a : Axis, ∑ b : Axis, C (crossMatrix v a b) * (MvPolynomial.X b * pderiv a P)

private theorem angularPolynomial_homogeneous {l : ℕ} (hl : 1 ≤ l) (v : Space3)
    {P : CartesianPolynomial} (hP : P.IsHomogeneous l) :
    (angularPolynomial v P).IsHomogeneous l := by
  refine IsHomogeneous.sum _ _ _ fun a _ => IsHomogeneous.sum _ _ _ fun b _ => ?_
  have he : 1 + (l-1) = l := by omega
  exact hom_C_mul (he ▸ (isHomogeneous_X ℝ b).mul (hP.pderiv (i := a))) _

/-- Infinitesimal rotation about a Cartesian vector, preserving harmonic degree. -/
def harmonicAngularDerivative {l : ℕ} (hl : 1 ≤ l) (v : Space3) (P : HarmonicPolynomial l) :
    HarmonicPolynomial l := by
  refine mkHarmonicPolynomial (angularPolynomial v P.val.val)
    (angularPolynomial_homogeneous hl v P.val.property) ?_
  simp only [angularPolynomial,map_sum,laplacian_C_mul,coordinateLaplacian_X_mul,
    coordinateLaplacian_pderiv,harmonicPolynomial_laplacian P,map_zero,mul_zero,zero_add]
  let S : CartesianPolynomial :=
    ∑ a : Axis, ∑ b : Axis, C (crossMatrix v a b) * (C 2 * pderiv b (pderiv a P.val.val))
  change S = 0
  have hSkew (a b : Axis) : crossMatrix v b a = -crossMatrix v a b :=
    congrArg (fun M : Mat3 => M a b) (crossMatrix_transpose v)
  have hS : S = -S := by
    dsimp only [S]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [hSkew a b, map_neg, neg_mul, cartesianPDeriv_comm _ a b]
  have h2 : (2 : ℝ) • S = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero] ; exact hS.symm
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end QG.Scalar.Laboratory
