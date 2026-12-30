import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialColumn
import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialTaylor

/-! Transfer a scalar Taylor estimate on the spectral interval to the
fourth centred column of the same self-adjoint operator. -/

noncomputable section

open Set Polynomial
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Only values of the polynomial on the operator spectrum enter its
norm. The degree and the monomial coefficients can vary with the trial. -/
theorem newton_polynomial_fourth {H : Hilbert} {A : Op H} (hA : IsSelfAdjoint A)
    {R : ℝ} (hNorm : ‖A‖ ≤ R) (p : ℝ[X]) {K B t u v : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hp : ∀ s ∈ Icc (-R) R, |p.eval s| ≤ B)
    (hTaylor : ∀ s ∈ Icc (-R) R,
      |p.eval s - (p.eval t + deriv p.eval t * (s-t) + u * (s-t)^2 + v * (s-t)^3)| ≤
        K * |s-t|^4) :
    let Y := A - t • 1
    let Z := p.eval t • (1 : Op H) + deriv p.eval t • Y + u • (Y * Y) + v • (Y * Y * Y)
    ‖aeval A p‖ ≤ B ∧ ∀ w : H.E,
      ‖(aeval A p) w - Z w‖ ≤ K * ‖(Y * Y * (Y * Y)) w‖ := by
  intro Y Z
  rcases subsingleton_or_nontrivial H.E with h | h
  · refine ⟨by rwa [show aeval A p = 0 from Subsingleton.elim _ _, norm_zero], ?_⟩
    intro w
    rw [show (aeval A p) w - Z w = 0 from Subsingleton.elim _ _, norm_zero]
    exact mul_nonneg hK (norm_nonneg _)
  have hSpectrum (s : ℝ) (hs : s ∈ spectrum ℝ A) : s ∈ Icc (-R) R := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem hs).trans hNorm
  constructor
  · rw [← cfc_polynomial p A hA]
    exact norm_cfc_le hB fun s hs => (Real.norm_eq_abs _).trans_le (hp s (hSpectrum s hs))
  intro w
  let X₀ := X - C t
  let P := p - (C (p.eval t) + C (deriv p.eval t) * X₀ + C u * (X₀ * X₀) +
    C v * (X₀ * X₀ * X₀))
  let Q := C K * (X₀ * X₀ * (X₀ * X₀))
  let S : Op H := aeval A P
  let T : Op H := aeval A Q
  have hPos : 0 ≤ T ^ 2 - S ^ 2 := by
    have hPoly : 0 ≤ cfc (Q ^ 2 - P ^ 2).eval A := by
      apply cfc_nonneg
      intro s hs
      rw [eval_sub, eval_pow, eval_pow, sub_nonneg]
      have hAbs : |P.eval s| ≤ |Q.eval s| := by
        have h₄ : |s-t|^4 = (|s-t| * |s-t|) * (|s-t| * |s-t|) := by ring
        have h₃ : (s-t)^3 = (s-t)*(s-t)*(s-t) := by ring
        simpa only [P, Q, X₀, eval_sub, eval_add, eval_mul, eval_C, eval_X,
          abs_mul, abs_of_nonneg hK, h₃, h₄, pow_two] using hTaylor s (hSpectrum s hs)
      rw [← sq_abs (P.eval s), ← sq_abs (Q.eval s)]
      exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    rwa [cfc_polynomial _ _ hA, map_sub, map_pow, map_pow] at hPoly
  have hS : IsSelfAdjoint S := by
    rw [show S = cfc P.eval A from (cfc_polynomial _ _ hA).symm]
    exact cfc_predicate _ _
  have hT : IsSelfAdjoint T := by
    rw [show T = cfc Q.eval A from (cfc_polynomial _ _ hA).symm]
    exact cfc_predicate _ _
  have hSquare (D : Op H) (hD : IsSelfAdjoint D) :
      RCLike.re ⟪(D ^ 2) w, w⟫_ℂ = ‖D w‖ ^ 2 := by
    simpa only [← ContinuousLinearMap.star_eq_adjoint, hD.star_eq, pow_two,
      ContinuousLinearMap.mul_def] using
      (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left D w).symm
  have hRaw : 0 ≤ ‖T w‖ ^ 2 - ‖S w‖ ^ 2 := by
    have hInner := (ContinuousLinearMap.nonneg_iff_isPositive.mp hPos).re_inner_nonneg_left w
    simpa only [sub_apply, inner_sub_left, map_sub, hSquare S hS, hSquare T hT] using hInner
  have hColumn := (sq_le_sq₀ (norm_nonneg (S w)) (norm_nonneg (T w))).mp (sub_nonneg.mp hRaw)
  have hSe : S = aeval A p - Z := by
    simp only [S, P, X₀, Z, Y, map_sub, map_add, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
  have hTe : T = K • (Y * Y * (Y * Y)) := by
    simp only [T, Q, X₀, Y, map_sub, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
  rwa [hSe, hTe, sub_apply, smul_apply, norm_smul, Real.norm_of_nonneg hK] at hColumn

end QG.Scalar.Fields
