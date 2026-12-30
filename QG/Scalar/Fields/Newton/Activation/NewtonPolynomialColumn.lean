import QG.ScalarModel.WordArray
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Scalar slope bounds give operator column bounds for real polynomials. -/

noncomputable section

open Set Polynomial
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Compare squared residuals on the spectrum and apply the resulting
operator inequality to the same vector. -/
theorem newton_polynomial_column {H : Hilbert} {A : Op H} (hA : IsSelfAdjoint A)
    {C : ℝ} (hNorm : ‖A‖ ≤ C) (p : ℝ[X]) {K t v : ℝ} (hK : 0 ≤ K)
    (hSlope : ∀ s ∈ Icc (-C) C, |p.eval s - v| ≤ K * |s - t|) (u : H.E) :
    ‖(Polynomial.aeval A p) u - v • u‖ ≤ K * ‖A u - t • u‖ := by
  rcases subsingleton_or_nontrivial H.E with h | h
  · have hz : (Polynomial.aeval A p) u - v • u = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact mul_nonneg hK (norm_nonneg _)
  let P := p - Polynomial.C v
  let Q := Polynomial.C K * (Polynomial.X - Polynomial.C t)
  let S : Op H := aeval A P
  let T : Op H := aeval A Q
  have hSpectrum (s : ℝ) (hs : s ∈ spectrum ℝ A) : s ∈ Icc (-C) C := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem hs).trans hNorm
  have hPos : 0 ≤ T ^ 2 - S ^ 2 := by
    have hPoly : 0 ≤ cfc (Q ^ 2 - P ^ 2).eval A := by
      apply cfc_nonneg
      intro s hs
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow, sub_nonneg]
      have hAbs : |P.eval s| ≤ |Q.eval s| := by
        simpa only [P, Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, abs_mul, abs_of_nonneg hK] using hSlope s (hSpectrum s hs)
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
      RCLike.re ⟪(D ^ 2) u, u⟫_ℂ = ‖D u‖ ^ 2 := by
    simpa only [← ContinuousLinearMap.star_eq_adjoint, hD.star_eq, pow_two,
      ContinuousLinearMap.mul_def] using
      (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left D u).symm
  have hRaw : 0 ≤ ‖T u‖ ^ 2 - ‖S u‖ ^ 2 := by
    have hInner := (ContinuousLinearMap.nonneg_iff_isPositive.mp hPos).re_inner_nonneg_left u
    simpa only [sub_apply, inner_sub_left, map_sub, hSquare S hS,
      hSquare T hT] using hInner
  have hColumn := (sq_le_sq₀ (norm_nonneg (S u)) (norm_nonneg (T u))).mp (sub_nonneg.mp hRaw)
  simpa only [S, T, P, Q, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul,
    sub_apply, smul_apply,
    one_apply_eq_self, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
    using hColumn

end QG.Scalar.Fields
