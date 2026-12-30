import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-! Identities for the real orthogonal projections onto a closed real subspace and its
symplectic complement. -/

noncomputable section

open scoped ClosedSubmodule InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem symplCompProjection_mulI {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : ClosedSubmodule ℝ E) (x : E) :
    K.symplComp.toSubmodule.starProjection (Complex.I • x) =
      Complex.I • (x - K.toSubmodule.starProjection x) := by
  let J : E →ₗᵢ[ℝ] E :=
    { toLinearMap := (scalarSMulCLE E Complex.UnitI).toLinearMap
      norm_map' := fun y => by
        change ‖Complex.I • y‖ = ‖y‖
        rw [norm_smul, Complex.norm_I, one_mul] }
  have : (K.toSubmodule.map J.toLinearMap).HasOrthogonalProjection := by
    change K.mulI.toSubmodule.HasOrthogonalProjection
    infer_instance
  have hTransport : K.mulI.toSubmodule.starProjection (Complex.I • x) =
      Complex.I • K.toSubmodule.starProjection x :=
    (J.map_starProjection K.toSubmodule x).symm
  change K.mulI.toSubmoduleᗮ.starProjection (Complex.I • x) = _
  rw [Submodule.starProjection_orthogonal_val, hTransport, smul_sub]

/-- The difference of the two real projections is a self-adjoint complex contraction.
Their sum minus the identity anticommutes with multiplication by `I` and with the difference. -/
theorem stationPolarDifference {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : ClosedSubmodule ℝ E) :
    let P := K.toSubmodule.starProjection
    let Q := K.symplComp.toSubmodule.starProjection
    let R := P + Q - 1
    ∃ S : E →L[ℂ] E, (∀ x, S x = P x - Q x) ∧ IsSelfAdjoint S ∧
      (∀ x, ‖S x‖ ≤ ‖x‖) ∧
      (∀ x, P (Complex.I • x) = Complex.I • (x - Q x)) ∧
      (∀ x, Q (Complex.I • x) = Complex.I • (x - P x)) ∧
      (∀ x, R (Complex.I • x) = -Complex.I • R x) ∧
      (∀ x, S (R x) = -R (S x)) ∧ (∀ x, R (R x) = x - S (S x)) ∧
      (∀ x y, ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ) := by
  intro P Q R
  let U : E →L[ℝ] E := P - Q
  have hQI (x : E) : Q (Complex.I • x) = Complex.I • (x - P x) :=
    symplCompProjection_mulI K x
  have hPI (x : E) : P (Complex.I • x) = Complex.I • (x - Q x) := by
    simpa only [ClosedSubmodule.symplComp_symplComp_eq] using
      symplCompProjection_mulI K.symplComp x
  have hUI (x : E) : U (Complex.I • x) = Complex.I • U x := by
    change P (Complex.I • x) - Q (Complex.I • x) = Complex.I • (P x - Q x)
    rw [hPI, hQI, ← smul_sub]
    abel
  have hRI (x : E) : R (Complex.I • x) = -Complex.I • R x := by
    change P (Complex.I • x) + Q (Complex.I • x) - Complex.I • x =
      -Complex.I • (P x + Q x - x)
    rw [hPI, hQI, ← smul_add, ← smul_sub, neg_smul, ← smul_neg]
    abel
  let S : E →L[ℂ] E :=
    { toFun := U
      map_add' := U.map_add
      map_smul' := fun c x => by
        change U (c • x) = c • U x
        have hSplit (y : E) : c • y = c.re • y + c.im • (Complex.I • y) := by
          conv_lhs => rw [← Complex.re_add_im c]
          simp only [add_smul, mul_smul]
          exact congrArg₂ (· + ·)
            (RCLike.real_smul_eq_coe_smul (K := ℂ) c.re y).symm
            (RCLike.real_smul_eq_coe_smul (K := ℂ) c.im (Complex.I • y)).symm
        rw [hSplit x, hSplit (U x), map_add, map_smul, map_smul, hUI]
      cont := U.continuous }
  have hP (x : E) : P (P x) = P x :=
    Submodule.starProjection_eq_self_iff.mpr (K.toSubmodule.starProjection_apply_mem x)
  have hQ (x : E) : Q (Q x) = Q x :=
    Submodule.starProjection_eq_self_iff.mpr (K.symplComp.toSubmodule.starProjection_apply_mem x)
  have hUR (x : E) : U (R x) = -R (U x) := by
    simp only [U, R, sub_apply, add_apply, one_apply_eq_self, map_add, map_sub, hP, hQ]
    abel
  have hSquares (x : E) : U (U x) + R (R x) = x := by
    simp only [U, R, sub_apply, add_apply, one_apply_eq_self, map_add, map_sub, hP, hQ]
    abel
  have hPs : (P : E →ₗ[ℝ] E).IsSymmetric := K.toSubmodule.starProjection_isSymmetric
  have hQs : (Q : E →ₗ[ℝ] E).IsSymmetric := K.symplComp.toSubmodule.starProjection_isSymmetric
  have hUs : (U : E →ₗ[ℝ] E).IsSymmetric := hPs.sub hQs
  have hRs : (R : E →ₗ[ℝ] E).IsSymmetric := (hPs.add hQs).sub LinearMap.IsSymmetric.one
  have hNorm (x : E) : ‖U x‖ ≤ ‖x‖ := by
    have hEnergy : ‖U x‖ ^ 2 + ‖R x‖ ^ 2 = ‖x‖ ^ 2 := calc
      _ = ⟪U (U x), x⟫_ℝ + ⟪R (R x), x⟫_ℝ := by
        rw [hUs.apply_clm, hRs.apply_clm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      _ = ‖x‖ ^ 2 := by rw [← inner_add_left, hSquares, real_inner_self_eq_norm_sq]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hEnergy, sq_nonneg ‖R x‖]
  have hSelfAdjoint : IsSelfAdjoint S := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change ⟪U x, y⟫_ℂ = ⟪x, U y⟫_ℂ
    have hImag (v w : E) : ⟪Complex.I • v, w⟫_ℝ = (⟪v, w⟫_ℂ).im := by
      rw [ClosedSubmodule.inner_real_eq_re_inner, inner_smul_left, Complex.conj_I, neg_mul,
        Complex.neg_re, Complex.I_mul_re, neg_neg]
    apply Complex.ext
    · exact hUs x y
    · rw [← hImag, ← hImag, ← hUI]
      exact hUs (Complex.I • x) y
  refine ⟨S, fun _ => rfl, hSelfAdjoint, hNorm, hPI, hQI, hRI, hUR, ?_, hRs⟩
  intro x
  change R (R x) = x - U (U x)
  exact eq_sub_of_add_eq (by rw [add_comm, hSquares])

end QG.Scalar.Measurements.Stations
