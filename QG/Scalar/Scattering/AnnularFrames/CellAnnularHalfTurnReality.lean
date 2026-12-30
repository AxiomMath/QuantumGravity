import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Module

/-! Removing the orthogonal involution from a twisted real structure. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (T : H ≃ₗᵢ[ℂ] H)

private def halfTurnPart (sign : ℂ) : H →ₗ[ℂ] H :=
  (2 : ℂ)⁻¹ • (LinearMap.id + sign • T.toLinearEquiv.toLinearMap)

private theorem halfTurnPart_apply (sign : ℂ) (x : H) :
    halfTurnPart T sign x = (2 : ℂ)⁻¹ • (x + sign • T x) := rfl

private theorem halfTurnPart_sum (x : H) :
    halfTurnPart T 1 x + halfTurnPart T (-1) x = x := by
  simp only [halfTurnPart_apply]
  module

variable (hT : Function.Involutive T)
include hT

private theorem halfTurnPart_plus_fixed (x : H) : T (halfTurnPart T 1 x) = halfTurnPart T 1 x := by
  simp [halfTurnPart_apply, hT x, add_comm]

private theorem halfTurnPart_minus_neg (x : H) :
    T (halfTurnPart T (-1) x) = -halfTurnPart T (-1) x := by
  simp only [halfTurnPart_apply, neg_smul, one_smul, map_smul, map_add, map_neg, hT x]
  module

private theorem halfTurnPart_orthogonal (x : H) :
    ⟪halfTurnPart T 1 x, halfTurnPart T (-1) x⟫_ℂ = 0 := by
  have h := T.inner_map_map (halfTurnPart T 1 x) (halfTurnPart T (-1) x)
  rw [halfTurnPart_plus_fixed T hT, halfTurnPart_minus_neg T hT, inner_neg_right] at h
  linear_combination -h / 2

omit hT in
private def halfTurnPhase : H →ₗ[ℂ] H :=
  halfTurnPart T 1 + Complex.I • halfTurnPart T (-1)

omit hT in
private theorem halfTurnPhase_apply (x : H) :
    halfTurnPhase T x = halfTurnPart T 1 x + Complex.I • halfTurnPart T (-1) x := rfl

private theorem halfTurnPhase_norm (x : H) : ‖halfTurnPhase T x‖ = ‖x‖ := by
  have h := halfTurnPart_orthogonal T hT x
  have hi : ⟪halfTurnPart T 1 x, Complex.I • halfTurnPart T (-1) x⟫_ℂ = 0 := by
    rw [inner_smul_right, h, mul_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [halfTurnPhase_apply, pow_two, pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi,
    norm_smul, Complex.norm_I, one_mul]
  exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h).symm.trans
    (congrArg (fun y : H => ‖y‖ * ‖y‖) (halfTurnPart_sum T x))

private theorem halfTurnPhase_square (x : H) : halfTurnPhase T (halfTurnPhase T x) = T x := by
  have hphase : T (halfTurnPhase T x) =
      halfTurnPart T 1 x + Complex.I • (-halfTurnPart T (-1) x) := by
    rw [halfTurnPhase_apply, map_add, map_smul, halfTurnPart_plus_fixed T hT,
      halfTurnPart_minus_neg T hT]
  have hp : halfTurnPart T 1 (halfTurnPhase T x) = halfTurnPart T 1 x := by
    rw [halfTurnPart_apply T 1 (halfTurnPhase T x), hphase, halfTurnPhase_apply]
    module
  have hm : halfTurnPart T (-1) (halfTurnPhase T x) = Complex.I • halfTurnPart T (-1) x := by
    rw [halfTurnPart_apply T (-1) (halfTurnPhase T x), hphase, halfTurnPhase_apply]
    module
  rw [halfTurnPhase_apply, hp, hm, smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [halfTurnPart_apply]
  module

/-- Multiplying the minus range of an orthogonal involution by `i` gives
an onto complex isometry. Its square is the involution. -/
def halfTurnRealStructure : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := halfTurnPhase T, norm_map' := halfTurnPhase_norm T hT } : H →ₗᵢ[ℂ] H)
    (fun y => ⟨halfTurnPhase T (T y), by
      change halfTurnPhase T (halfTurnPhase T (T y)) = y
      rw [halfTurnPhase_square T hT, hT y]⟩)

/-- The change of real form commutes with any unitary symmetry commuting
with the original involution. -/
theorem halfTurnRealStructure_commutes (A : H ≃ₗᵢ[ℂ] H)
    (hA : Function.Commute A T) (x : H) :
    halfTurnRealStructure T hT (A x) = A (halfTurnRealStructure T hT x) := by
  change halfTurnPhase T (A x) = A (halfTurnPhase T x)
  simp [halfTurnPhase_apply, halfTurnPart_apply, ← hA x]

/-- For a conjugation commuting with the involution, the phase change
intertwines that conjugation with its twist by the involution. -/
theorem halfTurnRealStructure_reversal (C : H →+ H)
    (hC : ∀ (a : ℂ) (x : H), C (a • x) = conj a • C x)
    (hCT : Function.Commute C T) (x : H) :
    T (C (halfTurnRealStructure T hT x)) = halfTurnRealStructure T hT (C x) := by
  have hc (s : ℂ) (hs : conj s = s) : C (halfTurnPart T s x) = halfTurnPart T s (C x) := by
    have htwo : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    simp [halfTurnPart_apply, hC, hCT x, hs, htwo]
  change T (C (halfTurnPhase T x)) = halfTurnPhase T (C x)
  rw [halfTurnPhase_apply, map_add, hC, hc 1 (by simp), hc (-1) (by simp),
    Complex.conj_I, map_add, map_smul, halfTurnPart_plus_fixed T hT,
    halfTurnPart_minus_neg T hT, neg_smul, smul_neg, neg_neg]
  rfl

end QG.Scalar.Scattering.AnnularFrame
