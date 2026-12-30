import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Dual control of the pairing between a lifted input and a Cartesian column sum. -/

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The error in a Cartesian dual pairing is controlled by the input tensor
error and the error in the output contracted against the reference leg. -/
theorem newton_cartesian_dual {E X Y ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (P : X →L[ℂ] Y) (x : X) (y : Y) (w u : E) (I : X ⊗[ℂ] E)
    (α : ι → Y) (z : ι → E) (c : ι → ℂ) {δ A B C R F : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : 0 ≤ F) (hP : ‖P‖ ≤ R) (hx : ‖x‖ ≤ F)
    (hI : ‖I - x ⊗ₜ[ℂ] u‖ ≤ A * δ)
    (hO : ‖∑ i, c i • (α i ⊗ₜ[ℂ] z i)‖ ≤ B * ‖w‖)
    (hD : ‖(∑ i, c i • (⟪u, z i⟫_ℂ • α i)) - ⟪u, w⟫_ℂ • y‖ ≤ C * δ * ‖w‖) :
    ‖⟪∑ i, c i • (α i ⊗ₜ[ℂ] z i), (P.rTensor E) I⟫_ℂ -
      ⟪y, P x⟫_ℂ * ⟪w, u⟫_ℂ‖ ≤ (B * R * A + C * (R * F)) * δ * ‖w‖ := by
  let O := ∑ i, c i • (α i ⊗ₜ[ℂ] z i)
  let D := ∑ i, c i • (⟪u, z i⟫_ℂ • α i)
  let T := P.rTensor E
  let e := I - x ⊗ₜ[ℂ] u
  let d := D - ⟪u, w⟫_ℂ • y
  have hPair : ⟪O, (P x) ⊗ₜ[ℂ] u⟫_ℂ = ⟪D, P x⟫_ℂ := by
    simp only [O, D, sum_inner, TensorProduct.smul_tmul', TensorProduct.inner_tmul,
      inner_smul_left, inner_conj_symm]
    exact Finset.sum_congr rfl fun i _ => by ac_rfl
  have hSplit :
      ⟪O, T I⟫_ℂ - ⟪y, P x⟫_ℂ * ⟪w, u⟫_ℂ = ⟪O, T e⟫_ℂ + ⟪d, P x⟫_ℂ := by
    simp only [T, e, d, map_sub, ContinuousLinearMap.rTensor_tmul, inner_sub_right, hPair,
      inner_sub_left, inner_smul_left, inner_conj_symm, mul_comm ⟪w, u⟫_ℂ ⟪y, P x⟫_ℂ]
    exact (sub_add_sub_cancel _ _ _).symm
  have hTe : ‖T e‖ ≤ R * (A * δ) := by
    calc
      _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
      _ ≤ ‖T‖ * (A * δ) := mul_le_mul_of_nonneg_left hI (norm_nonneg T)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_rTensor_le E P).trans hP) (mul_nonneg hA hδ)
  have hPx : ‖P x‖ ≤ R * F := by
    calc
      _ ≤ ‖P‖ * ‖x‖ := P.le_opNorm x
      _ ≤ ‖P‖ * F := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hP hF
  rw [hSplit]
  calc
    _ ≤ ‖⟪O, T e⟫_ℂ‖ + ‖⟪d, P x⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖O‖ * ‖T e‖ + ‖d‖ * ‖P x‖ := add_le_add (norm_inner_le_norm O _) (norm_inner_le_norm d _)
    _ ≤ (B * ‖w‖) * (R * (A * δ)) + (C * δ * ‖w‖) * (R * F) :=
      add_le_add (mul_le_mul hO hTe (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)))
        (mul_le_mul hD hPx (norm_nonneg _) (mul_nonneg (mul_nonneg hC hδ) (norm_nonneg _)))
    _ = _ := by ring

end QG.Scalar.Fields
