import QG.ScalarModel.Realization
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
open scoped InnerProductSpace

namespace QG.Boson
open ScalarModel

/-- A bound in the norm of a self-adjoint operator with dense range gives a range witness. -/
theorem exists_of_inner_le {H : Hilbert} (K : Op H) (hk : IsSelfAdjoint K)
    (hd : DenseRange K) {v : H.E} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ y, ‖⟪y, v⟫_ℂ‖ ≤ C * ‖K y‖) :
    ∃ w : H.E, v = K w ∧ ‖w‖ ≤ C := by
  let f := (innerSL ℂ v).toLinearMap
  let F := f.extendOfNorm K.toLinearMap
  have hf (y : H.E) : ‖f y‖ ≤ C * ‖K.toLinearMap y‖ := by
    change ‖⟪v, y⟫_ℂ‖ ≤ C * ‖K y‖
    rw [norm_inner_symm]
    exact hb y
  have hF (y : H.E) : F (K y) = ⟪v, y⟫_ℂ :=
    LinearMap.extendOfNorm_eq hd ⟨C, hf⟩ y
  let w := (InnerProductSpace.toDual ℂ H.E).symm F
  refine ⟨w, ?_, ?_⟩
  · apply ext_inner_right ℂ
    intro y
    calc
      ⟪v, y⟫_ℂ = F (K y) := (hF y).symm
      _ = ⟪w, K y⟫_ℂ := InnerProductSpace.toDual_symm_apply.symm
      _ = ⟪K w, y⟫_ℂ := ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hk) w y).symm
  · change ‖(InnerProductSpace.toDual ℂ H.E).symm F‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hd hc hf

end QG.Boson
